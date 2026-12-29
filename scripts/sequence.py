"""Build local modules in dependency order with at most two Lake processes."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import heapq
from pathlib import Path
import re
import subprocess
import time

ROOT = "RamseySeven"
WORKERS = 2
IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(\w+(?:\.\w+)*)")


def imports(path):
    # The library uses one unquoted module name per import line.
    with path.open(encoding="utf-8") as source:
        for number, line in enumerate(source, 1):
            line = line.partition("--")[0].strip()
            if not line or line in {"module", "prelude"}:
                continue
            match = IMPORT.fullmatch(line)
            if match:
                name = match[1]
                if name == ROOT or name.startswith(ROOT + "."):
                    yield name
            elif re.match(r"(?:(?:public|meta)\s+)*import\b", line):
                raise ValueError(f"{path}:{number}: unsupported import: {line}")
            else:
                break


def dependencies():
    paths = {ROOT: Path(ROOT + ".lean")}
    for path in sorted(Path(ROOT).rglob("*.lean")):
        parts = path.with_suffix("").parts
        if not all(re.fullmatch(r"\w+", part) for part in parts):
            raise ValueError(f"Invalid module path: {path}")
        paths[".".join(parts)] = path

    graph = {}
    pending = [ROOT]
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        graph[name] = set(imports(paths[name]))
        missing = graph[name] - paths.keys()
        if missing:
            raise ValueError(f"{name} imports missing modules: {sorted(missing)}")
        pending.extend(sorted(graph[name]))
    unused = paths.keys() - graph.keys()
    if unused:
        raise ValueError(f"Unreachable from {ROOT}: {sorted(unused)}")
    return graph


def build(name):
    start = time.monotonic()
    subprocess.run(["lake", "build", "--wfail", name], check=True)
    print(f"Built target {name} in {time.monotonic() - start:.3f}s", flush=True)


def schedule(graph, run):
    # Favor longer remaining chains. Reject cycles before invoking Lake.
    depth = dict.fromkeys(graph, 0)
    for name in reversed(list(TopologicalSorter(graph).static_order())):
        for dep in graph[name]:
            depth[dep] = max(depth[dep], depth[name] + 1)
    order = TopologicalSorter(graph)
    order.prepare()
    ready, running = [], {}
    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        while order.is_active():
            for name in order.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(running) < WORKERS:
                _, name = heapq.heappop(ready)
                running[pool.submit(run, name)] = name
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                order.done(running.pop(future))


if __name__ == "__main__":
    schedule(dependencies(), build)
