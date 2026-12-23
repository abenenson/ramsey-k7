"""List local dependencies first to limit the peak of a cold Lake build."""

import re
from pathlib import Path

seen = set()


def visit(name):
    if name in seen:
        return
    seen.add(name)
    path = Path(name.replace(".", "/") + ".lean")
    imports = re.findall(r"^(?:public )?import (RamseySeven\.\w+)", path.read_text(), re.M)
    for dep in imports:
        visit(dep)
    print(name)


visit("RamseySeven")
