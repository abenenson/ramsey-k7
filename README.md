# Marked cliques and the Ramsey multiplicity of K7

[![Lean CI](https://github.com/abenenson/ramsey-k7/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/ramsey-k7/actions/workflows/lean.yml) [![Release](https://img.shields.io/badge/version-v1.1.0-blue)](https://github.com/abenenson/ramsey-k7/releases)

[Paper (PDF)](paper/ramsey-k7.pdf) · [TeX source](paper/ramsey-k7.tex) · [Technical note](TECHNICAL.md) · [Lean statements](RamseySeven/Frontier.lean) · [Citation](CITATION.cff)

**The limiting minimum fraction of monochromatic seven-sets in a red–blue complete graph exceeds $2.503450279\times10^{-8}$.**

A seven-set counts once if all 21 edges have the same colour. For a colouring
$b$ of $K_n$ with $n\ge 7$, write $m(b)$ for the count divided by $\binom n7$
and $m_n$ for its minimum. Seven independent uniform draws are distinct
with probability $r=n(n-1)\cdots(n-6)/n^7$. The five-price bound gives

```math
c_7=\lim_{n\to\infty} m_n>L,\qquad
r\,m(b)+\frac{21}{n}\left(\frac{\lfloor(n+1)/2\rfloor}{n}\right)^5>L,
\qquad L=\frac{2503450279}{10^{17}}.
```

A separate two-price certificate gives both bounds with numerator
$2490698938$ (Appendix A of the paper). To handle repeated draws, give each vertex a loop in a
least frequent colour among its incident edges. If two draws coincide,
all five remaining draws must meet that vertex in the loop colour for
the sample to be monochromatic. Each has at most $\lceil n/2\rceil$
choices, including the vertex itself. The fifth power thus reduces
the leading collision loss by a factor of 32.

For five prices the simpler estimate $m(b)\ge L-21/n$ first becomes
positive at $n=838842305$. The refined estimate first becomes positive at
$26213824$ for even orders and $26213829$ for odd orders. The last failing
odd order is $26213827$, so the bound is positive for **every** $n\ge 26213828$.
[The cutoff proofs](scripts/Remarks.lean) check these thresholds separately
from the proof of the estimates. Even the refined
estimate allows zero at order seven, as required by a red star with all
other edges blue. The strict limit gives no specified extra decimal digit.
Neither certificate gives a matching construction or establishes optimality.

## Why mark a clique?

An edge inside a monochromatic clique can have a very different colour
distribution from an ordinary edge. Fix the colouring, including loops,
and choose vertex weights that minimize the chance that seven independent
draws form a monochromatic clique. Even after conditioning on that event,
a random member follows the original weights. Pair it with an
outsider drawn independently from the same weights (repeats allowed)
and the ordinary edge law returns. This lets us
compare the cost of completing an edge with an average over markings
of ten positions.

The [draft by jamesal1](https://github.com/jamesal1/ramsey_proofs/blob/1f1bdfb46169602c71b3578d67855ac70e975eb0/c89d/PROOF.md)
reports $2.231\times10^{-8}$ using eleven positions. It already uses
centred products and a change of root. Here the first of three outsiders
splits the seven members into two classes. It hits a member if their
edge has the clique colour and misses it otherwise. Within each class
we compare which members the other two outsiders both hit. The same
three draws supply the cubic weight on an edge inside the clique.

In a [preprint posted on 23 December 2026](https://doi.org/10.5281/zenodo.25575626),
Thomas Shanahan reports $c_7 \ge 2.25 \times 10^{-8}$. The proof reweights mixed
neighbourhoods by codegree and exchanges the ends of an edge. The lower
bound here is about 11.3% higher.

Fix a red edge. In its common red
neighbourhood, a red five-clique completes the edge to a red seven-clique.
A blue seven-clique there counts on its own. We bound the red five-clique
density plus a multiple of the blue seven-clique density for five choices
of that multiplier, or price. We interpolate between prices
according to the mass of the common neighbourhood. The final polynomial
comparison uses both colours at a vertex, with complementary degrees
and separate common neighbourhoods.

## Verification map

Start with [the five-price bound](RamseySeven/Frontier.lean). Its first
proof, `exclusion`, fits on three lines. Follow the
[reduction](RamseySeven/FivePrice/Reduction.lean) to see which inequalities
are needed. To audit one of them, compare the
[pair test](RamseySeven/Certificates/Base/BaseTest.lean) with the
[proof covering all 6,178 pairs](RamseySeven/Certificates/Base/BaseJoin.lean).
Each pair consists of an eight-vertex colouring and its colour reversal,
up to relabelling. The check covers both orientations.
The individual batches sit one level below that proof.

Import `RamseySeven` for both proofs or `RamseySeven.Short` for the
smaller proof. The [definitions](RamseySeven/Sampling/Reduction.lean) use a
symmetric Boolean matrix with arbitrary diagonal. `fraction` counts
unordered seven-sets and ignores the diagonal. `graphMinimum n` minimizes
that fraction. The definition of `c₇` takes the infimum over nonempty
finite **uniform iid** models, where equal labels use the diagonal.

| Paper | Declarations in `RamseySeven` | What the kernel checks |
| --- | --- | --- |
| Proposition 2 | [`convergence`](RamseySeven/Sampling/Reduction.lean) | $c_7-21/n\le m_n\le c_7$ for $n\ge7$ and $m_n\to c_7$ |
| Lemma 3 | [`minority_bound`](RamseySeven/Sampling/Minority.lean) | Uniform iid upper estimate after recolouring the loops |
| Lemmas 5–6 | [`Base.consequence`](RamseySeven/Certificates/Base/Bounds.lean), [`Next.consequence`](RamseySeven/Certificates/Next/NextBounds.lean), [degree argument](RamseySeven/Sampling/Degree.lean) | All $2^{28}$ labelled hosts, both orientations, and the degree restriction at a putative counterexample |
| Lemmas 7–9 | [`Mark.gap_zero`](RamseySeven/Marked/Ordinary.lean), [`Mark.split_costs`](RamseySeven/Marked/Bonus.lean), [three cancellations](RamseySeven/Marked/Nulls.lean) | Reversing the ordered pair cancels the skew term in $N_0$. Both $N_0$ and $N_1$ use the gap identity conditional on the first label. For $N_1$, fix the member and average over the outsider. For $N_2$, fix the clique and outsider and average over members. |
| Proposition 10 | [`Mark.Frontier.lower`](RamseySeven/FivePrice/Marked.lean), [`Mark.Short.lower`](RamseySeven/TwoPrice/Marked.lean) | Finite marked inequalities over 27,456 contexts |
| Proposition 11 | [Five-price comparison](RamseySeven/FivePrice/Comparison.lean), [two-price comparison](RamseySeven/TwoPrice/Comparison.lean) | Quartic subdivision, cost signs and strict positivity for complementary degrees |
| Theorems 1 and 4 (five prices), 12 and 13 (two prices) | [`Frontier`](RamseySeven/Frontier.lean), [`Short`](RamseySeven/Short.lean) | Each exports `strict` by [uniform slack](RamseySeven/Sampling/UniformSlack.lean), `refined` by [minority loops](RamseySeven/Sampling/Minority.lean), `iid` for all finite weight laws and the weaker `lower` and `finite` |
| Section 7 (opening), Appendix E.1 | [`Mark.Obstruction`](RamseySeven/Obstruction.lean), [class count](RamseySeven/Limitations/ClassCount.lean) | Two complete isomorphism classes obstruct every transfer and potential after deleting the within-class factors at fixed weights |
| Section 7 (opening), Appendix E.2 | [`Mark.Frontier.ceiling`, `Mark.Short.ceiling`, `Mark.Frontier.deletion`](RamseySeven/Limitations/Ceilings.lean) | Necessary price tests at equal degrees, including deletion of 3.503 |
| Section 7.1 | [`Variation.nonneg`, `Variation.anchor`](RamseySeven/Limitations/Variation.lean), [`Variation.Square`](RamseySeven/FourCycle.lean) | Second variation at a minimum and a stationary counterexample |
| Section 7.2 | [`Mark.Tensor`](RamseySeven/Tensor.lean) | A conditional square outside the span of the Table 2 products with the row indices held fixed |

[Consumer.lean](scripts/Consumer.lean) imports the library and states
the finite result with its seven-set count expanded. It also checks the
definition of `graphMinimum`, both inequalities in Proposition 2 and the
weighted bounds for both certificates.

## Use from another project

The [v1.0.0 software archive](https://doi.org/10.5281/zenodo.25582852)
preserves the original module layout. The instructions below use v1.1.0.
If you imported helper modules directly, see the [import guide](IMPORTS.md).

The Lake package is `ramsey_seven`. The Lean library and its main
namespace are both `RamseySeven`. Use the [same Lean toolchain](lean-toolchain)
and add this stanza to your `lakefile.toml`.

```toml
[[require]]
name = "ramsey_seven"
git = "https://github.com/abenenson/ramsey-k7.git"
rev = "v1.1.0"
```

To identify the exact commit for the PDF and the data used in Proposition 10,
run `git rev-parse --verify 'refs/tags/v1.1.0^{commit}'` in a clone with the tag.
For a local dependency, set `git` to the absolute `file://` URL of the
checkout and `rev` to its full commit hash.

After resolving the dependency, try the limiting and finite statements
for the five-price certificate.

```lean
import RamseySeven

example : 2503450279 / 10^17 < RamseySeven.c₇ := RamseySeven.Frontier.strict

example {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool)
    (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 < RamseySeven.distinctWeight n * RamseySeven.fraction b +
      RamseySeven.loopLoss n :=
  RamseySeven.Frontier.refined hn b hb
```

For the two-price result alone, import `RamseySeven.Short`, use
`RamseySeven.Short.strict` or `RamseySeven.Short.refined` and replace
the numerator by $2490698938$. Use separate Lean environments when
comparing with the predecessor. Both developments define `pin`, `K`,
`opp`, `Law` and `mono` in the top-level `Comparison` namespace, so a
joint import risks duplicate declarations.

## Replay the proof

Use [Lean 4.36.0](lean-toolchain) and the exact Mathlib revision in
[lakefile.toml](lakefile.toml). From the root of a fresh checkout, fetch the
pinned dependencies and their cached build files, then build the proofs.

```sh
lake exe cache get
lake build --wfail
```

The default build includes all 297 library modules, and `--wfail` turns
warnings into errors. [Verify.lean](Verify.lean)
checks the axiom dependencies of every declaration, including private ones.
It allows only `propext`, `Classical.choice` and `Quot.sound`.

### Compare the eleven statements with the library

[Challenge.lean](Challenge.lean) imports only Mathlib and restates the
definitions and eleven claims named in [comparator.json](comparator.json).
Read it beside the library to see exactly what is proved.
Its theorem bodies are placeholders by design. It is outside the default
build. The proofs are in `RamseySeven`.

### Replay the default build in Lean's kernel

After the build, export the library with `Verify` and give the file to the
default kernel of Lean 4.36.0. Run from the checkout root with a fresh output path.

```sh
export LEAN_NUM_THREADS=1
lake env leanexport RamseySeven Verify > whole.jsonl &&
  LEAN_ABORT_ON_PANIC=1 "$(lean --print-prefix)/bin/leanchecker" --silent --from-export whole.jsonl
```

The checker prints nothing and exits with status 0 if the kernel
accepts every declaration in the file. Generate the export from the commit
you are checking. The checker reads the file and cannot tell which checkout
produced it. In one serial run the export took 24 minutes and the replay two
hours. The file takes 2.2 GB, and neither step used more than 5 GiB of memory.

### Check the verification inputs

From the root of a clean checkout with LF line endings, the following
command gives the SHA-256 digest of the ordered checksums of 310 inputs.
The paper and documentation are outside this digest.

```sh
export LC_ALL=C
{
  sha256sum lean-toolchain lakefile.toml lake-manifest.json RamseySeven.lean
  find RamseySeven -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum
  sha256sum Verify.lean scripts/*.lean scripts/axioms.txt scripts/check.sh scripts/sequence.py Challenge.lean comparator.json
} | sha256sum
```

```text
53f177ec482a4f320a2a9e1b9e0e05d529962eb7e7c9554ca2cd68704a59c10c
```

### Run the project checks

After the default build, run the consumer, the [supplementary proofs](scripts/Remarks.lean),
the [negative controls](scripts/Controls.lean) and the [library axiom audit](scripts/Axioms.lean).

```sh
lake env lean -DwarningAsError=true scripts/Consumer.lean
lake env lean -DwarningAsError=true scripts/Remarks.lean
lake env lean -DwarningAsError=true scripts/Controls.lean
lake env lean -DwarningAsError=true scripts/Axioms.lean
```

The default kernel replay covers the library and `Verify`. The separate
`Remarks.lean` command proves the finite positivity cutoffs and checks the
unequal-degree test in Appendix E.2. For the fixed five-price weights at
$(d,a/d,a'/(1-d))=(0.4534,0.4546,0.5025)$, the comparison requires a
target strictly below `RamseySeven.Remarks.UnequalSample.root.1`, about
$2.50345030$ in units of $10^{-8}$. This test gives no upper bound on
$c_7$ and makes no claim of optimality.

The controls include damaged factors and permutations, omitted overlaps
and a raised target that the same weights fail to prove. The hosted workflow
uses the [check script](scripts/check.sh) to schedule the build and check
two axiom reports against independent lists of names. The library audit
covers the 60 [required declarations](scripts/axioms.txt). The separate
audit of `Remarks.lean` checks 34 names in order, including private ones.
`UnequalSample.fields` uses only `propext`. The other 33 each use
`propext`, `Classical.choice` and `Quot.sound`.

For comparison, v1.0.0 used serial builds. In one clean replay with
shared, prebuilt pinned dependencies, its checks took 64 min 41 s elapsed
(including local checkout and package linking) and about 3,886 s of
aggregate child CPU time. The largest single-job peak resident set was
about 4.02 GiB. These measurements exclude rebuilding Mathlib.

All proof inputs are Lean declarations. Once the packages are present,
verification needs no solver, floating-point oracle, network access or
download of certificate data.

## Build the manuscript

The [article](paper/ramsey-k7.tex) includes its figures and bibliography.
To reproduce the PDF with Tectonic 0.17.0, run from the checkout root.

```sh
mkdir -p build/paper
cp paper/ramsey-k7.tex build/paper/
cd build/paper
SOURCE_DATE_EPOCH=1798070400 TZ=UTC tectonic --untrusted --keep-logs --keep-intermediates ramsey-k7.tex
```

The first run may fetch TeX resources. For a repeat build with the same
cached bundle, add `--only-cached`. The fixed epoch sets the PDF timestamp to
24 December 2026 UTC for reproducibility.
Byte equality also depends on the engine and bundle.

## Sources and licences

The sampling, orbit and comparison arguments build on
[jamesal1’s draft and Lean development](https://github.com/jamesal1/ramsey_proofs/tree/1f1bdfb46169602c71b3578d67855ac70e975eb0/c89d).
The price searches draw on Lluis Eriksson’s factors. The six-clique
search started from Ricardo Pinho’s data. See [NOTICE](NOTICE) for
pinned sources, [LICENSE](LICENSE) for Apache 2.0 and
[LICENSE-Eriksson](LICENSE-Eriksson) for the MIT notice.
