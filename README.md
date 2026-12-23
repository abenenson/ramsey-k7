# Marked cliques and the Ramsey multiplicity of K7

[![Lean CI](https://github.com/abenenson/ramsey-k7/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/ramsey-k7/actions/workflows/lean.yml) [![Release](https://img.shields.io/badge/version-v1.0.0-blue)](https://github.com/abenenson/ramsey-k7/releases)

[Paper (PDF)](paper/ramsey-k7.pdf) · [TeX source](paper/ramsey-k7.tex) · [Technical note](TECHNICAL.md) · [Lean statements](RamseySeven/Frontier.lean) · [Citation](CITATION.cff)

**The limiting minimum fraction of monochromatic seven-sets in a red–blue complete graph exceeds $2.503450279\times10^{-8}$.**

A seven-set counts once if all 21 edges have the same colour. For a colouring
$b$ of $K_n$ with $n\ge 7$, write $m(b)$ for the count divided by $\binom n7$
and $m_n$ for its minimum. Put $r=n(n-1)\cdots(n-6)/n^7$.
The five-price proof gives

```math
c_7=\lim_{n\to\infty} m_n>L,\qquad
r\,m(b)+\frac{21}{n}\left(\frac{\lfloor(n+1)/2\rfloor}{n}\right)^5>L,
\qquad L=\frac{2503450279}{10^{17}}.
```

A separate two-price certificate gives both bounds with numerator
$2490698938$. Choosing each loop in a minority colour reduces the leading
collision loss by a factor of 32.

For five prices the simpler estimate $m(b)\ge L-21/n$ first becomes
positive at $n=838842305$. The refined estimate is positive for **every**
$n\ge 26213828$, and also for $26213824$ and $26213826$. To check the
cutoff, compare $2503450279 n^6$ with $21\cdot10^{17}\lceil n/2\rceil^5$.
The left side first exceeds the right at $26213824$ among even orders
and $26213829$ among odd orders. Indeed, the ratio grows separately on
each parity, in proportion to $n$ for even orders and $n(n/(n+1))^5$
for odd orders. These cutoffs are arithmetic consequences of the
estimates. Even the refined
estimate allows zero at order seven, as required by a red star with all
other edges blue. The strict limit gives no specified extra decimal digit.
Neither certificate gives a matching construction or establishes optimality.

## Why mark a clique?

An edge inside a monochromatic clique can have a very different colour
distribution from an ordinary edge. At a minimum over vertex weights, a
random member of the clique has its original label law. Pair it with an
independent outsider and the ordinary edge law returns. This lets us
compare the cost of completing an edge with an average over markings
of ten positions.

The [draft by jamesal1](https://github.com/jamesal1/ramsey_proofs/blob/1f1bdfb46169602c71b3578d67855ac70e975eb0/c89d/PROOF.md)
reports $2.231\times10^{-8}$ using eleven positions. It already uses
centred products and a change of root. Here one outsider fixes the hit
and missed classes for the two remaining outsiders.

The proof prices a seven-clique of one colour relative to a five-clique
of the other. It interpolates the price inequalities after measuring the
common neighbourhood of the edge. Three outsiders realize a cubic weight
and record which clique members they hit together. The final polynomial
comparison uses both colours at a vertex, with complementary degrees
and separate common neighbourhoods.

## Verification map

Import `RamseySeven` for both proofs or `RamseySeven.Short` for the
smaller proof. The [definitions](RamseySeven/Reduction.lean) use a
symmetric Boolean matrix with arbitrary diagonal. `fraction` counts
unordered seven-sets and ignores the diagonal. `graphMinimum n` minimizes
that fraction. The definition of `c₇` takes the infimum over nonempty
finite **uniform iid** models, where equal labels use the diagonal.

| Paper | Declarations in `RamseySeven` | What the kernel checks |
| --- | --- | --- |
| Proposition 2 | [`convergence`](RamseySeven/Reduction.lean) | $c_7-21/n\le m_n\le c_7$ for $n\ge7$ and $m_n\to c_7$ |
| Lemma 3 | [`minority_bound`](RamseySeven/Minority.lean) | Uniform iid upper estimate after recolouring the loops |
| Lemmas 5–6 | [`Base.consequence`](RamseySeven/Bounds.lean), [`Next.consequence`](RamseySeven/NextBounds.lean), [degree argument](RamseySeven/Degree.lean) | All $2^{28}$ labelled hosts, both orientations, and the degree restriction at a putative counterexample |
| Lemmas 7–9 | [`Mark.gap_zero`](RamseySeven/Ordinary.lean), [`Mark.split_costs`](RamseySeven/Bonus.lean), [three cancellations](RamseySeven/Nulls.lean) | Reversing the entire pair cancels the skew. Only the gap in $N_0$ uses conditioning. $N_1$ fixes the member and $N_2$ averages over members. |
| Proposition 10 | [`Mark.Frontier.lower`](RamseySeven/FrontierMarked.lean), [`Mark.Short.lower`](RamseySeven/ShortMarked.lean) | Finite marked inequalities over 27,456 contexts |
| Proposition 11 | [Five-price comparison](RamseySeven/FrontierComparison.lean), [two-price comparison](RamseySeven/ShortComparison.lean) | Quartic subdivision, cost signs and strict positivity for complementary degrees |
| Theorems 1 and 4 | [`Frontier`](RamseySeven/Frontier.lean), [`Short`](RamseySeven/Short.lean) | Each exports `strict` by [uniform slack](RamseySeven/UniformSlack.lean), `refined` by [minority loops](RamseySeven/Minority.lean), `iid` for all finite weight laws and the weaker `lower` and `finite` |
| Section 5 | [`Mark.Obstruction`](RamseySeven/Obstruction.lean), [class count](RamseySeven/ClassCount.lean) | Two complete isomorphism classes obstruct every transfer and potential after deleting the within-class factors at fixed weights |
| Section 7.1 | [`Mark.Frontier.ceiling`, `Mark.Short.ceiling`, `Mark.Frontier.deletion`](RamseySeven/Ceilings.lean) | Necessary price tests at equal degrees, including deletion of 3.503 |
| Section 7.2 | [`Variation.nonneg`, `Variation.anchor`](RamseySeven/Variation.lean), [`Variation.Square`](RamseySeven/FourCycle.lean) | Second variation at a minimum and a stationary counterexample |
| Section 7.3 | [`Mark.Tensor`](RamseySeven/Tensor.lean) | A conditional square outside the span of the Table 2 products at fixed reports |

[Consumer.lean](scripts/Consumer.lean) imports the library and states
the finite result with its seven-set count expanded.

## Use from another project

The Lake package is `ramsey_seven`. The Lean library and its main
namespace are both `RamseySeven`. Use the [same Lean toolchain](lean-toolchain)
and add this stanza to your `lakefile.toml`.

```toml
[[require]]
name = "ramsey_seven"
git = "https://github.com/abenenson/ramsey-k7.git"
rev = "v1.0.0"
```

To identify the exact commit for the PDF and the data used in Proposition 10,
run `git rev-parse --verify 'refs/tags/v1.0.0^{commit}'` in a clone with the tag.
For a local dependency, set `git` to the absolute `file://` URL of the
checkout and `rev` to its full commit hash.

After resolving the dependency, the following example uses both bounds.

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
[lakefile.toml](lakefile.toml). With the pinned packages installed,
start in the root of a fresh checkout and run

```sh
bash scripts/check.sh
```

The [check script](scripts/check.sh) uses Bash and Python 3. It builds
missing modules one at a time in dependency order, checks the default
Lake target with warnings as errors and runs the consumer,
[negative controls](scripts/Controls.lean) and [axiom audit](scripts/Axioms.lean).
The controls include damaged factors and permutations, omitted overlaps
and a raised target that the same weights fail to prove. The audit allows
only `propext`, `Classical.choice` and `Quot.sound` and checks the exact
list per declaration. Set `STATEMENT_LINT` to a compatible
`statement_lint.py` to include the additional strict statement audit.

In one clean replay of this library with shared, prebuilt pinned
dependencies, the serial builds and checks took 64 min 41 s elapsed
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
SOURCE_DATE_EPOCH=1797811200 TZ=UTC tectonic --untrusted --keep-logs --keep-intermediates ramsey-k7.tex
```

The first run may fetch TeX resources. For a repeat build with the same
cached bundle, add `--only-cached`. The source date fixes the timestamp.
Byte equality also depends on the engine and bundle.

## Sources and licences

The sampling, orbit and comparison arguments build on
[jamesal1’s draft and Lean development](https://github.com/jamesal1/ramsey_proofs/tree/1f1bdfb46169602c71b3578d67855ac70e975eb0/c89d).
The price searches draw on Lluis Eriksson’s factors. The six-clique
search started from Ricardo Pinho’s data. See [NOTICE](NOTICE) for
pinned sources, [LICENSE](LICENSE) for Apache 2.0 and
[LICENSE-Eriksson](LICENSE-Eriksson) for the MIT notice.
