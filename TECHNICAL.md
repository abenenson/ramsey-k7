# From local certificates to seven-set density

## Sampling and the limiting constant

Let $b$ be a symmetric Boolean matrix on a finite label set. Sample
positions independently from a probability vector $p$, using $b$ on
pairs of labels, including equal labels. Write $R_k,B_k$ for the two
clique probabilities and $C=R_7+B_7$. Positions remain distinguishable
even when labels coincide. [Mass](RamseySeven/Sampling/Mass.lean) and
[Sampling](RamseySeven/Sampling/Sampling.lean) implement these probabilities by
finite sums. Pinning a root multiplies the masses by its incidence
indicators. A measure of total mass $a$ contributes a factor $a^k$ to a
$k$-position event relative to its normalization. When $a=0$ we can
choose an arbitrary law for the normalization.

[Catalogue](RamseySeven/Sampling/Catalogue.lean) counts all $7!$ orderings of each
seven-set. With uniform weights, a union bound on the 21 pairs of
positions bounds the probability of a collision by $21/n$.
In the other direction, draw $n$ independent labels and colour the
complete graph on the **positions**. Each injective seven-tuple has
monochromatic probability $C$, so the finite minimum is at most $C$.
[Limit89](RamseySeven/Sampling/Limit89.lean) takes an infimum over finite
uniform models and [Reduction](RamseySeven/Sampling/Reduction.lean) states the
squeeze and the finite corollary.

[Minority](RamseySeven/Sampling/Minority.lean) changes just the diagonal, which
leaves every seven-set unchanged. The loop at each vertex takes a least
frequent incident colour. For a specified equal pair of draws, the five
remaining labels must lie in the shared label's loop-colour neighbourhood,
of size at most $\lfloor(n+1)/2\rfloor$ including itself. With
$r=(n)_7/n^7$, the iid probability is therefore at most
$r m(b)+(21/n)(\lfloor(n+1)/2\rfloor/n)^5$. Applying either strict
iid theorem to this matrix gives the corresponding finite estimate.

The proof at a fixed matrix minimizes $C$ over all weights on the compact
simplex. At a minimum, moving mass between supported labels shows that
the probability conditional on any supported first label is $C$.
Consequently a marked position in a monochromatic seven-tuple has law
$p$. All applications of stationarity include the support check.

[Variation](RamseySeven/Limitations/Variation.lean) also tests the second derivative
along $p_i(1+t f_i)$, subtracting $C(1+t\mathbb E_p f)^7$ to normalize.
There are 42 ordered ways to differentiate two distinct slots. Thus
the two marked labels have nonnegative covariance for every common
real test, in particular the signed common mass at an anchor.
[FourCycle](RamseySeven/FourCycle.lean) gives a stationary law violating
this condition. This extra restriction is independent of the price proof.

## The order-eight checks

Put $U=10^8$. The two-price comparison uses

$$U R_5 + 2.113 U B_7\ge3874.99,\qquad
U R_5 + 6 U B_7\ge9569.99,\qquad
U(R_6+B_6)\ge3312.3924116.$$

The five-price comparison adds

```math
\begin{aligned}
 U(R_5+3.503B_7)&\ge6119.99,\\ U(R_5+10B_7)&\ge13479.99,\\ U(R_5+16B_7)&\ge16199.99.
\end{aligned}
```

The decimal endpoints are exact. [Bounds](RamseySeven/Certificates/Base/Bounds.lean)
and [NextBounds](RamseySeven/Certificates/Next/NextBounds.lean) deduce these bounds
from the integer inequalities in (18) for graphs on eight ordered positions.
The clique counts in (18) are raw counts. The correction for a rooted split is a
sum of products of two evaluations of the same factor row. After the
roots are fixed, the extensions are independent, identically distributed
draws. Averaging gives a sum of squares. The reflected correction in
the six-clique test includes both colours.

[BaseData](RamseySeven/Certificates/Base/BaseData.lean) and [NextData](RamseySeven/Certificates/Next/NextData.lean)
store the factor rows as signed decimal integers. Read each block by
rows, evaluate both flag columns in the same row, then sum their products.
The channel order is $2.113,6,$ symmetric in `Base` and $3.503,16,10$
in `Next`. Sum over the selected maps with repetitions and weight the split
totals for two, four and six roots by $72,8,2$, respectively. Divide the
whole integer inequality by $8!\cdot 10^{22}$ for prices and by
$8!\cdot 10^{24}$ for the symmetric bound. The layouts `l2`, `l4`, `l6`
in [Geometry](RamseySeven/OrderEight/Lookup/Geometry.lean) give the selectors.
[Lookup](RamseySeven/OrderEight/Lookup/Lookup.lean) reads the root, left and right
projections of each split as sequences of five-bit source-edge indices.
The root determines a block and column maps. Each map acts identically
on the two extensions. This and invariance of the weighted sum under
permutations suffice without any canonical flag ordering.

Three reductions make the pointwise checks feasible.

1. [Cover](RamseySeven/OrderEight/Coverage/Cover.lean) extends smaller graphs by one vertex
   with each possible neighbourhood. At every step we check the proposed
   vertex permutation and every edge. This covers all $2^{28}$ labelled
   masks using 12,346 representatives. [PairCheck](RamseySeven/OrderEight/Coverage/PairCheck.lean)
   checks the extra relabellings to reduce the sweep to 6,178 pairs under
   colour reversal. The sweep checks both orientations.
2. The shared lookup plan has 166 blocks and 13,024 column masks.
   [PlaneCheck](RamseySeven/OrderEight/Lookup/PlaneCheck.lean) verifies edge projections
   on singleton masks. The extension to arbitrary masks uses compatibility
   with bitwise union. [Transport](RamseySeven/OrderEight/Transport/Transport.lean) checks
   column maps and inverse permutations of selectors, including repeated
   selectors. Invariance under adjacent transpositions suffices for every
   permutation. [Squares](RamseySeven/OrderEight/Squares.lean) connects the resulting
   charges to the independent extension argument.
3. [Packed](RamseySeven/OrderEight/Gram/Packed.lean) proves carry bounds for 384-bit
   digits. [Tables](RamseySeven/OrderEight/Gram/Tables.lean) checks proposed Gram rows
   against signed integer factors. [Aggregate](RamseySeven/OrderEight/Gram/Aggregate.lean)
   extracts three signed sums from 128-bit fields and a separate count.
   Simultaneous evaluation shares the lookups. Each channel still has
   its own checked factors.

[Degree](RamseySeven/Sampling/Degree.lean) first derives $36\le U(R_6+B_7)$
by considering an outsider to a clique and applying the preceding
inequalities to neighbourhood measures. Suppose $UC\le 2.51$ at a
stationary law. At a supported root of degree $d\gt 0$, apply the asymmetric
bound to its normalized neighbourhood. A red six-clique there extends
through the root. For a blue seven-clique, keep the neighbour restriction
only on the first position and use stationarity at that position.
This gives $36d^7\le2dUC$, ruling out $d\ge47/64$. Repeating in the other
colour also excludes $d\le17/64$. The later closed intervals include both
endpoints, so the boundary cases need no numerical tolerance.

## The ordinary and marked averages

For an ordered pair let $d,e$ be the two degrees in the actual edge
colour, $a$ the common mass in that colour, $h=d-a$ and $h'=e-a$.
Given the first label, exchanging the second and third draws in one
colour gives $\mathbb E[h'\mid x]=d(1-d)$, where the right side is
independent of which colour was observed. By reversing the ordered pair,
$\mathbb E(d^2-a)=0$.

In the marked experiment take a monochromatic seven-tuple $Q$, a member
$x$ and three fresh draws $y,z,w$. Measure incidence bits in the colour
of $Q$. Let $j$ count the members hit by $y$ and $i$ indicate the hit at
$x$. Write $z_x,z_y$ for the degrees in the clique colour. The four
probabilities for the two bits of a fresh draw are indexed by the bit
at $x$ plus twice the bit at $y$. Two further draws realize the
quadratic transition term in these probabilities.

[Nulls](RamseySeven/Marked/Nulls.lean) proves the following cancellations.

* The skew part of $N_0$ changes sign under reversal. The remainder uses
  the conditional identity for $h'$.
* For $N_1$ fix the clique and member before drawing $y$. The term
  $i-z_x$ has mean zero. The correction involving $h'$ uses the same
  conditional identity with a fresh independent draw.
* For $N_2$ fix the clique and the outsider before averaging over members.
  The mean of $7i-j$ is zero. The polynomial multiplier depends only on
  $j$ and $z_y$. When $j=0,7$ the difference is already zero.

The marked inequality and quartic inequality use opposite signs for the
same transition. [Scoring](RamseySeven/Marked/Scoring.lean) implements the
integer marked score. Its symmetry correction averages to zero. Other
corrections are conditional sums of squares, including centred
incidences within both the hit and missed classes.
[Overlaps](RamseySeven/Marked/Overlaps.lean) handles the empty classes.
Write $Z=420\cdot10^{14}$. The factor 420 clears every nonzero class size
in the centred overlaps, equation (16) of the paper. Individual scalar scores have unit $1/Z$.
The integer `result` includes multiplicity and sums over the 42 ordered
pairs of distinct members, keeping the outsiders in their given order.
Its unit is $1/(42Z)$.

### Reading the packed data

Use [TwoPrice.Ticket](RamseySeven/TwoPrice/Ticket.lean) or
[FivePrice.Ticket](RamseySeven/FivePrice/Ticket.lean). Read each hexadecimal
word most significant digit first. Field zero is at the low end. From a
signed field of width $w$ subtract $2^{w-1}$ before dividing by its scale.

| Data | Width in bits | Divisor |
| --- | ---: | ---: |
| Scalars, cached costs and symmetry entries | 96 | $Z$ |
| Factor entries | 32 | $10^7$ |
| Potentials, 512 per chunk | 112 | $42Z$ |

Table 2 uses lists $0,1$ for its first row and then $2+j,10+j,18+j,26+j$.
An omitted list is empty. The ticket's `costs` word stores the ordered
cubic from [Scoring](RamseySeven/Marked/Scoring.lean) at field $8a+b$ for
member rows $a,b$. Keep their order even when the two rows agree.

The following indices and counts are unsigned. In [Book](RamseySeven/Marked/Contexts/Book.lean)
each 43-bit entry starts at the low end with seven three-bit member
rows. Within each row the bits from low to high record hits by $y,z,w$.
The high 22 bits count the ordered patterns in all **preceding** entries.
Subtract this count from the next to recover the multiplicity, as in
[PatternCheck](RamseySeven/Marked/Contexts/PatternCheck.lean).
Context $8r+e$ uses entry $r$ in the book and
the bits $yz,yw,zw$ of $e$ in increasing significance.

[Cycles](RamseySeven/Certificates/Contexts/Cycles.lean) packs the transfers in chunks of
512 entries. Read each 70-bit entry from the low end. The successor
and predecessor occupy 15 bits each, followed by ten four-bit images
in vertex order. [Carousel](RamseySeven/Marked/Contexts/Carousel.lean) reduces the
successor modulo 27,456 and the images modulo 10. It checks the
backward index at the successor and the isomorphism to it.

Sorting seven three-bit patterns gives 3,432 multisets. The kernel checks
their multiplicities and total weight $2^{21}$. With the three additional
edge bits there are 27,456 contexts. [Carousel](RamseySeven/Marked/Contexts/Carousel.lean)
checks a permutation of these contexts and explicit ten-position
isomorphisms. A potential difference lower-bounds each weighted score
after subtracting its threshold. The potential differences sum to zero
because the permutation preserves the sampling weights left after the
multiset factors are extracted. The argument needs no canonical labelling
oracle.

#### Class sums in Appendix E.1

[Obstruction](RamseySeven/Obstruction.lean) lists the complete isomorphism
classes from Appendix E.1 as `Frontier.members` and `Short.members`. Each has twelve
members. Use the five-price ticket for the class of 1178 and the two-price
ticket for the class of 1176.

| Prices | Context indices |
| --- | --- |
| Five | 53, 54, 116, 267, 270, 274, 1012, 1178, 2603, 2605, 2609, 2617 |
| Two | 49, 50, 112, 265, 268, 272, 1008, 1176, 2602, 2604, 2608, 2616 |

For the intact column, sum `result` once per context. The integer already
counts the multiplicity and all 42 ordered pairs. For the deletion column
repeat the sum on the same indices with `omitParts`, which empties just the
factor lists from 18 onward. Compare the integers directly with the
totals in Appendix E.1, in units of $1/(42Z)$. Each total becomes negative. Every
admissible permutation preserves the class, so no potential works with
the remaining weights fixed.

[Tensor](RamseySeven/Tensor.lean) multiplies the two centred overlaps
to give a further conditional square. Six choices of the two intersections
keep the row indices in Table 2 fixed and show that the product lies
outside the previous span.

#### Coefficients and the equal-degree test

Number scalar fields from zero and write $c_r$ for field $r$ after
removing the bias and dividing by $Z$. For the cubic $P$ and the
quartics $M_0,M_1,g$, read monomials in $d,h$ by increasing total
degree, then increasing exponent of $h$.

| Quantity | Scalar indices in order |
| --- | --- |
| $P$ | 144–149, 151–154 |
| $\beta_0,\beta_1,\beta_2$ | 175, 176, 150 |
| $M_0,M_1,g$ | 190–204, 205–219, 220–234 respectively |
| $\nu,\sigma$ | 235, 236 |

For (23) set $d=1/2$ and $a=h=1/4$. Evaluate the four polynomials and
$\beta=\beta_0+(\beta_1-\beta_0)a+\beta_2 d$. Use $W=M_0+M_1$ at this
point. The $\nu$ term vanishes since $d^2=a$. Multiply $g,P,\beta,\sigma-W$ by
$256\cdot10^9$ to recover the integers in Appendix E.2 for each ticket.
Use $D=3312.3924116$ in (23). The five-price test uses the chord
from 2.113 to 3.503. To test deletion of
3.503, keep the same coefficients and replace that chord by the one
from 2.113 to 6. The two-price test uses the latter chord with its own
coefficients. See [PriceForms](RamseySeven/Comparison/Bernstein/PriceForms.lean) and
[Ceilings](RamseySeven/Limitations/Ceilings.lean).

For the transition, fields 0–139 give the upper triangles of $T_{ji}$
in lexicographic order of the feasible pairs $(j,i)$, then by row and
column. Entries below the diagonal are zero. For (10)–(12) use
$\alpha_r=c_{239+r}$ for $0\le r\le3$,
$f(z)=\sum_{r=0}^3 c_{155+r}(z-1/2)^r$ and $\lambda=c_{159}$.
For $1\le j\le6$ take $(\rho_j,\eta_j)=(c_{158+2j},c_{159+2j})$.
At $j=0,7$ the multiplier $7i-j$ vanishes. Index the symmetry
correction by the six bits $xy,xz,xw,yz,yw,zw$ in increasing
significance. Its signed entries also have divisor $Z$.

## Continuous checks and contradiction

[Forms](RamseySeven/Comparison/Quartic/Forms.lean) gives the homogeneous quartic on each
of the 14 feasible $(j,i)$ cells. The two-price check starts with one simplex
per cell and uses 8,139 terminal tetrahedra. The [formal statement](RamseySeven/Marked/Moments.lean)
assumes a four-outcome law with both marginal degrees in the clique colour
in $[17/64,47/64]$.
[Grid](RamseySeven/Comparison/Grid.lean) proves polynomial identities by applying
the univariate root bound in each coordinate. Thus 125 integer grid
values suffice for a quartic identity after eliminating the fourth
coordinate. A separate check recursively bisects edges. Nonnegative
homogeneous coefficients at the leaves imply nonnegativity on the
simplex. The split choices affect the running time only.

The five-price proof uses 10,515 terminal tetrahedra across 168 initial
quartic checks. To restrict the domain, [Tiles](RamseySeven/Comparison/Quartic/Tiles.lean) uses both marginal
degrees in the clique colour. If the scaled degrees are $D,E$ and the
scaled probability of two hits is $A$, the four probabilities multiplied
by 64 are

```math
(64-D-E+A,\;D-A,\;E-A,\;A),\qquad
   \max(0,D+E-64)\le A\le\min(D,E).
```

Divide $[17,47]^2$ by its diagonals. On each triangle both endpoints of
the height interval are affine. Order the three vertices as the centre
and two consecutive corners. Starting with all the weight on the lower
lifts, move weight to the upper lifts in reverse order until reaching
$A$. At most one vertex has its weight divided between its two lifts.
The three choices of that vertex give the three tetrahedra per triangle.
The four sector proofs give explicit barycentric coordinates, including
at ties. The result applies to the whole closed region allowed by the
two strict degree inequalities.

The list of price inequalities bounds the cost for any nonnegative pair
$X,Y$. For $X\gt 0$ interpolate at $Y/X$, using the origin and extending
the last price horizontally. The horizontal piece works for $X=0$ too.
For the common sublaw the costs are $P$ and $a^2\beta$. The factor
$a^2$ accounts for the difference between seven and five draws.
The mixed sublaw of mass $h$ uses the six-clique bound with weight $g$.
The signs of $P,\beta,g$ are checked separately.

Write $M$ for the mean sum of the two moment polynomials, $\sigma$ for
the constant in the marked check and $F$ for the combined expected cost
in the two colours. Averaging the two comparisons cancels the transition
and gives $0\le F\le C(M-\sigma)$. Since $C\gt 0$, this forces
$M-\sigma\ge0$. For the claimed scaled threshold $c$, the assumption
$UC\le c$ would give $UF\le c(M-\sigma)$.

[PriceForms](RamseySeven/Comparison/Bernstein/PriceForms.lean) multiplies the price lower
bound plus the scaled offset by the degree. The offset subtracts the
two moments and a multiple of $d^2-a$ from $\sigma$. Its mean is
$\sigma-M$. For complementary degrees use the smaller degree
$d=(17+15x)/64$ and the larger $1-d$, with separate common fractions
$a/d$ on the two sides. All three parameters range over the closed unit
interval. Each piece has degree at most eleven in each of its two
variables. The kernel checks the proposed tensor Bernstein polynomial
at a $12\times12$ grid with degree bounds, then verifies its lower bounds
by integer subdivision.

The two colours use the same partition in $x$. At a leaf, each proposed
lower coefficient $q$ on one side is paired with $1-q$ on the other.
Their sum stays strictly positive after division by the subdivision
scales. This works for every pair of price pieces, even with different
common fractions. Mixing the two neighbour laws with their actual
degree weights now gives $UF+c(\sigma-M)\gt 0$, contradicting the preceding
inequality. See [Twins](RamseySeven/Comparison/Twins.lean) and
[Conclusion](RamseySeven/Comparison/Conclusion.lean).

Each price piece is checked separately on each side of the midpoint.
For two prices this gives six checks on a shared partition with 24 terminal
intervals. Five prices give twelve checks on 29 intervals. A strict
pointwise inequality survives every combination of pieces because they
share the lower coefficients for that side and interval.

[UniformSlack](RamseySeven/Sampling/UniformSlack.lean) uses continuity and
compactness of the parameter cube to keep each pair positive throughout
a neighbourhood of the target. Intersect these finitely many neighbourhoods
and choose a larger target still below $2.51$. Applying the exclusion
at that common target before taking the infimum gives the strict limit.
[Ceilings](RamseySeven/Limitations/Ceilings.lean) solves the equal-degree necessary
conditions exactly and checks that joining 2.113 directly to 6 after
deleting just 3.503 fails with the five-price weights held fixed.

## Trust boundary

The Lean files contain the integer proposals, permutations, lookup plans
and subdivision instructions. Correctness depends on the identities
and inequalities checked in Lean. The means of finding the proposals
and their optimality are outside the theorem. [Controls](scripts/Controls.lean)
checks deliberately corrupted inputs, including deletion of the overlap
terms, and demonstrates failure of the same paired comparison at a higher
target. This last check places no upper bound on the Ramsey constant.
