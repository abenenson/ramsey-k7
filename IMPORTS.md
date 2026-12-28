# Importing the seven-clique proofs in v1.1.0

The simplest way to use the results is still `import RamseySeven`.
The [consumer](scripts/Consumer.lean) shows the statements this exposes.
The five direct imports `RamseySeven.Frontier`, `RamseySeven.Short`,
`RamseySeven.FourCycle`, `RamseySeven.Obstruction` and
`RamseySeven.Tensor` also retain their paths.

## Migrating a direct helper import

The declarations keep their names. The helper files have moved, with
no forwarding modules at their old paths. For example, replace
`import RamseySeven.FrontierReduction` with
`import RamseySeven.FivePrice.Reduction`. The theorem is still
`RamseySeven.Mark.Frontier.reduction`.

In the tables, start each import with `RamseySeven.`. Append the new
directory and then the module name, separated by a dot. A range keeps
the same index at both ends of the move. The [v1.0.0 archive](https://doi.org/10.5281/zenodo.25582852)
retains the earlier imports.

## Proofs and definitions

| Old name | New directory | Module name |
| --- | --- | --- |
| `Conclusion`, `Grid`, `Prices`, `Twins` | `Comparison` | Unchanged |
| `Bernstein`, `Curve`, `Patch`, `PriceForms`, `Separate` | `Comparison.Bernstein` | Unchanged |
| `Bisect`, `Forms`, `Net`, `QuarticCheck`, `Tiles`, `Tree` | `Comparison.Quartic` | Unchanged |
| `FrontierComparison`, `FrontierMarked`, `FrontierPrices`, `FrontierReduction`, `FrontierTicket` | `FivePrice` | `Comparison`, `Marked`, `Prices`, `Reduction`, `Ticket` |
| `Ceilings`, `ClassCount`, `Variation` | `Limitations` | Unchanged |
| `Bonus`, `Cubic`, `Distribution`, `Draws`, `Experiment`, `Misses`, `Moments`, `Nulls`, `Ordinary`, `Overlaps`, `ScoreSound`, `Scoring`, `Symmetry`, `Variance` | `Marked` | Unchanged |
| `Book`, `Carousel`, `Histogram`, `PatternCheck`, `Scene` | `Marked.Contexts` | Unchanged |
| `Bits`, `Cliques`, `Independent`, `Objective`, `Routes`, `Squares`, `Transfer` | `OrderEight` | Unchanged |
| `Cover`, `Decks`, `Early`, `Invariant`, `PairCheck`, `PairCover`, `PairMasks`, `Pairs` | `OrderEight.Coverage` | Unchanged |
| `Extend0`–`Extend3` | `OrderEight.Coverage.Extensions` | `Extend0`–`Extend3` |
| `Aggregate`, `Gram`, `Host`, `Packed`, `Proposal`, `Rows`, `Tables` | `OrderEight.Gram` | Unchanged |
| `Amount`, `Column`, `Evaluate`, `Geometry`, `Lookup`, `PlaneCheck`, `Planes` | `OrderEight.Lookup` | Unchanged |
| `Motions`, `Orders`, `Relabel`, `SmallMoves`, `Transport` | `OrderEight.Transport` | Unchanged |
| `MoveSix1`–`MoveSix5` | `OrderEight.Transport.Checks` | `MoveSix1`–`MoveSix5` |
| `Catalogue`, `Degree`, `Flags`, `Limit89`, `Mass`, `Minority`, `Reduction`, `Sampling`, `UniformSlack` | `Sampling` | Unchanged |
| `ShortComparison`, `ShortMarked`, `ShortReduction`, `ShortTicket` | `TwoPrice` | `Comparison`, `Marked`, `Reduction`, `Ticket` |

## Certificate data and checks

| Old name | New directory | Module name |
| --- | --- | --- |
| `Word` | `Certificates` | Unchanged |
| `BaseData`, `BaseJoin`, `BaseRows`, `BaseTest`, `Bounds` | `Certificates.Base` | Unchanged |
| `Base0`–`Base48` | `Certificates.Base.Batches` | `Base0`–`Base48` |
| `Cycles`, `MotionJoin` | `Certificates.Contexts` | Unchanged |
| `Motion0`–`Motion3` | `Certificates.Contexts.Batches` | `Motion0`–`Motion3` |
| `FrontierMesh` | `Certificates.FivePrice.Degrees` | `Mesh` |
| `FrontierPhi0`–`FrontierPhi11` | `Certificates.FivePrice.Degrees.Pieces` | `Phi0`–`Phi11` |
| `FrontierMarkJoin` | `Certificates.FivePrice.Marked` | `MarkJoin` |
| `FrontierMark0`–`FrontierMark9` | `Certificates.FivePrice.Marked.Batches` | `Mark0`–`Mark9` |
| `FrontierQuartJoin` | `Certificates.FivePrice.Quartic` | `QuartJoin` |
| `FrontierQuart0`–`FrontierQuart13` | `Certificates.FivePrice.Quartic.Batches` | `Quart0`–`Quart13` |
| `FrontierSignB`, `FrontierSignG`, `FrontierSignP` | `Certificates.FivePrice.Signs` | `SignB`, `SignG`, `SignP` |
| `NextBounds`, `NextData`, `NextJoin`, `NextRows`, `NextTest` | `Certificates.Next` | Unchanged |
| `Next0`–`Next48` | `Certificates.Next.Batches` | `Next0`–`Next48` |
| `ShortMesh` | `Certificates.TwoPrice.Degrees` | `Mesh` |
| `ShortPhi0`–`ShortPhi5` | `Certificates.TwoPrice.Degrees.Pieces` | `Phi0`–`Phi5` |
| `ShortMarkJoin` | `Certificates.TwoPrice.Marked` | `MarkJoin` |
| `ShortMark0`–`ShortMark9` | `Certificates.TwoPrice.Marked.Batches` | `Mark0`–`Mark9` |
| `ShortQuartJoin` | `Certificates.TwoPrice.Quartic` | `QuartJoin` |
| `ShortQuart0`–`ShortQuart13` | `Certificates.TwoPrice.Quartic.Batches` | `Quart0`–`Quart13` |
| `ShortSignB`, `ShortSignG`, `ShortSignP` | `Certificates.TwoPrice.Signs` | `SignB`, `SignG`, `SignP` |
