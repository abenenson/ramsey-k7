import RamseySeven.Motion0
import RamseySeven.Motion1
import RamseySeven.Motion2
import RamseySeven.Motion3

namespace RamseySeven.Mark
open Comparison.Cover

theorem doneMotion : Span (cycleTest cycles) 0 27456 :=
  (Span.join
  (Span.join
  doneMotion0
  doneMotion1)
  (Span.join
  doneMotion2
  doneMotion3))

end RamseySeven.Mark
