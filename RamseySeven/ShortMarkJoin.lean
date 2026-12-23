import RamseySeven.ShortMark0
import RamseySeven.ShortMark1
import RamseySeven.ShortMark2
import RamseySeven.ShortMark3
import RamseySeven.ShortMark4
import RamseySeven.ShortMark5
import RamseySeven.ShortMark6
import RamseySeven.ShortMark7
import RamseySeven.ShortMark8
import RamseySeven.ShortMark9

namespace RamseySeven.Mark
open Comparison.Cover

theorem doneShortMark : Span (testScore cycles Short.ticket Short.potential) 0 27456 :=
  (Span.join
  (Span.join
  (Span.join
  doneShortMark0
  doneShortMark1)
  (Span.join
  doneShortMark2
  (Span.join
  doneShortMark3
  doneShortMark4)))
  (Span.join
  (Span.join
  doneShortMark5
  doneShortMark6)
  (Span.join
  doneShortMark7
  (Span.join
  doneShortMark8
  doneShortMark9))))

end RamseySeven.Mark
