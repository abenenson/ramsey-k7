import RamseySeven.FrontierMark0
import RamseySeven.FrontierMark1
import RamseySeven.FrontierMark2
import RamseySeven.FrontierMark3
import RamseySeven.FrontierMark4
import RamseySeven.FrontierMark5
import RamseySeven.FrontierMark6
import RamseySeven.FrontierMark7
import RamseySeven.FrontierMark8
import RamseySeven.FrontierMark9

namespace RamseySeven.Mark
open Comparison.Cover

theorem doneFrontierMark : Span (testScore cycles Frontier.ticket Frontier.potential) 0 27456 :=
  (Span.join
  (Span.join
  (Span.join
  doneFrontierMark0
  doneFrontierMark1)
  (Span.join
  doneFrontierMark2
  (Span.join
  doneFrontierMark3
  doneFrontierMark4)))
  (Span.join
  (Span.join
  doneFrontierMark5
  doneFrontierMark6)
  (Span.join
  doneFrontierMark7
  (Span.join
  doneFrontierMark8
  doneFrontierMark9))))

end RamseySeven.Mark
