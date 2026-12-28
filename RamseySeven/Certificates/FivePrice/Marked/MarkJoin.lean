import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark0
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark1
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark2
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark3
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark4
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark5
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark6
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark7
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark8
import RamseySeven.Certificates.FivePrice.Marked.Batches.Mark9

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
