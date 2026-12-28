import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark0
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark1
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark2
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark3
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark4
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark5
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark6
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark7
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark8
import RamseySeven.Certificates.TwoPrice.Marked.Batches.Mark9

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
