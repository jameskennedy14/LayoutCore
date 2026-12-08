import Challenges.P06
open LayoutCore

namespace TLB.Sol.P06

theorem neg : ¬ TLB.P06.stmt :=
  fun h => absurd (h 1 (by decide) (by decide)) (by decide)

end TLB.Sol.P06
