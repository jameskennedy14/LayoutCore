import Challenges.P07
open LayoutCore

namespace TLB.Sol.P07

theorem neg : ¬ TLB.P07.stmt :=
  fun h => absurd (h 0x10 (by simp)) (by decide)

end TLB.Sol.P07
