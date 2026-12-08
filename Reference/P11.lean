import Challenges.P11
open LayoutCore

namespace TLB.Sol.P11

/-- The register bit is needed to build dst's warp basis 96 = 32 xor 64. -/
def C : LL :=
  ⟨[(REG, [[1, 0, 0, 0]]),
    (LANE, [[0, 1, 0, 0], [0, 2, 0, 0], [0, 4, 0, 0], [0, 8, 0, 0], [0, 16, 0, 0]]),
    (WARP, [[1, 0, 1, 0], [0, 0, 2, 0]]), (BLOCK, [])],
   [(REG, 1), (LANE, 5), (WARP, 2), (BLOCK, 0)]⟩

theorem pos : TLB.P11.stmt := ⟨C, rfl, by decide⟩

end TLB.Sol.P11
