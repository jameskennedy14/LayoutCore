import Challenges.P05
open LayoutCore

namespace TLB.Sol.P05

/-- Inverse of the swizzle. dim1 bits map straight back to offset bits 0-4. dim0 bit 0 is
(1,0) = S(bit 5) xor S(bit 0), so it maps to offset 32 + 1 = 33; likewise dim0 bit 1 is
(2,0) = S(bit 6) xor S(bit 1), offset 64 + 2 = 66. dim0 bits 2-4 are unswizzled. -/
def R : LL :=
  ⟨[(DIM 0, [[33, 0], [66, 0], [128, 0], [256, 0], [512, 0]]),
    (DIM 1, [[1, 0], [2, 0], [4, 0], [8, 0], [16, 0]])],
   [(OFFSET, 10), (BLOCK, 0)]⟩

theorem pos : TLB.P05.stmt := ⟨R, by decide, by decide⟩

end TLB.Sol.P05
