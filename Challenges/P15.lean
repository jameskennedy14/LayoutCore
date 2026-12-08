import LayoutCore
open LayoutCore

namespace TLB.P15

/-- Tier 2 (prove or disprove). Triton PR #7480 (shared-memory subview). Claim: the
32-element subview layout, which zeroes the basis for offset bit 4, agrees with the
full 64-element layout on every offset whose bit 4 is clear. -/
def A : LL := ⟨[(OFFSET, [[1], [2], [5], [10], [32], [16]])], [(DIM 0, 6)]⟩
def Asub : LL := ⟨[(OFFSET, [[1], [2], [5], [10], [0], [16]])], [(DIM 0, 5)]⟩

abbrev stmt : Prop := ∀ x < 64, x &&& 16 = 0 → apply Asub [(OFFSET, x)] = apply A [(OFFSET, x)]

end TLB.P15
