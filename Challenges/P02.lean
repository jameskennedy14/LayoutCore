import LayoutCore
open LayoutCore

namespace TLB.P02

/-- Tier 1 (compute). The swizzle example from the LinearLayout.h header comment:
t=1 -> (1,1), t=2 -> (2,2), w=1 -> (0,1), w=2 -> (0,2). Then L(t, w) = (t, w xor t). -/
def swz : LL := ⟨[(0, [[1, 1], [2, 2]]), (1, [[0, 1], [0, 2]])], [(DIM 0, 2), (DIM 1, 2)]⟩

abbrev stmt : Prop := ∀ t < 4, ∀ w < 4, apply swz [(0, t), (1, w)] = [t, w ^^^ t]

end TLB.P02
