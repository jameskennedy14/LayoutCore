import LayoutCore
open LayoutCore

namespace TLB.P03

/-- Tier 1 (witness). Triton unittest `InvertAndCompose_Simple`: there is a layout C
from in1 to in2 with C composed with l2 equal to l1 (C is what invertAndCompose returns). -/
def l1 : LL := ⟨[(20, [[2], [1], [4]])], [(DIM 0, 3)]⟩
def l2 : LL := ⟨[(21, [[4], [1], [2]])], [(DIM 0, 3)]⟩

abbrev stmt : Prop := ∃ C : LL, C.outs = [(21, 3)] ∧ compose C l2 = l1

end TLB.P03
