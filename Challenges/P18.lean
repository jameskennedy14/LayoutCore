import LayoutCore
open LayoutCore

namespace TLB.P18

/-- Tier 3 (theorem). The fact behind Triton PR #11566's fix: XOR equals ADD exactly
when the operands share no set bits. -/
abbrev stmt : Prop := ∀ x y : Nat, x ^^^ y = x + y ↔ x &&& y = 0

end TLB.P18
