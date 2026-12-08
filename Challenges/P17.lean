import LayoutCore
open LayoutCore

namespace TLB.P17

/-- Tier 3 (theorem). The specification of `compose` (LinearLayout.h: "compose(outer)
returns the layout (O∘L)(x), aka O(L(x))"): for well-formed L and O, applying the composed
layout to any input equals applying L, reading the result as an input to O (by L's out-dim
names), and then applying O. -/
abbrev stmt : Prop :=
  ∀ (L O : LL), L.wf = true → O.wf = true → ∀ x : List (Dim × Nat),
    apply (compose L O) x = apply O (L.outNames.zip (apply L x))

end TLB.P17
