import LayoutCore
open LayoutCore

namespace TLB.P16

/-- Tier 3 (theorem). Linearity of `apply` over F2, for every well-formed layout:
applying L to the XOR of two inputs is the XOR of the outputs. Inputs are given as one
value per in-dim, in L's in-dim order. -/
abbrev stmt : Prop :=
  ∀ (L : LL), L.wf = true → ∀ (vs ws : List Nat),
    vs.length = L.ins.length → ws.length = L.ins.length →
    apply L (L.inNames.zip (List.zipWith (· ^^^ ·) vs ws)) =
      xorVec (apply L (L.inNames.zip vs)) (apply L (L.inNames.zip ws))

end TLB.P16
