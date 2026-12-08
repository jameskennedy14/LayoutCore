import LayoutCore
open LayoutCore

namespace TLB.P20

/-- Tier 3 (prove or disprove). LinearLayout.h documents that `compose` is surjective
iff both layouts are surjective and the intermediate sizes match. Claim (the "only if"
half): for well-formed L, O whose sizes match, if L composed with O is surjective then L is. -/
abbrev stmt : Prop :=
  ∀ L O : LL, L.wf = true → O.wf = true →
    (∀ o ∈ L.outs, O.inLog2 o.1 = o.2) → O.inNames = L.outNames →
    Surj (compose L O) → Surj L

end TLB.P20
