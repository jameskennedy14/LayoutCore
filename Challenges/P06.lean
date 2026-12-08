import LayoutCore
open LayoutCore

namespace TLB.P06

/-- Tier 2 (prove or disprove). Triton PR #10066: a "safety" mask was computed as
log2(size) - 1 instead of size - 1. Claim: for size 8, the buggy mask is as strong as
the correct one. -/
abbrev stmt : Prop := ∀ m < 256, m &&& (Nat.log2 8 - 1) = 0 → m &&& (8 - 1) = 0

end TLB.P06
