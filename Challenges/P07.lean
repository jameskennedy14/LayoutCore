import LayoutCore
open LayoutCore

namespace TLB.P07

/-- Tier 2 (prove or disprove). Triton PR #11566: a register basis 0x100 was moved
into an additive address loop after checking only against the dynamic (lane) bits.
Claim: for every lane offset b in span{0x10}, XOR-ing 0x100 onto (b xor 0x510)
equals adding it. -/
abbrev stmt : Prop :=
  ∀ b ∈ [0, 0x10], (b ^^^ 0x510) ^^^ 0x100 = (b ^^^ 0x510) + 0x100

end TLB.P07
