import LayoutCore
open LayoutCore

namespace TLB.P11

/-- Tier 2 (prove or disprove). Triton PR #11645, the fixed specification: some
conversion C (with no restriction on its warp bases) satisfies C composed with src = dst. -/
def layout (w : Nat) : LL :=
  ⟨[(REG, [[32]]), (LANE, [[1], [2], [4], [8], [16]]), (WARP, [[w], [128]]), (BLOCK, [])],
   [(DIM 0, 8)]⟩
def src : LL := layout 64
def dst : LL := layout 96

abbrev stmt : Prop :=
  ∃ C : LL, C.outs = [(REG, 1), (LANE, 5), (WARP, 2), (BLOCK, 0)] ∧ compose C src = dst

end TLB.P11
