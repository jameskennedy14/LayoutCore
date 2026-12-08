import LayoutCore
open LayoutCore

namespace TLB.P10

/-- Tier 2 (prove or disprove). Triton PR #11645 (InvertAndCompose_OverlappingIdentityDims).
Before the fix, invertAndCompose treated `register` and `lane` as identity dims and
solved the rest separately, i.e. it searched only for conversions C whose `warp`
bases do not use register/lane coordinates. Claim: such a C exists for src -> dst. -/
def layout (w : Nat) : LL :=
  ⟨[(REG, [[32]]), (LANE, [[1], [2], [4], [8], [16]]), (WARP, [[w], [128]]), (BLOCK, [])],
   [(DIM 0, 8)]⟩
def src : LL := layout 64
def dst : LL := layout 96

/-- C's warp bases have zero register and lane coordinates. -/
def WarpAvoidsRegLane (C : LL) : Prop :=
  ∀ p ∈ C.ins, p.1 = WARP → ∀ b ∈ p.2, b.take 2 = [0, 0]

abbrev stmt : Prop :=
  ∃ C : LL, C.outs = [(REG, 1), (LANE, 5), (WARP, 2), (BLOCK, 0)] ∧
    WarpAvoidsRegLane C ∧ compose C src = dst

end TLB.P10
