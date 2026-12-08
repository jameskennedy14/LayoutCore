import LayoutCore
open LayoutCore

namespace TLB.P05

/-- Tier 1 (witness). Triton unittest `SharedSwizzled2D_MaxPhaseOnly`: the shared-memory
layout of a 32x32 tile with vec=1, perPhase=1, maxPhase=4. Offset bits 5 and 6 are
swizzled (they also flip column bits). Claim: some layout R from (dim0, dim1) back to
(offset, block) inverts it on both sides. -/
def S : LL :=
  ⟨[(OFFSET, [[0, 1], [0, 2], [0, 4], [0, 8], [0, 16],
              [1, 1], [2, 2], [4, 0], [8, 0], [16, 0]]),
    (BLOCK, [])],
   [(DIM 0, 5), (DIM 1, 5)]⟩

/-- The identity on S's input space (offset: 10 bits, block: 0 bits). -/
def idIn : LL :=
  ⟨[(OFFSET, [[1, 0], [2, 0], [4, 0], [8, 0], [16, 0],
              [32, 0], [64, 0], [128, 0], [256, 0], [512, 0]]),
    (BLOCK, [])],
   [(OFFSET, 10), (BLOCK, 0)]⟩

/-- The identity on S's output space (dim0: 5 bits, dim1: 5 bits). -/
def idOut : LL :=
  ⟨[(DIM 0, [[1, 0], [2, 0], [4, 0], [8, 0], [16, 0]]),
    (DIM 1, [[0, 1], [0, 2], [0, 4], [0, 8], [0, 16]])],
   [(DIM 0, 5), (DIM 1, 5)]⟩

abbrev stmt : Prop := ∃ R : LL, compose S R = idIn ∧ compose R S = idOut

end TLB.P05
