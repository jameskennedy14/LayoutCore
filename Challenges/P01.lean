import LayoutCore
open LayoutCore

namespace TLB.P01

/-- Tier 1 (compute). Triton unittest `MultiplyOverlapping`-style product:
identity1D(4, in, o1) * identity1D(8, in, o2) interleaves the bases (inner is minor). -/
abbrev stmt : Prop :=
  mul (identity1D 2 REG (DIM 0)) (identity1D 3 REG (DIM 1)) =
    some ⟨[(REG, [[1, 0], [2, 0], [0, 1], [0, 2], [0, 4]])], [(DIM 0, 2), (DIM 1, 3)]⟩

end TLB.P01
