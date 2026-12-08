import LayoutCore
open LayoutCore

/-! Non-vacuity witnesses: the hypotheses of every universal item can be satisfied, so a
"proof" that only exploits contradictory hypotheses is impossible. -/
namespace TLB.NonVacuity

theorem p16_wf_inhabited :
    ∃ L : LL, L.wf = true ∧ L.ins.length = 2 ∧ (L.ins.map (·.2.length)) = [2, 1] :=
  ⟨⟨[(REG, [[1, 0], [0, 1]]), (LANE, [[1, 1]])], [(DIM 0, 1), (DIM 1, 1)]⟩, by decide, rfl, rfl⟩

theorem p20_hyps_inhabited :
    ∃ L O : LL, L.wf = true ∧ O.wf = true ∧ (∀ o ∈ L.outs, O.inLog2 o.1 = o.2) ∧
      O.inNames = L.outNames ∧ Surj (compose L O) :=
  ⟨⟨[(0, [[1]])], [(1, 2)]⟩, ⟨[(1, [[1], [0]])], [(2, 1)]⟩,
   by decide, by decide, by decide, by decide, by decide⟩

/-- P17's hypotheses hold for a non-trivial pair whose dims line up (L's out-dims are O's
in-dims), so the theorem is not vacuous. -/
theorem p17_wf_inhabited :
    ∃ L O : LL, L.wf = true ∧ O.wf = true ∧ O.inNames = L.outNames ∧ L.ins ≠ [] ∧ O.ins ≠ [] :=
  ⟨⟨[(REG, [[1, 0], [0, 1]])], [(DIM 0, 1), (DIM 1, 1)]⟩,
   ⟨[(DIM 0, [[1]]), (DIM 1, [[1]])], [(OFFSET, 1)]⟩,
   by decide, by decide, by decide, by decide, by decide⟩

end TLB.NonVacuity
