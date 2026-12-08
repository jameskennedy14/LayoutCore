import Challenges.P10
open LayoutCore

namespace TLB.Sol.P10
open TLB.P10

/-- With register and lane inputs zero, src only reaches span{64, 128} in dim0. -/
theorem warp_span (n : Nat) : applyDim [[64], [128]] n [0] ≠ [96] := by
  simp only [applyDim]
  split <;> split <;> simp [xorVec]

theorem apply_src (x : List (Dim × Nat)) (h0 : lookupD x REG = 0) (h1 : lookupD x LANE = 0) :
    apply src x = applyDim [[64], [128]] (lookupD x WARP) [0] := by
  simp [apply, src, layout, applyDim, h0, h1]

theorem neg : ¬ TLB.P10.stmt := by
  rintro ⟨C, hout, hw, hc⟩
  have hins := congrArg LL.ins hc
  simp only [compose] at hins
  have hnames : C.outNames = [REG, LANE, WARP, BLOCK] := by simp [LL.outNames, hout]
  rw [hnames] at hins
  -- dst's warp entry must be the image of some entry p of C.ins
  have hmem : (WARP, [[96], [128]]) ∈ C.ins.map (fun p =>
      (p.1, p.2.map fun b => apply src ([REG, LANE, WARP, BLOCK].zip b))) := by
    rw [hins]; simp [dst, layout]
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨hp1, hp2⟩ := hpe
  match hb : p.2, hp2 with
  | b :: _, hp2 =>
    simp only [List.map_cons, List.cons.injEq] at hp2
    have htake := hw p hp hp1 b (by simp [hb])
    match b, htake with
    | 0 :: 0 :: r, _ =>
      have := hp2.1
      rw [apply_src _ (by simp [lookupD]) (by simp [lookupD])] at this
      exact warp_span _ this
