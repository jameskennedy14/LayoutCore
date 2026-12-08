import Challenges.P17
open LayoutCore

/-! Reference for P17 (compose spec).

Idea: write g v := apply O (L.outNames.zip v). The composed layout XORs together the
images g b of L's selected bases b; O(L x) applies g once to the XOR of those bases.
They agree because g is F2-linear (P16): g (a xor b) = g a xor g b, and g 0 = 0. The proof
pushes g out of the accumulator one basis at a time (`applyDim_map`), then one in-dim at
a time (`fold_map`).

A reference is graded exactly like a submission, so it must be self-contained: the
linearity lemmas below are copied from Reference/P16.lean. -/
namespace TLB.Sol.P17

/-! ### Linearity of `apply` (copied from P16) -/

theorem xor_mod_two (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hz | hz <;>
  simp_all

theorem xorVec_comm : ∀ a b : List Nat, xorVec a b = xorVec b a
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: a, y :: b => by
    simp only [xorVec, List.zipWith_cons_cons] at *
    rw [Nat.xor_comm]; exact congrArg _ (xorVec_comm a b)

theorem xorVec_assoc : ∀ a b c : List Nat, xorVec (xorVec a b) c = xorVec a (xorVec b c)
  | [], _, _ => by simp [xorVec]
  | _ :: _, [], _ => by simp [xorVec]
  | _ :: _, _ :: _, [] => by simp [xorVec]
  | x :: a, y :: b, z :: c => by
    simp only [xorVec, List.zipWith_cons_cons] at *
    rw [Nat.xor_assoc]; exact congrArg _ (xorVec_assoc a b c)

theorem xorVec_length (a b : List Nat) : (xorVec a b).length = min a.length b.length := by
  simp [xorVec]

theorem xorVec_cancel : ∀ c b : List Nat, c.length ≤ b.length → xorVec (xorVec c b) b = c
  | [], _, _ => by simp [xorVec]
  | _ :: _, [], h => by simp at h
  | x :: c, y :: b, h => by
    simp only [xorVec, List.zipWith_cons_cons, List.length_cons] at *
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact congrArg _ (xorVec_cancel c b (by omega))

theorem applyDim_xor : ∀ (bs : List (List Nat)) (x y : Nat) (a c : List Nat),
    (∀ b ∈ bs, c.length ≤ b.length) →
    applyDim bs (x ^^^ y) (xorVec a c) = xorVec (applyDim bs x a) (applyDim bs y c)
  | [], _, _, _, _, _ => rfl
  | b :: bs, x, y, a, c, h => by
    have hb : c.length ≤ b.length := h b (by simp)
    have hbs : ∀ b' ∈ bs, c.length ≤ b'.length := fun b' hb' => h b' (by simp [hb'])
    have hcb : (xorVec c b).length = c.length := by rw [xorVec_length]; omega
    have hbs' : ∀ b' ∈ bs, (xorVec c b).length ≤ b'.length := by rw [hcb]; exact hbs
    simp only [applyDim, Nat.xor_div_two, xor_mod_two]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp only [hx, hy] <;> simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_ne_one,
      ite_false, ite_true, Nat.zero_mod]
    · exact applyDim_xor bs _ _ a c hbs
    · rw [xorVec_assoc, ← applyDim_xor bs _ _ a (xorVec c b) hbs']
    · rw [xorVec_assoc, xorVec_comm c b, ← xorVec_assoc, ← applyDim_xor bs _ _ _ c hbs]
    · have : xorVec a c = xorVec (xorVec a b) (xorVec c b) := by
        rw [xorVec_assoc, ← xorVec_assoc b c b, xorVec_comm b c, xorVec_cancel c b hb]
      rw [this, applyDim_xor bs _ _ _ _ hbs']

theorem lookupD_cons (n : Dim) (v : Nat) (rest : List (Dim × Nat)) (d : Dim) :
    lookupD ((n, v) :: rest) d = if n = d then v else lookupD rest d := by
  by_cases h : n = d
  · simp [lookupD, List.find?, h]
  · have hb : (n == d) = false := by simpa using h
    simp [lookupD, List.find?, hb, h]

theorem lookupD_xor : ∀ (ns : List Dim) (vs ws : List Nat) (d : Dim), vs.length = ws.length →
    lookupD (ns.zip (List.zipWith (· ^^^ ·) vs ws)) d =
      lookupD (ns.zip vs) d ^^^ lookupD (ns.zip ws) d
  | [], _, _, _, _ => by simp [lookupD]
  | _ :: _, [], [], _, _ => by simp [lookupD]
  | _ :: _, [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => by simp at h
  | n :: ns, v :: vs, w :: ws, d, h => by
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, lookupD_cons]
    split
    · rfl
    · exact lookupD_xor ns vs ws d (by simpa using h)

theorem applyDim_length : ∀ (bs : List (List Nat)) (x : Nat) (c : List Nat),
    (∀ b ∈ bs, c.length ≤ b.length) → (applyDim bs x c).length = c.length
  | [], _, _, _ => rfl
  | b :: bs, x, c, h => by
    have hb := h b (by simp)
    simp only [applyDim]
    split
    · rw [applyDim_length bs _ _ (fun b' hb' => by
          have := h b' (by simp [hb']); rw [xorVec_length]; omega),
        xorVec_length]; omega
    · exact applyDim_length bs _ _ (fun b' hb' => h b' (by simp [hb']))

theorem fold_xor (n : Nat) (f g h : Dim → Nat) (hfgh : ∀ d, f d = g d ^^^ h d) :
    ∀ (ps : List (Dim × List (List Nat))) (a c : List Nat),
    (∀ p ∈ ps, ∀ b ∈ p.2, b.length = n) → c.length = n →
    ps.foldl (fun acc p => applyDim p.2 (f p.1) acc) (xorVec a c) =
      xorVec (ps.foldl (fun acc p => applyDim p.2 (g p.1) acc) a)
             (ps.foldl (fun acc p => applyDim p.2 (h p.1) acc) c)
  | [], _, _, _, _ => rfl
  | p :: ps, a, c, hw, hc => by
    simp only [List.foldl_cons]
    have hlen : ∀ b ∈ p.2, c.length ≤ b.length := fun b hb => by
      have := hw p (by simp) b hb; omega
    rw [hfgh, applyDim_xor p.2 _ _ a c hlen]
    exact fold_xor n f g h hfgh ps _ _ (fun q hq => hw q (by simp [hq]))
      (by rw [applyDim_length _ _ _ hlen, hc])

theorem zeros_xor (l : List (Dim × Nat)) :
    xorVec (l.map fun _ => 0) (l.map fun _ => 0) = l.map fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    simp only [List.map_cons, xorVec, List.zipWith_cons_cons, Nat.xor_self]
    exact congrArg _ ih

/-- Basis lengths of a well-formed layout. -/
theorem wf_bases (L : LL) (h : L.wf = true) : ∀ p ∈ L.ins, ∀ b ∈ p.2, b.length = L.outs.length := by
  intro p hp b hb
  simp only [LL.wf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.2 p hp b hb).1

/-- P16, generalized to any list of names: `apply O (ns.zip ·)` is F2-linear. -/
theorem apply_linear (O : LL) (hO : O.wf = true) (ns : List Dim) (vs ws : List Nat)
    (h : vs.length = ws.length) :
    apply O (ns.zip (xorVec vs ws)) = xorVec (apply O (ns.zip vs)) (apply O (ns.zip ws)) := by
  unfold apply
  have key := fold_xor O.outs.length _ _ _
    (fun d => lookupD_xor ns vs ws d h) O.ins
    (O.outs.map fun _ => 0) (O.outs.map fun _ => 0) (wf_bases O hO) (by simp)
  rw [zeros_xor] at key
  exact key

/-! ### Zero maps to zero -/

theorem lookupD_zip_zero : ∀ (ns : List Dim) (l : List (Dim × Nat)) (d : Dim),
    lookupD (ns.zip (l.map fun _ => 0)) d = 0
  | [], _, _ => by simp [lookupD]
  | _ :: _, [], _ => by simp [lookupD]
  | n :: ns, _ :: l, d => by
    simp only [List.map_cons, List.zip_cons_cons, lookupD_cons]
    split
    · rfl
    · exact lookupD_zip_zero ns l d

theorem applyDim_zero : ∀ (bs : List (List Nat)) (acc : List Nat), applyDim bs 0 acc = acc
  | [], _ => rfl
  | _ :: bs, acc => by simp only [applyDim]; exact applyDim_zero bs acc

theorem fold_id : ∀ (ps : List (Dim × List (List Nat))) (acc : List Nat),
    ps.foldl (fun acc _ => acc) acc = acc
  | [], _ => rfl
  | _ :: ps, acc => fold_id ps acc

theorem apply_zero (O : LL) (ns : List Dim) (l : List (Dim × Nat)) :
    apply O (ns.zip (l.map fun _ => 0)) = O.outs.map fun _ => 0 := by
  unfold apply
  simp only [lookupD_zip_zero, applyDim_zero]
  exact fold_id _ _

/-! ### Pushing a linear map through the accumulator -/

section
variable (n : Nat) (g : List Nat → List Nat)
  (hg : ∀ u v : List Nat, u.length = n → v.length = n → g (xorVec u v) = xorVec (g u) (g v))

include hg in
/-- One in-dim: applying the mapped bases to `g a` is `g` of applying the original bases. -/
theorem applyDim_map : ∀ (bs : List (List Nat)) (x : Nat) (a : List Nat),
    a.length = n → (∀ b ∈ bs, b.length = n) →
    applyDim (bs.map g) x (g a) = g (applyDim bs x a)
  | [], _, _, _, _ => rfl
  | b :: bs, x, a, ha, hbs => by
    have hb : b.length = n := hbs b (by simp)
    have hrest : ∀ b' ∈ bs, b'.length = n := fun b' h => hbs b' (by simp [h])
    simp only [List.map_cons, applyDim]
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [← hg a b ha hb]
      exact applyDim_map bs _ _ (by rw [xorVec_length, ha, hb]; omega) hrest
    · simp only [hx, ↓reduceIte]
      exact applyDim_map bs _ _ ha hrest

include hg in
/-- All in-dims: the fold over `L.ins` commutes with `g` the same way. -/
theorem fold_map (f : Dim → Nat) : ∀ (ps : List (Dim × List (List Nat))) (a : List Nat),
    a.length = n → (∀ p ∈ ps, ∀ b ∈ p.2, b.length = n) →
    ps.foldl (fun acc p => applyDim (p.2.map g) (f p.1) acc) (g a) =
      g (ps.foldl (fun acc p => applyDim p.2 (f p.1) acc) a)
  | [], _, _, _ => rfl
  | p :: ps, a, ha, hps => by
    have hp : ∀ b ∈ p.2, b.length = n := hps p (by simp)
    simp only [List.foldl_cons]
    rw [applyDim_map n g hg p.2 _ a ha hp]
    exact fold_map f ps _
      (by rw [applyDim_length _ _ _ (fun b hb => by rw [hp b hb, ha]; omega), ha])
      (fun q hq => hps q (by simp [hq]))
end

theorem pos : TLB.P17.stmt := by
  intro L O hL hO x
  -- g is linear on vectors of length L.outs.length
  have hg : ∀ u v : List Nat, u.length = L.outs.length → v.length = L.outs.length →
      apply O (L.outNames.zip (xorVec u v)) =
        xorVec (apply O (L.outNames.zip u)) (apply O (L.outNames.zip v)) :=
    fun u v hu hv => apply_linear O hO L.outNames u v (by rw [hu, hv])
  -- the composed layout starts from O's zero vector, which is g applied to L's zero vector
  have hz : (O.outs.map fun _ => 0) = apply O (L.outNames.zip (L.outs.map fun _ => 0)) :=
    (apply_zero O L.outNames L.outs).symm
  -- unfold only the left-hand side; the right-hand side must keep `apply O` folded
  have lhs : apply (compose L O) x =
      L.ins.foldl (fun acc p => applyDim (p.2.map fun b => apply O (L.outNames.zip b))
        (lookupD x p.1) acc) (O.outs.map fun _ => 0) := by
    simp only [apply, compose, List.foldl_map]
  rw [lhs, hz]
  exact fold_map L.outs.length (fun v => apply O (L.outNames.zip v)) hg
    (fun d => lookupD x d) L.ins _ (by simp) (wf_bases L hL)

end TLB.Sol.P17
