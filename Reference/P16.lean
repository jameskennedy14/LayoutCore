import Challenges.P16
open LayoutCore

namespace TLB.Sol.P16

/-! Bit facts (core Lean has the `/ 2` lemmas; the `% 2` ones go through `testBit`). -/

theorem xor_mod_two (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hz | hz <;>
  simp_all

/-! `xorVec` algebra. Commutativity and associativity hold with no length conditions,
because `zipWith` truncates both sides to the same length. -/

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

/-! Layer 1: one in-dim. -/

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

/-! Layer 2: lookups distribute over XOR (same names on both sides). -/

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

/-! Layer 3: the fold over in-dims. -/

theorem applyDim_length : ∀ (bs : List (List Nat)) (x : Nat) (c : List Nat),
    (∀ b ∈ bs, c.length ≤ b.length) → (applyDim bs x c).length = c.length
  | [], _, _, _ => rfl
  | b :: bs, x, c, h => by
    have hb := h b (by simp)
    simp only [applyDim]
    split
    · rw [applyDim_length bs _ _ (fun b' hb' => by have := h b' (by simp [hb']); rw [xorVec_length]; omega),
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

theorem pos : TLB.P16.stmt := by
  intro L hwf vs ws hv hw
  have hbases : ∀ p ∈ L.ins, ∀ b ∈ p.2, b.length = L.outs.length := by
    intro p hp b hb
    simp only [LL.wf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
    exact (hwf.2 p hp b hb).1
  unfold apply
  have key := fold_xor L.outs.length _ _ _
    (fun d => lookupD_xor L.inNames vs ws d (by rw [hv, hw])) L.ins
    (L.outs.map fun _ => 0) (L.outs.map fun _ => 0) hbases (by simp)
  rw [zeros_xor] at key
  exact key

end TLB.Sol.P16
