import Challenges.P18

namespace TLB.Sol.P18

theorem xor_mod_two (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with hz | hz <;>
  simp_all

theorem and_mod_two (x y : Nat) : (x &&& y) % 2 = (x % 2) * (y % 2) := by
  have h := Nat.testBit_and x y 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  rcases Nat.mod_two_eq_zero_or_one (x &&& y) with hz | hz <;>
  simp_all

theorem add_eq_xor_add_and : ∀ n x y : Nat, x < n → x + y = (x ^^^ y) + 2 * (x &&& y)
  | 0, x, _, hx => absurd hx (Nat.not_lt_zero x)
  | n + 1, x, y, hx => by
    by_cases h0 : x = 0
    · subst h0; simp
    · have ih := add_eq_xor_add_and n (x / 2) (y / 2) (by omega)
      have ex := Nat.div_add_mod x 2
      have ey := Nat.div_add_mod y 2
      have ez := Nat.div_add_mod (x ^^^ y) 2
      have ew := Nat.div_add_mod (x &&& y) 2
      rw [Nat.xor_div_two, xor_mod_two] at ez
      rw [Nat.and_div_two, and_mod_two] at ew
      rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
      simp only [hx2, hy2] at ez ew <;> omega

theorem pos : TLB.P18.stmt := by
  intro x y
  have := add_eq_xor_add_and (x + 1) x y (by omega)
  constructor <;> intro h <;> omega

end TLB.Sol.P18
