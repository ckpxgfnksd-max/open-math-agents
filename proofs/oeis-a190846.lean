import OMAStatements.S_oeis_a190846

private theorem nearest_rounding (c x k : ℕ) (hc : 0 < c) :
    (if c < 2 * (x % c) ∨ (c = 2 * (x % c) ∧ Odd (x / c))
      then x / c + 1 else x / c) = k ↔
      2 * Nat.dist x (c * k) < c ∨ (2 * Nat.dist x (c * k) = c ∧ Even k) := by
  generalize hq : x / c = q
  generalize hr' : x % c = r
  have hsum : c * q + r = x := by
    rw [← hq, ← hr']
    exact Nat.div_add_mod x c
  have hr : r < c := hr' ▸ Nat.mod_lt x hc
  clear hq hr'
  by_cases hfirst : k = q
  · subst k
    have h₀ : c * q ≤ x := by omega
    have hdist : Nat.dist x (c * q) = r := by
      rw [Nat.dist_eq_sub_of_le_right h₀]
      omega
    simp only [hdist, ← Nat.not_odd_iff_even, ite_eq_right_iff, Nat.succ_ne_self, imp_false]
    by_cases hodd : Odd q <;> simp only [hodd, not_true, not_false_eq_true,
      and_false, and_true, or_false] <;> omega
  by_cases hsecond : k = q + 1
  · subst k
    have hstep : c * (q + 1) = c * q + c := by ring
    have h₁ : x ≤ c * (q + 1) := by omega
    have hdist : Nat.dist x (c * (q + 1)) = c - r := by
      rw [Nat.dist_eq_sub_of_le h₁]
      omega
    simp only [hdist, Nat.even_add_one, ← Nat.not_odd_iff_even, ite_eq_left_iff,
      Nat.ne_of_lt (Nat.lt_succ_self q), imp_false, not_not]
    by_cases hodd : Odd q <;> simp only [hodd, and_false, and_true, or_false] <;> omega
  have hfar : c ≤ Nat.dist x (c * k) := by
    by_cases hlt : k < q
    · have hmul := Nat.mul_le_mul_left c (show k + 1 ≤ q by omega)
      simp only [Nat.mul_add, Nat.mul_one] at hmul
      have h₀ : c * k ≤ x := by omega
      rw [Nat.dist_eq_sub_of_le_right h₀]
      omega
    · have hmul := Nat.mul_le_mul_left c (show q + 2 ≤ k by omega)
      simp only [Nat.mul_add] at hmul
      have hcomm : c * 2 = 2 * c := Nat.mul_comm c 2
      have h₀ : x ≤ c * k := by omega
      rw [Nat.dist_eq_sub_of_le h₀]
      omega
  have hnot : ¬ (2 * Nat.dist x (c * k) < c ∨
      (2 * Nat.dist x (c * k) = c ∧ Even k)) := by omega
  simp only [hnot, iff_false]
  split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a190846.main := by
  intro n k _
  exact nearest_rounding (n + 1) _ k (Nat.zero_lt_succ n)
