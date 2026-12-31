import OMAReductions.R_oeis_a270026_R1_H1_R1
import Mathlib

/-!
# An eight-digit ternary sieve for exponents 6k+5

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A270026 (statement by Sudharsan Rajendiran).
Parent: @Qwert-ly, #401848.

The low eight digits repeat with period 729 in k. Exactly 64 residues
survive the test, all congruent to 1 or 2 modulo 3. For each of these
two families the remaining question concerns the higher digits only.
The two inputs too short for the sieve are handled separately.
-/

namespace OMA.R_oeis_a270026_R1_H1_R1_H2_R1

private def survives (r : ℕ) : Bool :=
  let t := (2^(6*r+5) - 1) % 6561
  (List.range 8).all fun i => decide (t / 3^i % 3 ≠ 0)

private theorem census :
    ((List.range 729).filter survives).length = 64 ∧
    ((List.range 729).filter survives).all
      (fun r => decide (r % 3 = 1 ∨ r % 3 = 2)) = true := by
  decide +kernel

private theorem residue (k : ℕ) :
    (2^(6*k+5) - 1) % 6561 = (2^(6*(k%729)+5) - 1) % 6561 := by
  have p : 2^4374 % 6561 = 1 := by decide +kernel
  have cyc : (2^4374)^(k/729) % 6561 = 1 := by
    rw [Nat.pow_mod, p, one_pow]
    decide
  have same : 2^(6*k+5) % 6561 = 2^(6*(k%729)+5) % 6561 := by
    rw [show 6*k+5 = 4374*(k/729) + (6*(k%729)+5) by omega, pow_add, pow_mul,
      Nat.mul_mod, cyc, one_mul, Nat.mod_mod]
  have h : 0 < (2:ℕ)^(6*k+5) := by positivity
  have g : 0 < (2:ℕ)^(6*(k%729)+5) := by positivity
  omega

/-- Deleting low digits preserves the absence of zeros. -/
private lemma tail_free (n j : ℕ) (h : 0 ∉ Nat.digits 3 n) :
    0 ∉ Nat.digits 3 (n / 3^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases hz : n / 3^j = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hz)] at ih
    exact fun hm => ih (List.mem_cons_of_mem _ hm)

private lemma low_digits (n : ℕ) (hn : 6561 ≤ n) (h : 0 ∉ Nat.digits 3 n) :
    ∀ i < 8, n % 6561 / 3^i % 3 ≠ 0 := by
  intro i hi
  have hs := tail_free n i h
  have hp : 3^i ≤ n := le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) hi.le) hn
  have pos := Nat.div_pos hp (by positivity)
  have nonzero : n / 3^i % 3 ≠ 0 := by
    rw [Nat.digits_def' (by decide : 1 < 3) pos] at hs
    exact fun eq => hs (List.mem_cons.mpr (Or.inl eq.symm))
  have eq : n % 6561 / 3^i % 3 = n / 3^i % 3 := by
    interval_cases i <;> norm_num <;> omega
  rwa [eq]

/-- First family of surviving exponents. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k % 3 = 1 →
    (∀ i < 8, (2^(6*(k%729)+5) - 1) % 6561 / 3^i % 3 ≠ 0) →
    0 ∈ Nat.digits 3 ((2^(6*k+5) - 1) / 6561)

/-- Second family of surviving exponents. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k % 3 = 2 →
    (∀ i < 8, (2^(6*(k%729)+5) - 1) % 6561 / 3^i % 3 ≠ 0) →
    0 ∈ Nat.digits 3 ((2^(6*k+5) - 1) / 6561)

theorem main : H1 → H2 → OMA.R_oeis_a270026_R1_H1_R1.H2 := by
  intro one two k
  by_cases hk : k < 2
  · interval_cases k <;> decide +kernel
  have big : 6561 ≤ 2^(6*k+5) - 1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ 6*k+5 by omega)
    omega
  by_contra absent
  have test := low_digits _ big absent
  rw [residue k] at test
  have good : survives (k%729) = true :=
    List.all_eq_true.mpr fun i hi => decide_eq_true (test i (List.mem_range.mp hi))
  have mem : k%729 ∈ (List.range 729).filter survives := List.mem_filter.mpr
    (show (k%729) ∈ List.range 729 ∧ survives (k%729) = true from
      ⟨List.mem_range.mpr (by omega),good⟩)
  have classes := of_decide_eq_true (List.all_eq_true.mp census.2 _ mem)
  have tail : 0 ∉ Nat.digits 3 ((2^(6*k+5) - 1) / 6561) := tail_free _ 8 absent
  rcases classes with h|h
  · exact tail (one k (by omega) (by omega) test)
  · exact tail (two k (by omega) (by omega) test)

end OMA.R_oeis_a270026_R1_H1_R1_H2_R1
