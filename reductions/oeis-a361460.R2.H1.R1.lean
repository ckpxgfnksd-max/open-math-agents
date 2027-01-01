import OMAReductions.R_oeis_a361460_R2

/-!
# A sufficient sieve criterion for the square checkpoint

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A361460
Square checkpoint by @huynd2210 in PR #403242.

Sieve the progression −1 modulo p below p² by primes r with r³ < p².
A composite survivor has exactly two prime factors with multiplicity.
Use the smaller factor first so the pair count covers squares as well.
The larger factor b satisfies b³ < p⁴. The proposed bounds use a shared
threshold of 3p/(4 floor(log₂ p)), rounded down. This involves no primality tests on the original progression at scale p².
-/

namespace OMA.R_oeis_a361460_R2_H1_R1
open Finset

private lemma small (p : ℕ) (hp : p.Prime) (lo : 3 ≤ p) (hi : p < 25) :
    ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p <;> first
  | exact absurd hp (by decide)
  | exact ⟨2, by decide⟩
  | exact ⟨19, by decide⟩
  | exact ⟨13, by decide⟩
  | exact ⟨43, by decide⟩
  | exact ⟨103, by decide⟩
  | exact ⟨67, by decide⟩
  | exact ⟨37, by decide⟩
  | exact ⟨137, by decide⟩

/-- Proposed lower bound after sieving by small primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 25 ≤ p →
    let S := (range (p^2)).filter fun n =>
      2 ≤ n ∧ p ∣ n+1 ∧ ∀ r ∈ range p, r.Prime → r^3 < p^2 → ¬ r ∣ n
    3*p / (4 * Nat.log 2 p) < S.card

/-- Proposed upper bound for products of two primes in restricted ranges. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 25 ≤ p →
    let P := ((range p) ×ˢ ((range (p^2)).filter fun b => b^3 < p^4)).filter fun z =>
      z.1 ≤ z.2 ∧ p^2 ≤ z.1^3 ∧ z.1*z.2 < p^2 ∧ p ∣ z.1*z.2+1 ∧
      z.1.Prime ∧ z.2.Prime
    P.card ≤ 3*p / (4 * Nat.log 2 p)

theorem main : H1 → H2 → OMA.R_oeis_a361460_R2.H1 := by
  intro lower upper p hp lo
  by_cases sm : p < 25
  · exact small p hp lo sm
  let S := (range (p^2)).filter fun n =>
    2 ≤ n ∧ p ∣ n+1 ∧ ∀ r ∈ range p, r.Prime → r^3 < p^2 → ¬ r ∣ n
  let P := ((range p) ×ˢ ((range (p^2)).filter fun b => b^3 < p^4)).filter fun z =>
    z.1 ≤ z.2 ∧ p^2 ≤ z.1^3 ∧ z.1*z.2 < p^2 ∧ p ∣ z.1*z.2+1 ∧
    z.1.Prime ∧ z.2.Prime
  let f := fun z : ℕ × ℕ => z.1*z.2
  have large : 25 ≤ p := by omega
  have gap : P.card < S.card := (show P.card ≤ 3*p / (4 * Nat.log 2 p) from upper p hp large).trans_lt (lower p hp large)
  by_contra bad
  apply gap.not_ge
  refine le_trans (card_le_card (t := P.image f) ?_) card_image_le
  intro n hn
  obtain ⟨hi,lo,res,rough⟩ := show n < p^2 ∧ 2 ≤ n ∧ p ∣ n+1 ∧
      ∀ r ∈ range p, r.Prime → r^3 < p^2 → ¬ r ∣ n by
    simpa only [S, mem_filter, mem_range] using hn
  have np : ¬ n.Prime := fun prime => bad ⟨n,prime,hi,res⟩
  let a := n.minFac
  let b := n/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have ab : a*b = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have le : a ≤ b := Nat.minFac_le_div (by omega) np
  have small : a < p := by
    by_contra! h
    have := Nat.mul_le_mul h (h.trans le)
    rw [← sq p, ab] at this
    omega
  have bound : p^2 ≤ a^3 := by
    by_contra! h
    exact rough a (mem_range.mpr small) ha h (Nat.minFac_dvd n)
  have hb : b.Prime := by
    have lb := ha.two_le.trans le
    by_contra h
    have bd : b ∣ n := by rw [← ab]; exact dvd_mul_left b a
    have aux : a ≤ b.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
        ((Nat.minFac_dvd b).trans bd)
    have bb : a^2 ≤ b := (Nat.pow_le_pow_left aux 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    have con : a^3 ≤ n := by
      rw [show a^3 = a * a^2 by ring, ← ab]
      exact Nat.mul_le_mul_left _ bb
    omega
  have top : b^3 < p^4 := by
    have z : p^2*b^3 < p^2*p^4 := calc
      _ ≤ a^3*b^3 := Nat.mul_le_mul_right _ bound
      _ = n^3 := by rw [← mul_pow, ab]
      _ < (p^2)^3 := Nat.pow_lt_pow_left hi (by decide)
      _ = _ := by ring
    exact lt_of_not_ge (fun h => z.not_ge (Nat.mul_le_mul_left _ h))
  have bh : b < p^2 := (Nat.le_mul_of_pos_left b ha.pos).trans_lt (ab.trans_lt hi)
  refine mem_image.mpr ⟨(a,b), ?_, ab⟩
  simp only [P, mem_filter, mem_product, mem_range]
  have dvd : p ∣ a*b+1 := by rwa [ab]
  exact ⟨⟨small,bh,top⟩,le,bound,ab.trans_lt hi,dvd,ha,hb⟩

end OMA.R_oeis_a361460_R2_H1_R1