import OMAReductions.R_oeis_a088126_R2
import Mathlib

/-!
For the even-degree branch of #429404 by @djinyus, reverse the
generating function calculation (idea credited there to @Loungeless).
Factor the triangular test before searching for a square. Each prime
power of x must occur entirely on one side of two consecutive factors.
After removing x, their cofactors have product 2 f(n,x) / x.

Source: https://oeis.org/A088126 (Amarnath Murthy, David Wasserman).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a088126_R2_H1_R1

open OMA.S_oeis_a088126

private lemma recover (n t y : ℕ) (ht : 4 ≤ t) (ev : n % 2 = 0)
    (he : (t^2*y)^2 = t*(t+1)*(n^2*t^2+n*t*(t-2)+2) *
      (2*(t+1)^((n+1)/2))^2 + t*(t^3-8*(t+1))) :
    y^2 = 8*f n (t+1)+1 := by
  have pos : 8*(t+1) < t^3 := by
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u + 4 := ⟨t-4, by omega⟩
    nlinarith [Nat.zero_le (u^3)]
  have he' : (t^2*(8*f n (t+1)+1))*t^2 =
      t*(t+1)*(n^2*t^2+n*t*(t-2)+2) * (2*(t+1)^((n+1)/2))^2 +
      t*(t^3-8*(t+1)) := by
    apply Nat.add_right_cancel (m := t*(8*(t+1)))
    rw [add_assoc, ← Nat.mul_add, Nat.sub_add_cancel pos.le,
      mul_pow, ← pow_mul, show (n+1)/2*2 = n by omega]
    have hf := OMA.R_oeis_a088126_R2.formula n t ht
    rw [pow_succ (t+1) n] at hf
    linear_combination t * hf
  have h := he.trans he'.symm
  rw [mul_pow, pow_two (t^2), mul_right_comm (t^2) (8*f n (t+1)+1)] at h
  have ht' : 0 < t := by omega
  exact Nat.mul_left_cancel (by positivity : 0 < t^2*t^2) h

/-- All of x on one side, covering in particular prime-power bases. -/
def H1 : Prop :=
  ∀ n x : ℕ, 4 ≤ n → n ≤ 104 → n ∉ ({8,20,34} : Finset ℕ) →
    n % 2 = 0 → 5 ≤ x → ∀ u v : ℕ, u*v = 2*(f n x / x) →
    ¬ (x*u+1 = v ∨ u+1 = x*v)

/-- A split of the base into two proper coprime factors. -/
def H2 : Prop :=
  ∀ n x : ℕ, 4 ≤ n → n ≤ 104 → n ∉ ({8,20,34} : Finset ℕ) →
    n % 2 = 0 → 5 ≤ x → ∀ a b : ℕ, 1 < a → 1 < b → a*b = x →
    a.Coprime b → ∀ u v : ℕ, u*v = 2*(f n x / x) → a*u+1 ≠ b*v

theorem main : H1 → H2 → OMA.R_oeis_a088126_R2.H1 := by
  intro whole split n t lo hi ex ev ht
  dsimp only
  intro _ _ Y dvdY he
  obtain ⟨y,rfl⟩ := dvdY
  have hy := recover n t y ht ev he
  obtain ⟨m,hm⟩ : ∃ m : ℕ, y = 2*m+1 := by
    have ho : y%2 = 1 := by
      have hh := congrArg (fun z : ℕ => z%2) hy
      simp only [pow_two, Nat.mul_mod y y 2] at hh
      rcases Nat.mod_two_eq_zero_or_one y with h|h
      · rw [h] at hh
        omega
      · exact h
    exact ⟨y/2, by omega⟩
  let x := t+1
  have hx : 5 ≤ x := by dsimp [x]; omega
  have htri : m*(m+1) = 2*f n x := by
    rw [hm] at hy
    dsimp only [x]
    nlinarith
  have hd : x ∣ f n x := by
    unfold f
    apply Finset.dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by have := (Finset.mem_Icc.mp hk).1; omega)) _
  have hxdiv : x ∣ m*(m+1) := by
    rw [htri]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp hxdiv
  have hc : a.Coprime b :=
    Nat.Coprime.of_dvd ha hb (Nat.coprime_self_add_right.mpr (by simp))
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have step : a*u+1 = b*v := by rw [← hu,hv]
  have prod : u*v = 2*(f n x / x) := by
    apply Nat.mul_left_cancel (by omega : 0 < x)
    calc
      x*(u*v) = (a*b)*(u*v) := by rw [hab]
      _ = (a*u)*(b*v) := by ring
      _ = m*(m+1) := by rw [← hu,← hv]
      _ = 2*f n x := htri
      _ = x*(2*(f n x / x)) := by rw [mul_left_comm x, Nat.mul_div_cancel' hd]
  by_cases ha : a = 1
  · rw [ha,one_mul] at hab step
    exact whole n x lo hi ex ev hx u v prod (.inr (hab ▸ step))
  by_cases hb : b = 1
  · rw [hb,mul_one] at hab
    rw [hb,one_mul] at step
    exact whole n x lo hi ex ev hx u v prod (.inl (hab ▸ step))
  have pos : 0 < a*b := by omega
  have pa := Nat.pos_of_mul_pos_right pos
  have pb := Nat.pos_of_mul_pos_left pos
  exact split n x lo hi ex ev hx a b (by omega) (by omega) hab hc u v prod step

end OMA.R_oeis_a088126_R2_H1_R1
