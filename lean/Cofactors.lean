import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Deterministic part of the digit-sum criterion for Erdős problem 700(i).
The concentration and density estimates are proved separately in the paper. -/
namespace Cofactors
open Nat

def values (n : ℕ) : Set ℕ :=
  {z | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ z = Nat.gcd n (n.choose k)}

noncomputable def f (n : ℕ) : ℕ := sInf (values n)

def ds (q n : ℕ) : ℕ := (q.digits n).sum

def Balanced (m t : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → ∃ L : ℕ,
    (∀ a : ℕ, 1 ≤ a → a < m → 5 * ((q - 1) * L) ≤ 14 * ds q (t * a)) ∧
    14 * (ds q (t * m) + (q - 1) * m.factorization q) ≤ 10 * ((q - 1) * L)

theorem divisibility {m t j : ℕ} (hj : 0 < j) (hjm : j < m) (h : Balanced m t) :
    m ∣ (t*m).choose (t*j) := by
  have hk := Nat.mul_le_mul_left t hjm.le
  apply (Nat.factorization_prime_le_iff_dvd (by omega) (Nat.choose_ne_zero hk)).mp
  intro q hq
  by_cases hd : q ∣ m
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨L, low, high⟩ := h q hq hd
    have h₁ := low j hj hjm
    have h₂ := low (m-j) (by omega) (by omega)
    rw [Nat.mul_sub] at h₂
    unfold ds at h₁ h₂ high
    rw [Nat.factorization_def _ hq]
    rw [Nat.factorization_def _ hq] at high
    rw [Nat.factorization_def _ hq]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q - 1 by have := hq.two_le; omega)
    rw [sub_one_mul_padicValNat_choose_eq_sub_sum_digits hk]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

theorem equality {m p : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hmp : m < p)
    (divs : ∀ j, 0 < j → j < m → m ∣ (p*m).choose (p*j)) :
    f (p*m) = m := by
  have : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have pm : 0 < p*m := by positivity
  have inSet : m ∈ values (p*m) := by
    refine ⟨p, hp.one_lt, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left p hm
      omega
    · have h := Choose.choose_mul_mul_modEq_choose_nat (a:=m) (b:=1) (p:=p)
      rw [mul_one, Nat.choose_one_right] at h
      have nd : ¬ p ∣ (p*m).choose p := fun d =>
        (Nat.le_of_dvd (by omega : 0 < m) ((h.dvd_iff dvd_rfl).mp d)).not_gt hmp
      have dm := divs 1 (by decide) (by omega)
      rw [mul_one] at dm
      rw [(hp.coprime_iff_not_dvd.mpr nd).gcd_mul_left_cancel, Nat.gcd_eq_left dm]
  apply le_antisymm (Nat.sInf_le inSet)
  have lower : ∀ z ∈ values (p*m), m ≤ z := by
    rintro z ⟨k, hk, hk', rfl⟩
    have hpos := Nat.gcd_pos_of_pos_left ((p*m).choose k) pm
    by_cases h : p ∣ k
    · obtain ⟨j,rfl⟩ := h
      have hj : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < p*j)
      have hjm : j < m := Nat.lt_of_mul_lt_mul_left (by omega : p*j < p*m)
      exact Nat.le_of_dvd hpos (Nat.dvd_gcd (Nat.dvd_mul_left _ _) (divs j hj hjm))
    · have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=p*m) (k:=k) (p:=p)
      have hz : 0 < k % p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
      rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt hz, zero_mul] at hmod
      exact hmp.le.trans (Nat.le_of_dvd hpos (Nat.dvd_gcd (Nat.dvd_mul_right _ _)
        ((hmod.dvd_iff dvd_rfl).mpr (dvd_zero _))))
  exact lower _ (Nat.sInf_mem ⟨m, inSet⟩)

theorem balanced_equality {m p : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hmp : m < p)
    (h : Balanced m p) : f (m*p) = m := by
  rw [Nat.mul_comm m p]
  exact equality hp hm hmp (fun _ hj hjm => divisibility hj hjm h)
end Cofactors
