import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace Disp

open Finset BigOperators

def aN (p T : ℝ) : ℝ := p * T
def bN (p T : ℝ) : ℝ := (1 - p) * T
def Pavg (p T : ℝ) : ℝ := p ^ 2 * T / 2
def Mavg (p T : ℝ) : ℝ := p * (1 - p) * T

theorem ab_sum (p T : ℝ) : aN p T + bN p T = T := by
  unfold aN bN; ring

theorem Mavg_eq (p T : ℝ) :
    Mavg p T = aN p T - 2 * Pavg p T := by
  unfold Mavg aN Pavg; ring

/-- Theorem guaranteeing that the margin buffer 2 * Pavg > 1
    from a Chebyshev-type lower bound -/
theorem buffer_exceeds_one_of_chebyshev
    (p T c : ℝ)
    (hT : 1 < T) (hc : 0 < c)
    (hCheb : c * (T / Real.log T) ≤ aN p T)
    (hLarge : (Real.log T) ^ 2 < c ^ 2 * T) :
    1 < 2 * Pavg p T := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hTpos : 0 < T := by linarith
  have hLsq : 0 < (Real.log T) ^ 2 := sq_pos_of_pos hlog
  have hnonneg : 0 ≤ c * (T / Real.log T) := by positivity
  have hsq :
      (c * (T / Real.log T)) ^ 2 ≤ (aN p T) ^ 2 :=
    pow_le_pow_left₀ hnonneg hCheb 2
  have hPeq : 2 * Pavg p T = (aN p T) ^ 2 / T := by
    unfold Pavg aN
    field_simp
  have hdiv :
      (c * (T / Real.log T)) ^ 2 / T ≤
        (aN p T) ^ 2 / T :=
    div_le_div_of_nonneg_right hsq (le_of_lt hTpos)
  have hsimp :
      (c * (T / Real.log T)) ^ 2 / T =
        c ^ 2 * T / (Real.log T) ^ 2 := by
    field_simp
  have hgt1 : 1 < c ^ 2 * T / (Real.log T) ^ 2 :=
    (one_lt_div hLsq).mpr hLarge
  linarith

end Disp

namespace LegendreBridge

open Finset

/-- Set of odd integers in the interval (n^2, (n+1)^2) -/
def oddSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1)).filter Odd

/-- Set of odd primes in the interval (n^2, (n+1)^2) -/
def primeSet (n : ℕ) : Finset ℕ :=
  (oddSet n).filter Nat.Prime

def T_val (n : ℕ) : ℝ := (oddSet n).card
def a_val (n : ℕ) : ℝ := (primeSet n).card
def p_val (n : ℕ) : ℝ := a_val n / T_val n

/-- Lemma deriving the existence of a prime in the interval
    from buffer capacity 1 < 2 * Pavg -/
lemma exists_prime_in_legendre_of_buffer {n : ℕ} (hn : 2 ≤ n)
    (hBuf : 1 < 2 * Disp.Pavg (p_val n) (T_val n)) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  have ha_pos : 0 < a_val n := by
    by_contra hle
    push Not at hle
    have ha0 : a_val n = 0 := by
      have hnonneg : 0 ≤ a_val n := Nat.cast_nonneg _
      linarith
    unfold Disp.Pavg p_val at hBuf
    rw [ha0] at hBuf
    simp at hBuf
    linarith
  have hcard : 0 < (primeSet n).card := Nat.cast_pos.mp ha_pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  simp only [primeSet, oddSet, mem_filter, mem_Icc] at hp
  have hsq : 4 ≤ (n + 1) ^ 2 := by nlinarith
  refine ⟨p, hp.2, by omega, by omega⟩

/-- Chebyshev-type prime lower bound condition (Legendre interval version) -/
def ChebyshevLegendreCondition (n₀ : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, n₀ ≤ n →
      1 < T_val n ∧
      c * (T_val n / Real.log (T_val n)) ≤ a_val n ∧
      (Real.log (T_val n)) ^ 2 < c ^ 2 * T_val n

/-- Standard formal statement of Legendre's Conjecture for MathDB (316127) -/
def MathDB_LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Final combined theorem:
    The Chebyshev lower bound condition (ChebyshevLegendreCondition 2) implies
    Legendre's Conjecture in MathDB form -/
theorem mathdb_legendre_of_chebyshev
    (hCheb : ChebyshevLegendreCondition 2) :
    MathDB_LegendreConjecture := by
  intro n hn1
  by_cases h1 : n = 1
  · subst h1
    exact ⟨3, by decide, by omega, by omega⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨c, hc, hC⟩ := hCheb
    obtain ⟨hT1, hClow, hClarge⟩ := hC n hn2
    have ha : Disp.aN (p_val n) (T_val n) = a_val n := by
      unfold Disp.aN p_val; field_simp
    rw [← ha] at hClow
    have hBuf : 1 < 2 * Disp.Pavg (p_val n) (T_val n) :=
      Disp.buffer_exceeds_one_of_chebyshev
        (p_val n) (T_val n) c hT1 hc hClow hClarge
    exact exists_prime_in_legendre_of_buffer hn2 hBuf

#print axioms Disp.buffer_exceeds_one_of_chebyshev
#print axioms exists_prime_in_legendre_of_buffer
#print axioms mathdb_legendre_of_chebyshev

end LegendreBridge

end
