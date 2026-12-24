module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set

lemma mid_logScale_one_le (N : ℕ) (hN : 2≤N) : 1≤logScale N := by
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hlog : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hh
    linarith
  unfold logScale RepulsiveChaos.logScale
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hn]

/-- A logarithmic number of dyadic scales covers any fixed power of N. -/
theorem mid_dyadic_count (N k : ℕ) (hN : 2≤N) :
    ∃ J : ℕ, (N:ℝ)^k < (2:ℝ)^J ∧ (J:ℝ)≤(2*k+3)*logScale N := by
  let J := ⌈(2*(k:ℝ)+2)*logScale N⌉₊
  have hL := mid_logScale_one_le N hN
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at hh
    linarith
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : Real.log (N:ℝ)<logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hNp.ne']
    linarith
  have hj : (2*(k:ℝ)+2)*logScale N≤(J:ℝ) := Nat.le_ceil _
  refine ⟨J,?_,?_⟩
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right hlog2 (show 0≤(J:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hlogN.le (show 0≤(k:ℝ) by positivity)]
  · have h := Nat.ceil_lt_add_one (show 0≤(2*(k:ℝ)+2)*logScale N by positivity)
    dsimp [J]
    linarith

/-- Minimal downwards dyadic family: every retained radius is at least a,
the terminal cutoff lies strictly below a, and the count is bounded by
the available logarithmic cover. -/
theorem mid_dyadic_down (R a : ℝ) (hR : 0<R) (ha : 0<a) (J₀ : ℕ)
    (hcover : R/(2:ℝ)^J₀<a) :
    ∃ J : ℕ, J≤J₀ ∧ R/(2:ℝ)^J<a ∧
      (∀ j<J,a≤R/(2:ℝ)^j) := by
  let p := fun J : ℕ=>R/(2:ℝ)^J<a
  have hex : ∃ J,p J := ⟨J₀,hcover⟩
  exact ⟨Nat.find hex,Nat.find_min' hex hcover,Nat.find_spec hex,
    fun j hj=>le_of_not_gt (Nat.find_min hex hj)⟩

/-- Minimal upwards dyadic family, capped at R only at its last endpoint.
Every preceding endpoint is below R, and the last reaches R. -/
theorem mid_dyadic_up (h R : ℝ) (hh : 0<h) (hR : h≤R) (J₀ : ℕ)
    (hcover : R≤h*(2:ℝ)^J₀) :
    ∃ J : ℕ, J≤J₀ ∧ R≤h*(2:ℝ)^J ∧ (∀ j<J,h*(2:ℝ)^j<R) := by
  let p := fun J : ℕ=>R≤h*(2:ℝ)^J
  have hex : ∃ J,p J := ⟨J₀,hcover⟩
  exact ⟨Nat.find hex,Nat.find_min' hex hcover,Nat.find_spec hex,
    fun j hj=>lt_of_not_ge (Nat.find_min hex hj)⟩

end ChaosF.Proofs
