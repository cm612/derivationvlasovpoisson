module

public import RepulsiveChaos.Long.End.Log
public import RepulsiveChaos.Restart.Pure.Canon
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S6

open Filter

/-- Every real interval `[x,2x]` with `x≥1` contains a natural power of two. -/
theorem matching_dyadic (x : ℝ) (hx : 1 ≤ x) :
    ∃ j : ℕ, x ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*x := by
  have hex : ∃ j : ℕ, x ≤ (2:ℝ)^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
    exact ⟨j,hj.le⟩
  classical
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h,pow_zero]; linarith
  · have hm := Nat.find_min hex (Nat.pred_lt h.ne')
    push Not at hm
    rw [Nat.pred_eq_sub_one] at hm
    have hstep : (2:ℝ)^Nat.find hex = (2:ℝ)^(Nat.find hex - 1)*2 := by
      rw [← pow_succ]; congr 1; omega
    rw [hstep]
    linarith

/-- Elementary rate arithmetic for the restoration estimate. The exponents
already allow for a small loss from a fixed constant and a polylogarithm. -/
theorem matching_stage_numeric (x : ℝ) (hx : 1 ≤ x) (M : ℕ)
    (m V v W t : ℝ) (hm : 0 ≤ m) (hV : 0 ≤ V) (hv : 0 < v) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hm' : m ≤ x^(-0.07:ℝ)) (hV' : V ≤ x^(-0.10018:ℝ))
    (hv' : v ≤ x^(-0.26:ℝ)) (hW' : W ≤ x^(0.094:ℝ)) (ht' : t ≤ x^(0.10033:ℝ))
    (hM : (M:ℝ) ≤ x^(0.001:ℝ))
    (hlo : x^(0.12:ℝ) ≤ (2:ℝ)^M) (hhi : (2:ℝ)^M ≤ 2*x^(0.12:ℝ)) :
    (2*(M:ℝ)+1)*m + 10*(Real.sqrt (t*V) + (M:ℝ)*Real.sqrt (t*v*W) +
      (2:ℝ)^M*v*t + W/2^M) ≤ 53*x^(0.000075:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hmono (a b : ℝ) (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have h₁ : (2*(M:ℝ)+1)*m ≤ 3*x^(0.000075:ℝ) := by
    have h0 : (1:ℝ) ≤ x^(0.001:ℝ) := by simpa using hmono 0 0.001 (by norm_num)
    calc
      _ ≤ (3*x^(0.001:ℝ))*x^(-0.07:ℝ) := by gcongr <;> linarith
      _ = 3*x^(-0.069:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₂ : Real.sqrt (t*V) ≤ x^(0.000075:ℝ) := by
    calc
      _ ≤ Real.sqrt (x^(0.10033:ℝ)*x^(-0.10018:ℝ)) := by
        apply Real.sqrt_le_sqrt
        gcongr
      _ = _ := by rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have h₃ : (M:ℝ)*Real.sqrt (t*v*W) ≤ x^(0.000075:ℝ) := by
    calc
      _ ≤ x^(0.001:ℝ)*Real.sqrt (x^(0.10033:ℝ)*x^(-0.26:ℝ)*x^(0.094:ℝ)) := by
        apply mul_le_mul hM _ (Real.sqrt_nonneg _) (by positivity)
        apply Real.sqrt_le_sqrt
        gcongr
      _ = x^(-0.031835:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  have h₄ : (2:ℝ)^M*v*t ≤ 2*x^(0.000075:ℝ) := by
    calc
      _ ≤ (2*x^(0.12:ℝ))*x^(-0.26:ℝ)*x^(0.10033:ℝ) := by gcongr
      _ = 2*(x^(0.12:ℝ)*x^(-0.26:ℝ)*x^(0.10033:ℝ)) := by ring
      _ = 2*x^(-0.03967:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₅ : W/(2:ℝ)^M ≤ x^(0.000075:ℝ) := by
    calc
      _ ≤ x^(0.094:ℝ)/x^(0.12:ℝ) := by
        calc
          W/(2:ℝ)^M ≤ x^(0.094:ℝ)/(2:ℝ)^M := div_le_div_of_nonneg_right hW' (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = x^(-0.026:ℝ) := by rw [← Real.rpow_sub hx0]; norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  linarith

/-- Choose the dyadic depth at exponent .12. Its logarithmic size absorbs
the union-bound prefactor at confidence `(a+1)p`. -/
theorem matching_stage_tuning (a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let x : ℝ := N
      let p := x^(0.100315:ℝ)
      let t := (a+1)*p
      ∃ M : ℕ, 2 ≤ N ∧ 1 ≤ t ∧ t ≤ x^(0.10033:ℝ) ∧
        (M:ℝ) ≤ x^(0.001:ℝ) ∧ x^(0.12:ℝ) ≤ (2:ℝ)^M ∧
        (2:ℝ)^M ≤ 2*x^(0.12:ℝ) ∧
        (2:ℝ)^(M+3) * Real.exp (-t) ≤ Real.exp (-a*p) ∧
        53*x^(0.000075:ℝ) ≤ x^(0.000111:ℝ) := by
  let B := 1 + 0.12 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨N₁,hN₁⟩ := RepulsiveChaos.polylog_le_rpow 0.001 B (by norm_num) 1 hB
  obtain ⟨N₂,hN₂⟩ :=
    RepulsiveChaos.polylog_le_rpow 0.05 (Real.log 16 + 0.12) (by norm_num) 1
      (by have := Real.log_nonneg (show (1:ℝ) ≤ 16 by norm_num); linarith)
  obtain ⟨N₃,hN₃⟩ := RepulsiveChaos.rpow_threshold_nat 0.000015 (a+1) (by norm_num)
  obtain ⟨N₄,hN₄⟩ := RepulsiveChaos.rpow_threshold_nat 0.000036 53 (by norm_num)
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)),?_⟩
  intro N hN
  have h2 : 2 ≤ N := by omega
  have hx2 : (2:ℝ) ≤ N := by exact_mod_cast h2
  have hx1 : (1:ℝ) ≤ N := by linarith
  have hx0 : (0:ℝ) < N := by linarith
  have hl0 : (1:ℝ) ≤ RepulsiveChaos.logScale N := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*(N:ℝ))).2
    linarith [Real.exp_one_lt_d9]
  have hl : Real.log N ≤ RepulsiveChaos.logScale N := by
    apply Real.log_le_log hx0
    linarith
  have hx12 : (1:ℝ) ≤ (N:ℝ)^(0.12:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0:ℝ) ≤ 0.12 by norm_num)
  obtain ⟨M,hlo,hhi⟩ := matching_dyadic _ hx12
  refine ⟨M,h2,?_,?_,?_,hlo,hhi,?_,?_⟩
  · have hp : (1:ℝ) ≤ (N:ℝ)^(0.100315:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0:ℝ) ≤ 0.100315 by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hp
  · calc
      _ ≤ (N:ℝ)^(0.000015:ℝ)*(N:ℝ)^(0.100315:ℝ) :=
        mul_le_mul_of_nonneg_right (hN₃ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  · have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) M) hhi
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne',
      Real.log_rpow hx0] at hlog
    have hM : (M:ℝ) ≤ B * RepulsiveChaos.logScale N := by
      dsimp [B]
      rw [← le_div_iff₀ hlog2] at hlog
      have h1 : (Real.log 2 + 0.12 * Real.log N) / Real.log 2 ≤
          (1 + 0.12 / Real.log 2) * RepulsiveChaos.logScale N := by
        rw [div_le_iff₀ hlog2]
        have hx := mul_le_mul_of_nonneg_right hl0 hlog2.le
        have hs := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 0.12)
        field_simp
        nlinarith
      exact hlog.trans h1
    exact hM.trans (by simpa using hN₁ N (by omega))
  · have hpref : (2:ℝ)^(M+3) ≤ 16*(N:ℝ)^(0.12:ℝ) := by
      rw [pow_add]
      calc
        _ ≤ (2*(N:ℝ)^(0.12:ℝ))*(2:ℝ)^3 := mul_le_mul_of_nonneg_right hhi (by positivity)
        _ = _ := by ring
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) hpref
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at hlog
    have hb0 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have hlog' : Real.log ((2:ℝ)^(M+3)) ≤ (N:ℝ)^(0.100315:ℝ) := by
      apply hlog.trans
      have hr := mul_le_mul_of_nonneg_right hl0 hb0
      have hl' := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 0.12 by norm_num)
      calc
        _ ≤ (Real.log 16+0.12) * RepulsiveChaos.logScale N := by nlinarith
        _ ≤ (N:ℝ)^(0.05:ℝ) := by simpa using hN₂ N (by omega)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [← Real.exp_log (pow_pos (by norm_num : (0:ℝ)<2) (M+3)), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · calc
      _ ≤ (N:ℝ)^(0.000036:ℝ)*(N:ℝ)^(0.000075:ℝ) :=
        mul_le_mul_of_nonneg_right (hN₄ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num

end ChaosF.S6
