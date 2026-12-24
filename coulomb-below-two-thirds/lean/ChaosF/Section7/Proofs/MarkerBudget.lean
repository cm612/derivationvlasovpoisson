module

public import ChaosF.Section6.Proofs.MatchingBudget

@[expose] public section

namespace ChaosF.S7

open S6

/-- Elementary rate arithmetic for the restoration estimate. The exponents
already allow for a small loss from a fixed constant and a polylogarithm. -/
theorem marker_stage_normalized (x : ℝ) (hx : 1 ≤ x) (M : ℕ)
    (m V v W t : ℝ) (hm : 0 ≤ m) (hV : 0 ≤ V) (hv : 0 < v) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hm' : m ≤ x^(-0.15:ℝ)) (hV' : V ≤ x^(-0.10037:ℝ))
    (hv' : v ≤ x^(-0.10042:ℝ)) (hW' : W ≤ x^(-0.20:ℝ)) (ht' : t ≤ x^(0.100320:ℝ))
    (hM : (M:ℝ) ≤ x^(0.001:ℝ))
    (hlo : x^(0.00004:ℝ) ≤ (2:ℝ)^M) (hhi : (2:ℝ)^M ≤ 2*x^(0.00004:ℝ)) :
    (2*(M:ℝ)+1)*m + 10*(Real.sqrt (t*V) + (M:ℝ)*Real.sqrt (t*v*W) +
      (2:ℝ)^M*v*t + W/2^M) ≤ 53*x^(-0.000025:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hmono (a b : ℝ) (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have h₁ : (2*(M:ℝ)+1)*m ≤ 3*x^(-0.000025:ℝ) := by
    have h0 : (1:ℝ) ≤ x^(0.001:ℝ) := by simpa using hmono 0 0.001 (by norm_num)
    calc
      _ ≤ (3*x^(0.001:ℝ))*x^(-0.15:ℝ) := by gcongr; linarith
      _ = 3*x^(-0.149:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₂ : Real.sqrt (t*V) ≤ x^(-0.000025:ℝ) := by
    calc
      _ ≤ Real.sqrt (x^(0.100320:ℝ)*x^(-0.10037:ℝ)) := by
        apply Real.sqrt_le_sqrt
        gcongr
      _ = _ := by rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  have h₃ : (M:ℝ)*Real.sqrt (t*v*W) ≤ x^(-0.000025:ℝ) := by
    calc
      _ ≤ x^(0.001:ℝ)*Real.sqrt (x^(0.100320:ℝ)*x^(-0.10042:ℝ)*x^(-0.20:ℝ)) := by
        apply mul_le_mul hM _ (Real.sqrt_nonneg _) (by positivity)
        apply Real.sqrt_le_sqrt
        gcongr
      _ = x^(-0.09905:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  have h₄ : (2:ℝ)^M*v*t ≤ 2*x^(-0.000025:ℝ) := by
    calc
      _ ≤ (2*x^(0.00004:ℝ))*x^(-0.10042:ℝ)*x^(0.100320:ℝ) := by gcongr
      _ = 2*(x^(0.00004:ℝ)*x^(-0.10042:ℝ)*x^(0.100320:ℝ)) := by ring
      _ = 2*x^(-0.00006:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₅ : W/(2:ℝ)^M ≤ x^(-0.000025:ℝ) := by
    calc
      _ ≤ x^(-0.20:ℝ)/x^(0.00004:ℝ) := by
        calc
          W/(2:ℝ)^M ≤ x^(-0.20:ℝ)/(2:ℝ)^M := div_le_div_of_nonneg_right hW' (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = x^(-0.20004:ℝ) := by rw [← Real.rpow_sub hx0]; norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  linarith

/-- A smaller depth is needed for the marker cap in the inner cases. -/
theorem marker_stage_tuning (a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let x : ℝ := N
      let p := x^(0.100315:ℝ)
      let t := (a+1)*p
      ∃ M : ℕ, 1 ≤ t ∧ t ≤ x^(0.100320:ℝ) ∧
        (M:ℝ) ≤ x^(0.001:ℝ) ∧ x^(0.00004:ℝ) ≤ (2:ℝ)^M ∧
        (2:ℝ)^M ≤ 2*x^(0.00004:ℝ) ∧
        (2:ℝ)^(M+3) * Real.exp (-t) ≤ Real.exp (-a*p) ∧
        53*x^(-0.000025:ℝ) ≤ x^(-0.00001:ℝ) := by
  obtain ⟨N₁,h₁⟩ := matching_stage_tuning a ha
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.rpow_threshold_nat 0.000005 (a+1) (by norm_num)
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.rpow_threshold_nat 0.000015 53 (by norm_num)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN
  obtain ⟨K,hK,ht,_,hm,hlo,_,hp,_⟩ := h₁ N (by omega)
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : (0:ℝ) < N := by linarith
  have hs : (1:ℝ) ≤ (N:ℝ)^(0.00004:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0:ℝ) ≤ 0.00004 by norm_num)
  obtain ⟨J,hJlo,hJhi⟩ := matching_dyadic _ hs
  let M := min K J
  have hlo' : (N:ℝ)^(0.00004:ℝ) ≤ (2:ℝ)^M := by
    rcases le_total K J with h | h
    · change _ ≤ (2:ℝ)^(min K J)
      rw [min_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le hx (show (0.00004:ℝ) ≤ 0.12 by norm_num)).trans hlo
    · change _ ≤ (2:ℝ)^(min K J)
      simpa only [min_eq_right h] using hJlo
  have hmk : M ≤ K := min_le_left _ _
  have hmj : M ≤ J := min_le_right _ _
  have hhi' : (2:ℝ)^M ≤ 2*(N:ℝ)^(0.00004:ℝ) :=
    (pow_le_pow_right₀ (by norm_num) hmj).trans hJhi
  refine ⟨M,ht,?_,(by exact_mod_cast hmk : (M:ℝ) ≤ K).trans hm,hlo',hhi',?_,?_⟩
  · calc
      _ ≤ (N:ℝ)^(0.000005:ℝ)*(N:ℝ)^(0.100315:ℝ) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : M+3 ≤ K+3))
      (Real.exp_nonneg _)).trans hp
  · calc
      _ ≤ (N:ℝ)^(0.000015:ℝ)*(N:ℝ)^(-0.000025:ℝ) :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num

/-- Rescale the numerical bound by the target size, without changing the
random variables or their conditional moments. -/
theorem marker_stage_scaled (x : ℝ) (hx : 1 ≤ x) (M : ℕ)
    (B m V v W t : ℝ) (hB : 0 < B)
    (hm : 0 ≤ m) (hV : 0 ≤ V) (hv : 0 < v) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hm' : m / B ≤ x^(-0.15:ℝ)) (hV' : V / B^2 ≤ x^(-0.10037:ℝ))
    (hv' : v / B ≤ x^(-0.10042:ℝ)) (hW' : W / B ≤ x^(-0.20:ℝ))
    (ht' : t ≤ x^(0.100320:ℝ)) (hM : (M:ℝ) ≤ x^(0.001:ℝ))
    (hlo : x^(0.00004:ℝ) ≤ (2:ℝ)^M) (hhi : (2:ℝ)^M ≤ 2*x^(0.00004:ℝ)) :
    (2*(M:ℝ)+1)*m + 10*(Real.sqrt (t*V) + (M:ℝ)*Real.sqrt (t*v*W) +
      (2:ℝ)^M*v*t + W/2^M) ≤ B*(53*x^(-0.000025:ℝ)) := by
  have hs (y z : ℝ) (hy : y = B^2*z) : Real.sqrt y = B*Real.sqrt z := by
    rw [hy, Real.sqrt_mul (by positivity),Real.sqrt_sq hB.le]
  have hVeq : Real.sqrt (t*V) = B*Real.sqrt (t*(V/B^2)) :=
    hs _ _ (by field_simp)
  have hWeq : Real.sqrt (t*v*W) = B*Real.sqrt (t*(v/B)*(W/B)) :=
    hs _ _ (by field_simp)
  have hb := marker_stage_normalized x hx M (m/B) (V/B^2) (v/B) (W/B) t
    (by positivity) (by positivity) (by positivity) (by positivity) ht
    hm' hV' hv' hW' ht' hM hlo hhi
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hb hB.le)
  rw [hVeq,hWeq]
  field_simp

end ChaosF.S7
