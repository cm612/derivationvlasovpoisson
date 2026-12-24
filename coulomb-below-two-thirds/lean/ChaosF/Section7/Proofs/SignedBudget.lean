module

public import ChaosF.Section6.Proofs.MatchingBudget

@[expose] public section

namespace ChaosF.S7

open S6

/-- Elementary rate arithmetic for the restoration estimate. The exponents
already allow for a small loss from a fixed constant and a polylogarithm. -/
theorem signed_stage_normalized (x : ℝ) (hx : 1 ≤ x) (M : ℕ)
    (m V v W t : ℝ) (hm : 0 ≤ m) (hV : 0 ≤ V) (hv : 0 < v) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hm' : m ≤ x^(-0.01895:ℝ)) (hV' : V ≤ x^(-0.100372:ℝ))
    (hv' : v ≤ x^(-0.141731:ℝ)) (hW' : W ≤ x^(0.041363:ℝ)) (ht' : t ≤ x^(0.100316:ℝ))
    (hM : (M:ℝ) ≤ x^(0.000001:ℝ))
    (hlo : x^(0.041387:ℝ) ≤ (2:ℝ)^M) (hhi : (2:ℝ)^M ≤ 2*x^(0.041387:ℝ)) :
    (2*(M:ℝ)+1)*m + 10*(Real.sqrt (t*V) + (M:ℝ)*Real.sqrt (t*v*W) +
      (2:ℝ)^M*v*t + W/2^M) ≤ 53*x^(-0.000024:ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hmono (a b : ℝ) (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have h₁ : (2*(M:ℝ)+1)*m ≤ 3*x^(-0.000024:ℝ) := by
    have h0 : (1:ℝ) ≤ x^(0.000001:ℝ) := by simpa using hmono 0 0.000001 (by norm_num)
    calc
      _ ≤ (3*x^(0.000001:ℝ))*x^(-0.01895:ℝ) := by gcongr; linarith
      _ = 3*x^(-0.018949:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₂ : Real.sqrt (t*V) ≤ x^(-0.000024:ℝ) := by
    calc
      _ ≤ Real.sqrt (x^(0.100316:ℝ)*x^(-0.100372:ℝ)) := by
        apply Real.sqrt_le_sqrt
        gcongr
      _ = x^(-0.000028:ℝ) := by rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  have h₃ : (M:ℝ)*Real.sqrt (t*v*W) ≤ x^(-0.000024:ℝ) := by
    calc
      _ ≤ x^(0.000001:ℝ)*Real.sqrt (x^(0.100316:ℝ)*x^(-0.141731:ℝ)*x^(0.041363:ℝ)) := by
        apply mul_le_mul hM _ (Real.sqrt_nonneg _) (by positivity)
        apply Real.sqrt_le_sqrt
        gcongr
      _ = x^(-0.000025:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le,
          ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  have h₄ : (2:ℝ)^M*v*t ≤ 2*x^(-0.000024:ℝ) := by
    calc
      _ ≤ (2*x^(0.041387:ℝ))*x^(-0.141731:ℝ)*x^(0.100316:ℝ) := by gcongr
      _ = 2*(x^(0.041387:ℝ)*x^(-0.141731:ℝ)*x^(0.100316:ℝ)) := by ring
      _ = 2*x^(-0.000028:ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by norm_num)) (by norm_num)
  have h₅ : W/(2:ℝ)^M ≤ x^(-0.000024:ℝ) := by
    calc
      _ ≤ x^(0.041363:ℝ)/x^(0.041387:ℝ) := by
        calc
          W/(2:ℝ)^M ≤ x^(0.041363:ℝ)/(2:ℝ)^M := div_le_div_of_nonneg_right hW' (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = x^(-0.000024:ℝ) := by rw [← Real.rpow_sub hx0]; norm_num
      _ ≤ _ := hmono _ _ (by norm_num)
  linarith

/-- Tune the depth for the sharper restoration price of signed increments. -/
theorem signed_stage_tuning (a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let x : ℝ := N
      let p := x^(0.100315:ℝ)
      let t := (a+1)*p
      ∃ M : ℕ, 1 ≤ t ∧ t ≤ x^(0.100316:ℝ) ∧
        (M:ℝ) ≤ x^(0.000001:ℝ) ∧ x^(0.041387:ℝ) ≤ (2:ℝ)^M ∧
        (2:ℝ)^M ≤ 2*x^(0.041387:ℝ) ∧
        (2:ℝ)^(M+3) * Real.exp (-t) ≤ Real.exp (-a*p) ∧
        53*x^(-0.000024:ℝ) ≤ x^(-0.00001:ℝ) := by
  obtain ⟨N₁,h₁⟩ := matching_stage_tuning a ha
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.rpow_threshold_nat 0.000001 (a+1) (by norm_num)
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.rpow_threshold_nat 0.000014 53 (by norm_num)
  let B := 1 + 0.041387 / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨N₄,h₄⟩ := RepulsiveChaos.polylog_le_rpow 0.000001 B (by norm_num) 1 hB
  refine ⟨max (max N₁ N₂) (max N₃ N₄),?_⟩
  intro N hN
  obtain ⟨K,hK,ht,_,_,hlo,_,hp,_⟩ := h₁ N (by omega)
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : (0:ℝ) < N := by linarith
  have hs : (1:ℝ) ≤ (N:ℝ)^(0.041387:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0:ℝ) ≤ 0.041387 by norm_num)
  obtain ⟨J,hJlo,hJhi⟩ := matching_dyadic _ hs
  let M := min K J
  have hlo' : (N:ℝ)^(0.041387:ℝ) ≤ (2:ℝ)^M := by
    rcases le_total K J with h | h
    · change _ ≤ (2:ℝ)^(min K J)
      rw [min_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le hx (show (0.041387:ℝ) ≤ 0.12 by norm_num)).trans hlo
    · change _ ≤ (2:ℝ)^(min K J)
      simpa only [min_eq_right h] using hJlo
  have hmk : M ≤ K := min_le_left _ _
  have hmj : M ≤ J := min_le_right _ _
  have hhi' : (2:ℝ)^M ≤ 2*(N:ℝ)^(0.041387:ℝ) :=
    (pow_le_pow_right₀ (by norm_num) hmj).trans hJhi
  have hMlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) M) hhi'
  rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne',
    Real.log_rpow hx0] at hMlog
  have hl₁ : (1:ℝ) ≤ RepulsiveChaos.logScale N := by
    have hx₂ : (2:ℝ) ≤ N := by exact_mod_cast hK
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*(N:ℝ))).2
    linarith [Real.exp_one_lt_d9]
  have hl₂ : Real.log N ≤ RepulsiveChaos.logScale N :=
    Real.log_le_log hx0 (by linarith)
  have hMpow : (M:ℝ) ≤ (N:ℝ)^(0.000001:ℝ) := by
    refine (show (M:ℝ) ≤ B*RepulsiveChaos.logScale N from ?_).trans
      (by simpa using h₄ N (by omega))
    dsimp [B]
    have hs₁ := mul_le_mul_of_nonneg_right hl₁ hlog.le
    have hs₂ := mul_le_mul_of_nonneg_left hl₂ (by norm_num : (0:ℝ) ≤ 0.041387)
    rw [← le_div_iff₀ hlog] at hMlog
    refine hMlog.trans ?_
    rw [div_le_iff₀ hlog]
    field_simp
    nlinarith
  refine ⟨M,ht,?_,hMpow,hlo',hhi',?_,?_⟩
  · calc
      _ ≤ (N:ℝ)^(0.000001:ℝ)*(N:ℝ)^(0.100315:ℝ) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : M+3 ≤ K+3))
      (Real.exp_nonneg _)).trans hp
  · calc
      _ ≤ (N:ℝ)^(0.000014:ℝ)*(N:ℝ)^(-0.000024:ℝ) :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num

/-- Rescale the numerical bound by the target size, without changing the
random variables or their conditional moments. -/
theorem signed_stage_scaled (x : ℝ) (hx : 1 ≤ x) (M : ℕ)
    (B m V v W t : ℝ) (hB : 0 < B)
    (hm : 0 ≤ m) (hV : 0 ≤ V) (hv : 0 < v) (hW : 0 ≤ W) (ht : 0 ≤ t)
    (hm' : m / B ≤ x^(-0.01895:ℝ)) (hV' : V / B^2 ≤ x^(-0.100372:ℝ))
    (hv' : v / B ≤ x^(-0.141731:ℝ)) (hW' : W / B ≤ x^(0.041363:ℝ))
    (ht' : t ≤ x^(0.100316:ℝ)) (hM : (M:ℝ) ≤ x^(0.000001:ℝ))
    (hlo : x^(0.041387:ℝ) ≤ (2:ℝ)^M) (hhi : (2:ℝ)^M ≤ 2*x^(0.041387:ℝ)) :
    (2*(M:ℝ)+1)*m + 10*(Real.sqrt (t*V) + (M:ℝ)*Real.sqrt (t*v*W) +
      (2:ℝ)^M*v*t + W/2^M) ≤ B*(53*x^(-0.000024:ℝ)) := by
  have hs (y z : ℝ) (hy : y = B^2*z) : Real.sqrt y = B*Real.sqrt z := by
    rw [hy, Real.sqrt_mul (by positivity),Real.sqrt_sq hB.le]
  have hVeq : Real.sqrt (t*V) = B*Real.sqrt (t*(V/B^2)) :=
    hs _ _ (by field_simp)
  have hWeq : Real.sqrt (t*v*W) = B*Real.sqrt (t*(v/B)*(W/B)) :=
    hs _ _ (by field_simp)
  have hb := signed_stage_normalized x hx M (m/B) (V/B^2) (v/B) (W/B) t
    (by positivity) (by positivity) (by positivity) (by positivity) ht
    hm' hV' hv' hW' ht' hM hlo hhi
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hb hB.le)
  rw [hVeq,hWeq]
  field_simp

end ChaosF.S7
