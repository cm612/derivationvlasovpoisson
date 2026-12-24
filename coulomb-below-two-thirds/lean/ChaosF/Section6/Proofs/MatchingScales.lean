module

public import ChaosF.Section6.PredDefs
public import RepulsiveChaos.Restart.Pure.Canon
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S6

noncomputable def matchJ (N : ℕ) : ℝ := N * scTau N * scRho N + likelihoodScale N * jStar N
noncomputable def matchMeanLoss (N : ℕ) : ℝ := (scRho N / scRf N)^8 + scRf N / scBf N
noncomputable def matchPriceScale (N : ℕ) : ℝ :=
  (scRf N / scRho N) * (N * scTau N * scRho N * (scTau N^2 * ff N) + likelihoodScale N * jStar N)

theorem match_p_tau (N : ℕ) (hN : 0 < N) :
    likelihoodScale N * scTau N = (N:ℝ)^(0.000121:ℝ) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  simp only [likelihoodScale, scTau, powScale, eta]
  rw [← Real.rpow_add hx]
  norm_num

theorem match_geom_budget (N : ℕ) (hN : 1 ≤ N) :
    let x : ℝ := N
    matchJ N ≤ 2*x^(0.334055:ℝ) ∧ matchMeanLoss N ≤ 2*x^(-0.411919:ℝ) ∧
      charge N/scRho N = x^(-0.434249:ℝ) ∧ matchPriceScale N ≤ 2*x^(0.093467:ℝ) := by
  let x : ℝ := N
  have hx1 : 1 ≤ x := by
    change (1:ℝ) ≤ (N:ℝ)
    exact_mod_cast hN
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hc : charge N = x^(-1:ℝ) := by simp [charge, x, Real.rpow_neg_one]
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hb : scBf N = x^(-0.09:ℝ) := by norm_num [scBf,powScale,eta,x]
  have hp : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
  have hj : likelihoodScale N * jStar N = x^(-0.461598:ℝ) := by
    rw [jStar, hp, hc, hρ, hR, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_sub hx0, ← Real.rpow_add hx0]
    norm_num
  have hJ : x * scTau N * scRho N = x^(0.334055:ℝ) := by
    rw [hτ,hρ]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hpJ : x^(-0.461598:ℝ) ≤ x^(0.334055:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hff : ff N = x^(-0.104032:ℝ) := by
    unfold ff
    change x * scTau N * scRf N^2 = _
    rw [hτ,hR, ← Real.rpow_mul_natCast hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hprice₁ : (x*scTau N*scRho N)*(scTau N^2*ff N) = x^(0.029635:ℝ) := by
    rw [hJ,hτ,hff, ← Real.rpow_mul_natCast hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have hprice₂ : scRf N / scRho N = x^(0.063832:ℝ) := by
    rw [hR,hρ, ← Real.rpow_sub hx0]
    norm_num
  have hmean₁ : (scRho N/scRf N)^8 = x^(-0.510656:ℝ) := by
    rw [hρ,hR, ← Real.rpow_sub hx0, ← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hmean₂ : scRf N/scBf N = x^(-0.411919:ℝ) := by
    rw [hR,hb,← Real.rpow_sub hx0]
    norm_num
  refine ⟨?_,?_,?_,?_⟩
  · change x*scTau N*scRho N + likelihoodScale N*jStar N ≤ _
    rw [hJ,hj]
    linarith
  · rw [matchMeanLoss,hmean₁,hmean₂]
    have h : x^(-0.510656:ℝ) ≤ x^(-0.411919:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  · rw [hc,hρ,← Real.rpow_sub hx0]
    norm_num [x]
  · change (scRf N/scRho N)*((x*scTau N*scRho N)*(scTau N^2*ff N)+
      likelihoodScale N*jStar N) ≤ _
    rw [hprice₁,hprice₂,hj]
    have h : x^(-0.461598:ℝ) ≤ x^(0.029635:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc
      _ ≤ x^(0.063832:ℝ)*(2*x^(0.029635:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2*(x^(0.063832:ℝ)*x^(0.029635:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num [x]

theorem matching_concrete_scales (A B₀ B₁ D : ℝ) (hA : 0 ≤ A) (hB₀ : 0 ≤ B₀)
    (hB₁ : 0 ≤ B₁) (hD : 0 ≤ D) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, BetaRange β →
       A * (charge N / coreRadius β N) ≤ (N:ℝ)^(-0.26:ℝ) ∧
       B₀*logScale N^m*matchJ N*matchMeanLoss N ≤ (N:ℝ)^(-0.07:ℝ) ∧
       B₁*logScale N^(m+1)*(charge N/scRho N)*matchJ N ≤ (N:ℝ)^(-0.10018:ℝ) ∧
       D*logScale N^(m+1)*matchPriceScale N ≤ (N:ℝ)^(0.094:ℝ) := by
  obtain ⟨N₁,h₁⟩ := RepulsiveChaos.rpow_threshold_nat 0.001 A (by norm_num)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.polylog_le_rpow 0.007864 (4*B₀) (by norm_num) m (by positivity)
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.polylog_le_rpow 0.000014 (2*B₁) (by norm_num) (m+1) (by positivity)
  obtain ⟨N₄,h₄⟩ := RepulsiveChaos.polylog_le_rpow 0.000533 (2*D) (by norm_num) (m+1) (by positivity)
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)),?_⟩
  intro N hN β hβ
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0:ℝ) < N := by linarith
  have hL0 : 0 ≤ logScale N := by
    apply Real.log_nonneg
    linarith
  obtain ⟨hJ,hMl,hV,hW⟩ := match_geom_budget N hN1
  have hM0 : 0 ≤ matchJ N := by
    unfold matchJ jStar scTau scRho scRf likelihoodScale powScale charge
    positivity
  have hMl0 : 0 ≤ matchMeanLoss N := by
    unfold matchMeanLoss scRho scRf scBf powScale
    positivity
  have hβ' : β ≤ (0.739:ℝ) := by linarith [hβ.2]
  have hc : charge N = (N:ℝ)^(-1:ℝ) := by simp [charge,Real.rpow_neg_one]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hc, coreRadius, ← Real.rpow_sub hx0]
    calc
      _ ≤ (N:ℝ)^(0.001:ℝ)*(N:ℝ)^(-0.261:ℝ) := by
        apply mul_le_mul (h₁ N (by omega)) _ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  · calc
      _ ≤ B₀*logScale N^m*(2*(N:ℝ)^(0.334055:ℝ))*(2*(N:ℝ)^(-0.411919:ℝ)) := by gcongr
      _ = (4*B₀*logScale N^m)*((N:ℝ)^(0.334055:ℝ)*(N:ℝ)^(-0.411919:ℝ)) := by ring
      _ ≤ (N:ℝ)^(0.007864:ℝ)*((N:ℝ)^(0.334055:ℝ)*(N:ℝ)^(-0.411919:ℝ)) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0]; norm_num
  · rw [hV]
    calc
      _ ≤ B₁*logScale N^(m+1)*(N:ℝ)^(-0.434249:ℝ)*(2*(N:ℝ)^(0.334055:ℝ)) := by gcongr
      _ = (2*B₁*logScale N^(m+1))*((N:ℝ)^(-0.434249:ℝ)*(N:ℝ)^(0.334055:ℝ)) := by ring
      _ ≤ (N:ℝ)^(0.000014:ℝ)*((N:ℝ)^(-0.434249:ℝ)*(N:ℝ)^(0.334055:ℝ)) :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0,← Real.rpow_add hx0]; norm_num
  · calc
      _ ≤ D*logScale N^(m+1)*(2*(N:ℝ)^(0.093467:ℝ)) := by gcongr
      _ = (2*D*logScale N^(m+1))*(N:ℝ)^(0.093467:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.000533:ℝ)*(N:ℝ)^(0.093467:ℝ) :=
        mul_le_mul_of_nonneg_right (h₄ N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num

end ChaosF.S6
