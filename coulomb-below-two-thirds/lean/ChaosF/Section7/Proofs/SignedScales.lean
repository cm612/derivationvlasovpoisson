module

public import ChaosF.Section7.SignedDefs
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section

namespace ChaosF.S7

open S6

noncomputable def signedFirst {N : ℕ} (L : Restart N) : ℝ :=
  N * scTau N ^ 4 * L.sq

noncomputable def signedSecond {N : ℕ} (L : Restart N) : ℝ :=
  scTau N ^ 2 * (N * scTau N ^ 3 * gg N) * L.sq ^ 2

noncomputable def signedMeanSize {N : ℕ} (L : Restart N) : ℝ :=
  gz 4 N*(scRho N/scRf N)^2*signedFirst L + signedSecond L/scRf N

noncomputable def signedVarianceSize {N : ℕ} (L : Restart N) (β : ℝ) : ℝ :=
  (charge N/coreRadius β N^2)*signedSecond L

noncomputable def signedPriceSize {N : ℕ} (L : Restart N) (β : ℝ) : ℝ :=
  gz 2 N*(signedFirst L*ff N) + (scRf N/coreRadius β N)*(scTau N^2*signedFirst L*ff N)

/-- The signed mean uses the aggregate quadratic price, rather than its
pointwise maximum. The narrow budgets are the variance and restoration cost. -/
theorem signed_raw_rates {N : ℕ} {L : Restart N} {β : ℝ}
    (hN : 1 ≤ N) (hL : L.Outer) (hβ : BetaRange β) :
    let B := likelihoodScale N*L.I.h
    signedMeanSize L/B ≤ 2*(N:ℝ)^(-0.01896342:ℝ) ∧
    signedVarianceSize L β/B^2 ≤ (N:ℝ)^(-0.100373:ℝ) ∧
    (charge N/coreRadius β N)/B ≤ (N:ℝ)^(-0.141732:ℝ) ∧
    signedPriceSize L β/B ≤ 2*(N:ℝ)^(0.0413615:ℝ) := by
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hmono (a b : ℝ) (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have hc : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hp : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hgz₁ : gz 4 N = x^(0.00000008:ℝ) := by norm_num [gz,eta,x]
  have hgz₂ : gz 2 N = x^(0.00000004:ℝ) := by norm_num [gz,eta,x]
  have hsq : L.sq = x^(-0.6097915:ℝ) := by
    rw [Restart.sq,hc,hh,← Real.rpow_add hx0,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le]
    norm_num
  have hff : ff N = x^(-0.104032:ℝ) := by
    change x*scTau N*scRf N^2 = _
    rw [hτ,hR,← Real.rpow_mul_natCast hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0,←Real.rpow_add hx0]
    norm_num
  have hgg : gg N = x^(-0.096356:ℝ) := by
    rw [gg,hc,hτ,hR,← Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,←Real.rpow_sub hx0]
    norm_num
  have hfirst : signedFirst L = x^(-0.0105675:ℝ) := by
    change x * scTau N^4 * L.sq = _
    rw [hτ,hsq,← Real.rpow_mul_natCast hx0.le]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_add hx0]
    norm_num
  have hNτ : (N:ℝ)*scTau N^3 = x^(0.699418:ℝ) := by
    rw [hτ,←Real.rpow_mul_natCast hx0.le]
    change x * x^_ = _
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0]
    norm_num
  have hsecond : signedSecond L = x^(-0.816909:ℝ) := by
    change scTau N^2 * ((N:ℝ)*scTau N^3*gg N) * L.sq^2 = _
    rw [hNτ,hτ,hgg,hsq]
    simp only [← Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0]
    norm_num
  dsimp only
  have hB : likelihoodScale N * L.I.h = x^(-0.119268:ℝ) := by rw [hp,hh,← Real.rpow_add hx0]; norm_num
  rw [hB]
  have hcore : coreRadius β N = x^(-β) := rfl
  refine ⟨?_,?_,?_,?_⟩
  · unfold signedMeanSize
    rw [hgz₁,hρ,hR,hfirst,hsecond]
    simp only [add_div,←Real.rpow_sub hx0,←Real.rpow_add hx0,← Real.rpow_mul_natCast hx0.le]
    norm_num
    linarith [hmono (-0.195722) (-0.01896342) (by norm_num)]
  · unfold signedVarianceSize
    rw [hc,hsecond,hcore]
    simp only [←Real.rpow_mul_natCast hx0.le,←Real.rpow_sub hx0,←Real.rpow_add hx0]
    apply hmono
    norm_num
    linarith [hβ.2]
  · rw [hc,hcore,←Real.rpow_sub hx0,←Real.rpow_sub hx0]
    apply hmono
    linarith [hβ.2]
  · unfold signedPriceSize
    rw [hgz₂,hfirst,hff,hR,hτ,hcore]
    simp only [add_div,←Real.rpow_mul_natCast hx0.le,←Real.rpow_sub hx0,←Real.rpow_add hx0]
    norm_num
    have h₁ := hmono 0.00466854 0.0413615 (by norm_num)
    have h₂ := hmono ((-0.501919 - -β) + -0.3149875 - -0.119268) 0.0413615 (by linarith [hβ.2])
    norm_num at h₁ h₂
    linarith

theorem signed_concrete_rates (K₁ K₂ K₃ K₄ : ℝ) (m₁ m₂ m₃ m₄ : ℕ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (L : Restart N) (β : ℝ), L.Outer → BetaRange β →
    let B := likelihoodScale N*L.I.h
    (K₁*logScale N^m₁)*signedMeanSize L/B ≤ (N:ℝ)^(-0.01895:ℝ) ∧
    (K₂*logScale N^m₂)*signedVarianceSize L β/B^2 ≤ (N:ℝ)^(-0.100372:ℝ) ∧
    (K₃*logScale N^m₃)*(charge N/coreRadius β N)/B ≤ (N:ℝ)^(-0.141731:ℝ) ∧
    (K₄*logScale N^m₄)*signedPriceSize L β/B ≤ (N:ℝ)^(0.041363:ℝ) := by
  obtain ⟨N₁,h₁⟩ := RepulsiveChaos.polylog_le_rpow 0.00001342 (2*K₁) (by norm_num) m₁ (by positivity)
  obtain ⟨N₂,h₂⟩ := RepulsiveChaos.polylog_le_rpow 0.000001 K₂ (by norm_num) m₂ hK₂
  obtain ⟨N₃,h₃⟩ := RepulsiveChaos.polylog_le_rpow 0.000001 K₃ (by norm_num) m₃ hK₃
  obtain ⟨N₄,h₄⟩ := RepulsiveChaos.polylog_le_rpow 0.0000015 (2*K₄) (by norm_num) m₄ (by positivity)
  refine ⟨max 2 (max (max N₁ N₂) (max N₃ N₄)),?_⟩
  intro N hN L β hL hβ
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ logScale N := by
    have hx₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact Real.log_nonneg (by linarith)
  obtain ⟨hm,hv,hc,hw⟩ := signed_raw_rates (show 1 ≤ N by omega) hL hβ
  dsimp only
  have hLog (K : ℝ) (j : ℕ) (h : 0 ≤ K) : 0 ≤ K*logScale N^j := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hm (hLog _ _ hK₁)).trans ?_
    calc
      _ = (2*K₁*logScale N^m₁)*(N:ℝ)^(-0.01896342:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.00001342:ℝ)*(N:ℝ)^(-0.01896342:ℝ) :=
        mul_le_mul_of_nonneg_right (h₁ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hv (hLog _ _ hK₂)).trans ?_
    calc
      _ ≤ (N:ℝ)^(0.000001:ℝ)*(N:ℝ)^(-0.100373:ℝ) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hc (hLog _ _ hK₃)).trans ?_
    calc
      _ ≤ (N:ℝ)^(0.000001:ℝ)*(N:ℝ)^(-0.141732:ℝ) :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num
  · rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hw (hLog _ _ hK₄)).trans ?_
    calc
      _ = (2*K₄*logScale N^m₄)*(N:ℝ)^(0.0413615:ℝ) := by ring
      _ ≤ (N:ℝ)^(0.0000015:ℝ)*(N:ℝ)^(0.0413615:ℝ) :=
        mul_le_mul_of_nonneg_right (h₄ N (by omega)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx]; norm_num

end ChaosF.S7
