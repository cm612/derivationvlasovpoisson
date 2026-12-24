module
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Classical

theorem tiny_mean_core (δ : ℝ) (N : ℕ) (hN : 1≤N) (hδ : 0<δ) :
    (N:ℝ)*(charge N*(coreRadius δ N)^(-2:ℝ)*(N:ℝ)^(-5:ℝ))≤charge N/coreRadius δ N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have e : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge;rw [Real.rpow_neg_one]
  have hL : (N:ℝ)*(charge N*(coreRadius δ N)^(-2:ℝ)*(N:ℝ)^(-5:ℝ)) =
      (N:ℝ)^(1 + (-1) + (-2/3+δ)*(-2) + (-5):ℝ) := by
    rw [e,show (coreRadius δ N)^(-2:ℝ) = (N:ℝ)^((-2/3+δ)*(-2):ℝ) by
      unfold coreRadius;rw [← Real.rpow_mul hn.le]]
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    rw [show (N:ℝ)*(N:ℝ)^((-1:ℝ)+(-2/3+δ)*(-2)+(-5)) =
      (N:ℝ)^(1:ℝ)*(N:ℝ)^((-1:ℝ)+(-2/3+δ)*(-2)+(-5)) by rw [Real.rpow_one],
      ← Real.rpow_add hn]
    congr 1
    ring
  have hR : charge N/coreRadius δ N = (N:ℝ)^(-1-(-2/3+δ):ℝ) := by
    rw [e];unfold coreRadius;rw [Real.rpow_sub hn]
  rw [hL,hR]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

theorem canonical_scale (δ : ℝ) (N : ℕ) (hN : 1≤N) (hδ : 0<δ) :
    charge N/coreRadius δ N≤spacingD N*(N:ℝ)^(-δ/12) ∧
    avgTau δ N*radiusR δ N=spacingD N*(N:ℝ)^(-δ/12) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have e : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge;rw [Real.rpow_neg_one]
  constructor
  · unfold coreRadius spacingD
    rw [e,← Real.rpow_sub hn,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · unfold avgTau radiusR spacingD
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    congr 1
    ring

/-- CP7 variant for a row estimate without a gain, with the factor 2
for comparison of two lists. The strict gain comes from the physical scales. -/
theorem canonical_removal_arith (δ C : ℝ) (K : ℕ) (hδ : 0<δ) (hδ' : δ≤1/100) (hC : 0<C) :
    ∃ N₀ : ℕ,∀ N≥N₀,
      2*(C*logScale N^K*likelihoodScale δ N*spacingD N+
        (C*logScale N^K*likelihoodScale δ N)^2*(C*logScale N*charge N/coreRadius δ N))/avgTau δ N ≤
          likelihoodScale δ N*(N:ℝ)^(-δ/20)/2 := by
  obtain ⟨N₁,h1⟩ := polylog_le_rpow (1/6+δ/6-δ/20) (8*C) (by linarith) K (by positivity)
  obtain ⟨N₂,h2⟩ := polylog_le_rpow (31*δ/24-δ/20) (8*C^3) (by linarith) (2*K+1) (by positivity)
  refine ⟨max (max N₁ N₂) 1,?_⟩
  intro N hN
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let L := logScale N
  have hq : charge N=(N:ℝ)^(-1:ℝ) := by unfold charge;rw [Real.rpow_neg_one]
  have hA : C*L^K*likelihoodScale δ N*spacingD N/avgTau δ N =
      C*L^K*(N:ℝ)^(-7*δ/24:ℝ) := by
    unfold likelihoodScale spacingD avgTau
    rw [show C*L^K*(N:ℝ)^(1/6-δ/8)*(N:ℝ)^(-1/3:ℝ)/(N:ℝ)^(-1/6+δ/6) =
      C*L^K*((N:ℝ)^(1/6-δ/8)*(N:ℝ)^(-1/3:ℝ)/(N:ℝ)^(-1/6+δ/6)) by ring,
      ← Real.rpow_add hn,← Real.rpow_sub hn]
    congr 1;ring
  have hB : (C*L^K*likelihoodScale δ N)^2*(C*L*charge N/coreRadius δ N)/avgTau δ N =
      C^3*L^(2*K+1)*(N:ℝ)^(1/6-17*δ/12:ℝ) := by
    unfold likelihoodScale coreRadius avgTau
    rw [hq,show (C*L^K*(N:ℝ)^(1/6-δ/8))^2*(C*L*(N:ℝ)^(-1:ℝ)/(N:ℝ)^(-2/3+δ))/(N:ℝ)^(-1/6+δ/6)=
      C^3*L^(2*K+1)*((N:ℝ)^(1/6-δ/8)*(N:ℝ)^(1/6-δ/8)*(N:ℝ)^(-1:ℝ)/(N:ℝ)^(-2/3+δ)/(N:ℝ)^(-1/6+δ/6)) by
      rw [show 2*K+1=K*2+1 by omega, pow_succ L (K*2), pow_mul L K 2];ring,← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_sub hn,← Real.rpow_sub hn]
    congr 1;ring
  have h₁ := mul_le_mul_of_nonneg_right (h1 N (by omega)) (Real.rpow_nonneg hn.le (-7*δ/24:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (h2 N (by omega)) (Real.rpow_nonneg hn.le (1/6-17*δ/12:ℝ))
  rw [← Real.rpow_add hn] at h₁ h₂
  have e₁ : (N:ℝ)^(1/6+δ/6-δ/20+(-7*δ/24):ℝ)=likelihoodScale δ N*(N:ℝ)^(-δ/20) := by
    unfold likelihoodScale;rw [← Real.rpow_add hn];congr 1;ring
  have e₂ : (N:ℝ)^(31*δ/24-δ/20+(1/6-17*δ/12):ℝ)=likelihoodScale δ N*(N:ℝ)^(-δ/20) := by
    unfold likelihoodScale;rw [← Real.rpow_add hn];congr 1;ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  change 2*(C*L^K*likelihoodScale δ N*spacingD N+
    (C*L^K*likelihoodScale δ N)^2*(C*L*charge N/coreRadius δ N))/avgTau δ N≤_
  rw [mul_div_assoc,add_div,hA,hB]
  change 8*C*L^K*(N:ℝ)^(-7*δ/24:ℝ)≤_ at h₁
  change 8*C^3*L^(2*K+1)*(N:ℝ)^(1/6-17*δ/12:ℝ)≤_ at h₂
  linarith only [h₁,h₂]

end RepulsiveChaos.RestartRest
