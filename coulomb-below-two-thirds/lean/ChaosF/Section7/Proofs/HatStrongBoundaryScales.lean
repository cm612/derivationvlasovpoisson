module
public import ChaosF.Section7.Proofs.SignedIncrSuffixScales
public import ChaosF.Section7.Proofs.StgBdyA

@[expose] public section
namespace ChaosF.Proofs
open Set Filter S6 S7
set_option backward.isDefEq.respectTransparency false

/-- For small past partners, the correction is globally smaller than
Rdir; over the much shorter boundary clock its Lipschitz variation is
smaller than the minimum core radius (uniformly in beta). -/
theorem w2_hat_strong_boundary_scales (C κ : ℝ) (hC : 0≤C) (hκ : 0≤κ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ β,BetaRange β→∀ L : Restart N,L.Outer→
      C*(scTau N*T0 L)≤scRdir N ∧
      C*T0 L*((11+3*(κ+1))*scRf N/(scBf N/4))≤coreRadius β N := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.0208545 1 0 (by norm_num) (by norm_num))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small (4*C*(11+3*(κ+1))) 0.1738915 1 0 (by norm_num) (by norm_num))
  refine ⟨N₁+N₂,?_⟩
  intro N hN hN₂ β hβ L hL
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hτ : scTau N=(N:ℝ)^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta]
  have hR : scRdir N=(N:ℝ)^(-0.580312:ℝ) := by unfold scRdir scRf powScale; rw [←Real.rpow_add hn]; congr 1; norm_num [eta]
  have hRf : scRf N=(N:ℝ)^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta]
  have hb : scBf N=(N:ℝ)^(-0.09:ℝ) := by norm_num [scBf,powScale,eta]
  have hT : T0 L=(N:ℝ)^(-0.5009725:ℝ) := by
    have hq : charge N=(N:ℝ)^(-1:ℝ) := by simp [charge,Real.rpow_neg_one]
    have hh : L.I.h=(N:ℝ)^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta]
    have hG : scGam N=(N:ℝ)^(0.108819:ℝ) := by norm_num [scGam,powScale,eta]
    rw [T0,hG,Restart.sq,hq,hh,←Real.rpow_add hn,Real.sqrt_eq_rpow,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    norm_num
  have H₁ : C*(N:ℝ)^(-0.0208545:ℝ)≤1 := by simpa using h₁ N (by omega)
  have H₂ : 4*C*(11+3*(κ+1))*(N:ℝ)^(-0.1738915:ℝ)≤1 := by simpa using h₂ N (by omega)
  refine ⟨?_,?_⟩
  · rw [hτ,hT,hR,←Real.rpow_add hn]
    rw [show (-0.100194:ℝ)+ -0.5009725 = -0.0208545 + -0.580312 by norm_num,Real.rpow_add hn,←mul_assoc]
    simpa using mul_le_mul_of_nonneg_right H₁ (by positivity : 0≤(N:ℝ)^(-0.580312:ℝ))
  · have he : C*T0 L*((11+3*(κ+1))*scRf N/(scBf N/4))=
        (4*C*(11+3*(κ+1)))*(N:ℝ)^(-0.9128915:ℝ) := by
      rw [hT,hRf,hb]
      rw [show (-0.9128915:ℝ)=(-0.5009725)+(-0.501919)-(-0.09) by norm_num,Real.rpow_sub hn,Real.rpow_add hn]
      ring
    rw [he,show (-0.9128915:ℝ)=(-0.1738915)+(-0.739) by norm_num,Real.rpow_add hn,←mul_assoc]
    have H : (4*C*(11+3*(κ+1))*(N:ℝ)^(-0.1738915:ℝ))*(N:ℝ)^(-0.739:ℝ)≤(N:ℝ)^(-0.739:ℝ) := by simpa using mul_le_mul_of_nonneg_right H₂ (by positivity : 0≤(N:ℝ)^(-0.739:ℝ))
    refine H.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.2])

end ChaosF.Proofs
