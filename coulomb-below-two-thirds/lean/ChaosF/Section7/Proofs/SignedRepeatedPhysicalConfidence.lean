module
public import ChaosF.Section7.Proofs.SignedNearLogMargins
public import ChaosF.Section7.Proofs.SignedOuterLikelihoodScales

@[expose] public section
namespace ChaosF.S7
open Set Filter S6
open scoped ENNReal

/-- The first-row mass dominates the smallest signed-list budget. -/
theorem signed_first_mass_dominates {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ)*scTau N^5*ff N ≤ (N:ℝ)*scTau N^3 := by
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx₀ : 0 < x := by linarith
  have hτ : scTau N=x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hR : scRf N=x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have h : scTau N^2*ff N ≤ 1 := by
    unfold ff
    change scTau N^2*(x*scTau N*scRf N^2) ≤ 1
    rw [hτ,hR]
    calc
      _ = x^(-0.304420:ℝ) := by
        rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_mul_natCast hx₀.le]
        rw [show x*x^(-0.100194:ℝ)=x^(1-0.100194:ℝ) by
          rw [sub_eq_add_neg,Real.rpow_add hx₀,Real.rpow_one]]
        rw [←Real.rpow_add hx₀,←Real.rpow_add hx₀]
        norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  calc
    _ = ((N:ℝ)*scTau N^3)*(scTau N^2*ff N) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold scTau powScale; positivity) h

/-- Choose the repeated-source U-statistic confidence below the physical
tail budget. The lift from four tests to the target confidence is uniform. -/
theorem signed_repeated_confidence_at_smallest_mass (a A CΛ : ℝ)
    (ha : 0 < a) (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 1 ≤ N →
      ∀ L : Restart N, L.Outer → ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ CΛ*logScale N^mΛ →
      let n := ⌈(a+4)*likelihoodScale N⌉₊
      1 ≤ n ∧ A*scRf N ≤ scTau N ∧
      (n:ℝ)*Λ^2*scGam N^2*(charge N/scRf N^2) ≤ (N:ℝ)*scTau N^5*ff N ∧
      4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  let C := (a+5)*(CΛ^2+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N₁,hN₁⟩ := signed_near_log_margins C 1 hC (by norm_num) (2*mΛ)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small A (0.401725:ℝ) 1 0 (by norm_num) (by norm_num))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hNpos L hOuter Λ hΛ hΛU
  dsimp only
  let x : ℝ := N
  let p := likelihoodScale N
  let n := ⌈(a+4)*p⌉₊
  let ℓ := logScale N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hNpos
  have hx₀ : 0 < x := by linarith
  have hp : 1 ≤ p := Real.one_le_rpow hx (by norm_num [eta])
  have hℓ : 0 ≤ ℓ := by unfold ℓ logScale RepulsiveChaos.logScale; exact Real.log_nonneg (by linarith)
  have hnp : (a+4)*p ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 1 ≤ n := by
    have ht : (1:ℝ) ≤ n := by nlinarith
    exact_mod_cast ht
  have hnu : (n:ℝ) ≤ (a+5)*p := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ (a+4)*p by positivity)).le.trans (by linarith)
  have hpP := (signed_outer_likelihood_le_pPlus L hOuter hNpos).2
  have ht : (n:ℝ)*Λ^2 ≤ C*ℓ^(2*mΛ)*pPlus L.I.h N := by
    calc
      _ ≤ ((a+5)*p)*(CΛ*ℓ^mΛ)^2 := by
        exact mul_le_mul hnu (pow_le_pow_left₀ hΛ hΛU 2) (sq_nonneg _) (by positivity)
      _ = ((a+5)*CΛ^2)*ℓ^(2*mΛ)*p := by rw [mul_pow,←pow_mul,Nat.mul_comm mΛ 2]; ring
      _ ≤ _ := by unfold C; gcongr; nlinarith
  have hbudget := (hN₁ ((le_max_left _ _).trans hN) hNpos L hOuter _
    (show 0 ≤ (n:ℝ)*Λ^2 by positivity) ht).1
  refine ⟨hn,?_,hbudget.trans_eq (one_mul _),?_⟩
  · have hsmall := hN₂ N ((le_max_right _ _).trans hN)
    simp only [pow_zero,mul_one] at hsmall
    have hR : scRf N=x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
    have hτ : scTau N=x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
    rw [hR,hτ]
    calc
      _ = (A*x^(-0.401725:ℝ))*x^(-0.100194:ℝ) := by rw [mul_assoc,←Real.rpow_add hx₀]; norm_num
      _ ≤ 1*x^(-0.100194:ℝ) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  · rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,←ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    have he : (4:ℝ) ≤ Real.exp (4*p) := by linarith [Real.add_one_le_exp (4*p)]
    calc
      _ ≤ Real.exp (4*p)*Real.exp (-(n:ℝ)) := by gcongr
      _ = Real.exp (4*p-(n:ℝ)) := by rw [←Real.exp_add]; congr 1
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)


/-- Choose the repeated-source U-statistic confidence below the physical
tail budget. The lift from four tests to the target confidence is uniform. -/
theorem signed_repeated_physical_confidence (a A CΛ : ℝ)
    (ha : 0 < a) (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → 1 ≤ N →
      ∀ L : Restart N, L.Outer → ∀ Λ : ℝ, 0 ≤ Λ → Λ ≤ CΛ*logScale N^mΛ →
      let n := ⌈(a+4)*likelihoodScale N⌉₊
      1 ≤ n ∧ A*scRf N ≤ scTau N ∧
      (n:ℝ)*Λ^2*scGam N^2*(charge N/scRf N^2) ≤ (N:ℝ)*scTau N^3 ∧
      4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  obtain ⟨N₀,hN₀⟩ := signed_repeated_confidence_at_smallest_mass a A CΛ ha hCΛ mΛ
  refine ⟨N₀,?_⟩
  intro N hN hNpos L hOuter Λ hΛ hΛU
  obtain ⟨hn,hAr,hB,hConf⟩ := hN₀ hN hNpos L hOuter Λ hΛ hΛU
  exact ⟨hn,hAr,hB.trans (signed_first_mass_dominates hNpos),hConf⟩

end ChaosF.S7
