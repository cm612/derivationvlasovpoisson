module

public import RieszChaos.ProofsB.VariantSub.CommonFrame
public import RieszChaos.ProofsB.VariantSub.ChartStability

/-! # Kernel convergence of the canonical profiles in uniform log distance -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff
open scoped Topology ContDiff

set_option maxHeartbeats 900000 in
theorem variant_frame_kernel_convergence {A K : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (F : VariantCommonFrame A K χ)
    (hStab : VariantChartStabilityBudget K)
    (α ρ : ℕ→ℝ) (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (ha : Tendsto α atTop (𝓝 2)) (hr : Tendsto ρ atTop (𝓝 0)) :
    ∃ e : ℕ→ℝ,(∀ n,0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ hn : 2≤n, ∀ u : profileOA (A+1),∀ t z,
        |Real.log ((F.chart (hα n hn).1 (hα n hn).2 (hρ n hn) u).density t z)-
          Real.log ((F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl u).density t z)| ≤ e n := by
  obtain ⟨ε,hε,Hε⟩ := variant_fixed_profile_kernel_stability α ρ hχ ha hr
    ((eventually_ge_atTop 2).mono hα) ((eventually_ge_atTop 2).mono hρ)
  let B := F.B
  let M := Real.exp (max 1 F.R*F.T)*F.T
  let W := (21:ℝ)^10
  have hB := F.B_nonneg
  have hM : 0≤M := by dsimp [M]; positivity [F.T_pos.le]
  let e (n : ℕ) := (B*(2*M*(B*W)))*|ε n|
  refine ⟨e,fun n=>by dsimp [e,W]; positivity,?_,?_⟩
  · simpa only [e,abs_zero,mul_zero] using hε.abs.const_mul (B*(2*M*(B*W)))
  filter_upwards [eventually_ge_atTop 2,Hε] with n hn Hn
  refine ⟨hn,?_⟩
  intro u t z
  let g := normalizedExpDensity u
  let P := F.chart (hα n hn).1 (hα n hn).2 (hρ n hn) u
  let Q := F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl u
  obtain ⟨hg,hPos,hBd⟩ := F.initial u
  have hLipG : ∀ x y : Phase,|Real.log (g x)-Real.log (g y)| ≤ B*‖x-y‖ := by
    intro x y
    have H := lipschitzWith_of_nnNorm_fderiv_le
      (f:=fun z=>Real.log (g z)) (C:=⟨B,hB⟩)
      ((hg.differentiable (by simp)).log (fun z=>(hPos z).ne'))
      (by intro z; change ((‖fderiv ℝ (fun z=>Real.log (g z)) z‖₊ : NNReal):ℝ) ≤ B
          rw [coe_nnNorm]; exact (hBd z).2.2)
    have hdist := H.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs] at hdist
    exact hdist
  have hQc (s : ℝ) : Continuous (Q.density s) := by
    have hR' := lipschitzWith_vlasovField Q.force_lip
    rw [show Q.density s=(fun z=>g (Q.characteristic 0 (clampLE F.T s) z)) by
      funext z; exact congrArg g (Q.inverse_eq s z)]
    exact hg.continuous.comp ((Q.flow.continuous_joint hR').comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hErr s x : ‖variantRieszField (α n) (ρ n) χ (fun t z=>g (Q.picard.inverse 0 t z)) s x-
      variantRieszField 2 0 χ Q.density s x‖ ≤ (B*W)*|ε n| := by
    simp only [variantRieszField_zero_cutoff]
    have h := Hn (Q.density s) (hQc s) (B*W) (by dsimp [W]; positivity) (fun z=>
      ((hBd _).1.trans (mul_le_mul_of_nonneg_left (Q.weight_bound s z) hB)).trans_eq (by unfold w1PhaseWeight; ring)) x
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by dsimp [W]; positivity))
  have hD := hStab F.T_pos.le F.R_nonneg hB (show 0≤(B*W)*|ε n| by dsimp [W]; positivity)
    hχ (hα n hn).1 (hα n hn).2 (hρ n hn) (hg.differentiable (by simp)) (fun z=>(hBd z).1)
    (fun z=>(hBd z).2.1) P Q F.stability_budget hErr t z
  exact (hLipG _ _).trans ((mul_le_mul_of_nonneg_left hD hB).trans_eq (by dsimp [e,M,W]; ring))

end RieszChaos.ProofsB
