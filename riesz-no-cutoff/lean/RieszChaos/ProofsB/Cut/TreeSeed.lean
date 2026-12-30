module

public import RieszChaos.ProofsB.Cut.TreeJoint
public import RieszChaos.ProofsB.Cut.CutRepeatShell

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function Filter
open scoped ENNReal BigOperators

/-- The seed can retain a triangle and all its velocity restrictions, or
any other joint set of variables. The attached edges may depend on these
variables. Each pays its conditional one-coordinate mass. -/
theorem cut_joint_tree_moment_conditional {Ω S ι X : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [Nonempty X]
    (ν : Measure S) (ρ : ι → Measure X) [∀ i, SigmaFinite (ρ i)]
    {μ : Measure Ω} {Y : Ω → S × (ι → X)} (hY : Measurable Y)
    {C : ℝ≥0∞} (hchart : μ.map Y ≤ C • ν.prod (Measure.pi ρ))
    {F : Ω → ℝ≥0∞} {seed : S → ℝ≥0∞} (hseed : Measurable seed)
    (w : ι → S → X → ℝ≥0∞) (hw : ∀ i, Measurable (uncurry (w i)))
    (hdom : ∀ᵐ x ∂μ, F x ≤ seed (Y x).1 * ∏ i, w i (Y x).1 ((Y x).2 i))
    {B : ℝ≥0∞} (hB : ∫⁻ a, seed a ∂ν ≤ B)
    {M : ι → ℝ≥0∞} (hM : ∀ᵐ s ∂ν, ∀ i, ∫⁻ x, w i s x ∂ρ i ≤ M i) :
    ∫⁻ x, F x ∂μ ≤ C * (B * ∏ i, M i) := by
  classical
  let g := fun q : S × (ι → X) => seed q.1 * ∏ i, w i q.1 (q.2 i)
  have hg : Measurable g := by
    refine (hseed.comp measurable_fst).mul (Finset.measurable_fun_prod _ (fun i _ => ?_))
    have hi : Measurable (fun q : S × (ι → X) => (q.1, q.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (hw i).comp hi
  calc
    _ ≤ ∫⁻ x, g (Y x) ∂μ := lintegral_mono_ae hdom
    _ = ∫⁻ q, g q ∂μ.map Y := (lintegral_map hg hY).symm
    _ ≤ ∫⁻ q, g q ∂(C • ν.prod (Measure.pi ρ)) := lintegral_mono' hchart le_rfl
    _ = C * ∫⁻ s, (∫⁻ z, g (s,z) ∂Measure.pi ρ) ∂ν := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hg.aemeasurable]
    _ ≤ C * ∫⁻ s, seed s * (∏ i, M i) ∂ν := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) C
      filter_upwards [hM] with s hs
      have hws (i : ι) : Measurable (w i s) := (hw i).comp (measurable_const.prodMk measurable_id)
      have hprod : Measurable (fun z : ι → X => ∏ i, w i s (z i)) :=
        Finset.measurable_fun_prod _ fun i _ => (hws i).comp (measurable_pi_apply i)
      change (∫⁻ z : ι → X, seed s * (∏ i, w i s (z i)) ∂Measure.pi ρ) ≤ seed s * ∏ i, M i
      rw [lintegral_const_mul _ hprod, cut_lintegral_pi_prod ρ (fun i => w i s) hws]
      gcongr
      exact hs _
    _ ≤ _ := by
      rw [lintegral_mul_const _ hseed]
      gcongr

/-- Keep a repeated prediction as the seed for any number of attached
leaves. Squaring on each shell pays its duration bound once and its
shell mass once, with only the square of the shell count as prefactor. -/
theorem cut_joint_tree_repeated_seed {Ω S ι X σ : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [Nonempty X]
    (ν : Measure S) (ρ : ι → Measure X) [∀ i, SigmaFinite (ρ i)]
    {μ : Measure Ω} {Y : Ω → S × (ι → X)} (hY : Measurable Y)
    {C : ℝ≥0∞} (hchart : μ.map Y ≤ C • ν.prod (Measure.pi ρ))
    {F : Ω → ℝ≥0∞} {P : S → ℝ} (hP : Measurable P) (hPint : Integrable (fun s => P s ^ 2) ν)
    (w : ι → S → X → ℝ≥0∞) (hw : ∀ i, Measurable (uncurry (w i)))
    (hdom : ∀ᵐ x ∂μ, F x ≤ ENNReal.ofReal (P (Y x).1 ^ 2) * ∏ i, w i (Y x).1 ((Y x).2 i))
    {M : ι → ℝ≥0∞} (hM : ∀ᵐ s ∂ν, ∀ i, ∫⁻ x, w i s x ∂ρ i ≤ M i)
    (I : Finset σ) {K : σ → S → ℝ} {r : σ → ℝ} {d h R A B : ℝ}
    (hd : 0 ≤ d) (hh : 0 ≤ h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hr : ∀ q ∈ I, 0 < r q ∧ r q ≤ R)
    (hi : ∀ q ∈ I, Integrable (K q) ν)
    (hpt : ∀ᵐ s ∂ν, 0 ≤ P s ∧ P s ≤ ∑ q ∈ I, K q s)
    (hcap : ∀ q ∈ I, ∀ᵐ s ∂ν, 0 ≤ K q s ∧ K q s ≤ A * r q ^ (-1 + d))
    (hmean : ∀ q ∈ I, ∫ s, K q s ∂ν ≤ B * h * r q ^ (1 + d)) :
    ∫⁻ x, F x ∂μ ≤ C * (ENNReal.ofReal ((I.card : ℝ)^2 * (A * B * h * R ^ (2*d))) * ∏ i, M i) := by
  refine cut_joint_tree_moment_conditional ν ρ hY hchart (hP.pow_const _).ennreal_ofReal
    w hw hdom ?_ hM
  rw [← ofReal_integral_eq_lintegral_ofReal hPint (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (cut_repeat_shell_conditional I hd hh hA hB hr hi hpt hcap hmean)

end RieszChaos.ProofsB
