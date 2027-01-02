module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Item (3): differentiation under a probability integral, all orders

Let `(Ω, μ)` be a probability space and `f : Ω → V → G` with `V` finite-dimensional.  If each
`f ω` is `Cᵏ` with all derivatives of orders `0..k` bounded by one constant `M`, and each
`ω ↦ f ω z` is a.e. strongly measurable, then `z ↦ ∫ f ω z dμ` is `Cᵏ` with the same bound on its
derivatives.  The induction passes to the derivative `fderiv (f ω)`, with values in `V →L G`.

Main declarations: `trkCR_dir_aesm`, `trkCR_fderiv_aesm`, `trkCR_integral_contDiff`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open MeasureTheory Filter Topology Set

/-- Directional derivatives of a family of functions, as a.e. limits of difference quotients. -/
lemma trkCR_slope_tendsto {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) (g' : G) (hg : HasDerivAt g g' 0) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) • (g (((m : ℝ) + 1)⁻¹) - g 0)) atTop (𝓝 g') := by
  have hτ : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
    · have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp h1
    · exact (inv_pos.mpr (by positivity)).ne'
  have := (hasDerivAt_iff_tendsto_slope_zero.mp hg).comp hτ
  refine this.congr (fun m => ?_)
  simp [inv_inv]

/-- The directional derivative `h ↦ fderiv (f ω) z h` is a.e. strongly measurable in `ω`. -/
lemma trkCR_dir_aesm {Ω V G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Ω → V → G) (hdiff : ∀ ω, Differentiable ℝ (f ω))
    (hmeas : ∀ z, AEStronglyMeasurable (fun ω => f ω z) μ) (z h : V) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) z h) μ := by
  have hm : ∀ m : ℕ, AEStronglyMeasurable
      (fun ω => ((m : ℝ) + 1) • (f ω (z + ((m : ℝ) + 1)⁻¹ • h) - f ω z)) μ :=
    fun m => ((hmeas _).sub (hmeas z)).const_smul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hm (Eventually.of_forall fun ω => ?_)
  have h1 : HasFDerivAt (f ω) (fderiv ℝ (f ω) z) ((fun τ : ℝ => z + τ • h) 0) := by
    simpa using (hdiff ω z).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => z + τ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have h3 : HasDerivAt (fun τ : ℝ => f ω (z + τ • h)) (fderiv ℝ (f ω) z h) 0 := by
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  have := trkCR_slope_tendsto (fun τ : ℝ => f ω (z + τ • h)) _ h3
  simpa using this

/-- The derivative `ω ↦ fderiv (f ω) z` is a.e. strongly measurable, in finite dimension. -/
lemma trkCR_fderiv_aesm {Ω V G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Ω → V → G) (hdiff : ∀ ω, Differentiable ℝ (f ω))
    (hmeas : ∀ z, AEStronglyMeasurable (fun ω => f ω z) μ) (z : V) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) z) μ := by
  let b := Module.finBasis ℝ V
  let c : Fin (Module.finrank ℝ V) → (V →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hdec : ∀ L : V →L[ℝ] G, L = ∑ i, ContinuousLinearMap.smulRight (c i) (L (b i)) := by
    intro L
    ext v
    have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    calc L v = L (∑ i, b.repr v i • b i) := by rw [← hv]
      _ = ∑ i, b.repr v i • L (b i) := by rw [map_sum]; simp [map_smul]
      _ = ∑ i, ContinuousLinearMap.smulRight (c i) (L (b i)) v := by simp [c]
      _ = (∑ i, ContinuousLinearMap.smulRight (c i) (L (b i))) v :=
        (map_sum (ContinuousLinearMap.apply ℝ G v)
          (fun i => ContinuousLinearMap.smulRight (c i) (L (b i))) Finset.univ).symm
  have hfun : (fun ω => fderiv ℝ (f ω) z) =
      fun ω => ∑ i, ContinuousLinearMap.smulRight (c i) (fderiv ℝ (f ω) z (b i)) :=
    funext fun ω => hdec _
  rw [hfun]
  refine Finset.aestronglyMeasurable_fun_sum _ (fun i _ => ?_)
  have hc : Continuous (fun g : G => ContinuousLinearMap.smulRight (c i) g : G → V →L[ℝ] G) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V G (c i)).continuous
  exact hc.comp_aestronglyMeasurable (trkCR_dir_aesm f hdiff hmeas z (b i))

/-- A probability average of a family bounded by `M` is bounded by `M`. -/
lemma trkCR_norm_integral_le {Ω G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Ω → G) (M : ℝ)
    (hg : ∀ ω, ‖g ω‖ ≤ M) : ‖∫ ω, g ω ∂μ‖ ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := M)
    (Eventually.of_forall hg)
  simpa using h

/-- **Item (3).**  Differentiation under a probability integral, to all orders `≤ k`: if each
`f ω` is `Cᵏ` with derivatives of orders `0..k` bounded by `M`, and each `ω ↦ f ω z` is a.e.
strongly measurable, then `z ↦ ∫ f ω z dμ` is `Cᵏ` with the same bound. -/
theorem trkCR_integral_contDiff {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∀ (k : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (f : Ω → V → G) (M : ℝ),
      (∀ ω, ContDiff ℝ k (f ω)) →
      (∀ j, j ≤ k → ∀ ω z, ‖iteratedFDeriv ℝ j (f ω) z‖ ≤ M) →
      (∀ z, AEStronglyMeasurable (fun ω => f ω z) μ) →
      ContDiff ℝ k (fun z => ∫ ω, f ω z ∂μ) ∧
        ∀ j, j ≤ k → ∀ z, ‖iteratedFDeriv ℝ j (fun z => ∫ ω, f ω z ∂μ) z‖ ≤ M := by
  intro k
  induction k with
  | zero =>
    intro G _ _ _ f M hf hb hmeas
    have hbd : ∀ ω z, ‖f ω z‖ ≤ M := by
      intro ω z
      have := hb 0 (Nat.zero_le _) ω z
      rwa [norm_iteratedFDeriv_zero] at this
    have hcont : Continuous (fun z => ∫ ω, f ω z ∂μ) :=
      continuous_of_dominated (F := fun z ω => f ω z) (bound := fun _ => M)
        (fun z => hmeas z) (fun z => Eventually.of_forall fun ω => hbd ω z)
        (integrable_const M) (Eventually.of_forall fun ω => (hf ω).continuous)
    refine ⟨contDiff_zero.mpr hcont, fun j hj z => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [norm_iteratedFDeriv_zero]
    exact trkCR_norm_integral_le (fun ω => f ω z) M (fun ω => hbd ω z)
  | succ k ih =>
    intro G _ _ _ f M hf hb hmeas
    have hdiff : ∀ ω, Differentiable ℝ (f ω) := fun ω => (hf ω).differentiable (by simp)
    have hbd1 : ∀ ω z, ‖fderiv ℝ (f ω) z‖ ≤ M := by
      intro ω z
      have := hb 1 (by omega) ω z
      rwa [norm_iteratedFDeriv_one] at this
    have hbd : ∀ ω z, ‖f ω z‖ ≤ M := by
      intro ω z
      have := hb 0 (Nat.zero_le _) ω z
      rwa [norm_iteratedFDeriv_zero] at this
    have hmeas' := trkCR_fderiv_aesm (μ := μ) f hdiff hmeas
    have hFd : ∀ z, HasFDerivAt (fun z => ∫ ω, f ω z ∂μ) (∫ ω, fderiv ℝ (f ω) z ∂μ) z := by
      intro z
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z ω => f ω z)
        (F' := fun z ω => fderiv ℝ (f ω) z) (bound := fun _ => M) (x₀ := z) (s := univ)
        univ_mem (Eventually.of_forall fun x => hmeas x)
        (Integrable.of_bound (hmeas z) M (Eventually.of_forall fun ω => hbd ω z))
        (hmeas' z) (Eventually.of_forall fun ω x _ => hbd1 ω x) (integrable_const M)
        (Eventually.of_forall fun ω x _ => (hdiff ω x).hasFDerivAt)
    have hfun : fderiv ℝ (fun z => ∫ ω, f ω z ∂μ) = fun z => ∫ ω, fderiv ℝ (f ω) z ∂μ :=
      funext fun z => (hFd z).fderiv
    have hg : ∀ ω, ContDiff ℝ k (fun z => fderiv ℝ (f ω) z) :=
      fun ω => (hf ω).fderiv_right (by norm_cast)
    have hgb : ∀ j, j ≤ k → ∀ ω z, ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (f ω) z) z‖ ≤ M := by
      intro j hj ω z
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (j + 1) (by omega) ω z
    obtain ⟨hIH, hIHb⟩ := ih (G := V →L[ℝ] G) (fun ω => fderiv ℝ (f ω)) M hg hgb
      (fun z => hmeas' z)
    have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun z => ∫ ω, f ω z ∂μ) := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hFd z).differentiableAt, fun h => ?_, ?_⟩
      · simp at h
      · rw [hfun]
        exact hIH
    refine ⟨hcd, fun j hj z => ?_⟩
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact trkCR_norm_integral_le (fun ω => f ω z) M (fun ω => hbd ω z)
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, hfun]
      exact hIHb j (by omega) z

end VPFPChaos.Tracking.Core
