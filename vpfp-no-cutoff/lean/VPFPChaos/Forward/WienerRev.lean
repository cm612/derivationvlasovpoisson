module

public import VPFPChaos.Forward.Defs
public import VPFPChaos.Setting.Noise
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Time reversal preserves Wiener measure

Blueprint FORWARD, F-C. The finite-dimensional laws of the reversed noise agree with
the Brownian laws by Gaussianity and the covariance calculation, including after the reversal horizon.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-- The finite-dimensional law of a reversed real Brownian motion, continued after the horizon. -/
private theorem preBrownian_rev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (r : ℝ≥0) :
    IsPreBrownianReal (fun t ω => B (max r t) ω - B (r - t) ω) P := by
  let := hB.isGaussianProcess.isProbabilityMeasure
  classical
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
  · exact hB.isGaussianProcess.of_isGaussianProcess fun t =>
      ⟨{max r t, r - t},
        { toFun := fun x => x ⟨max r t, by simp⟩ - x ⟨r - t, by simp⟩
          map_add' := by intro x y; simp only [Pi.add_apply]; ring
          map_smul' := by intro m x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, by simp⟩
  · intro t
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_zero]
  · intro s t hst
    rw [covariance_fun_sub_fun_sub]
    · simp_rw [hB.covariance_fun_eval]
      have h1 : min (max r s) (max r t) = max r s :=
        min_eq_left (max_le_max_left _ hst)
      have h2 : min (max r s) (r - t) = r - t :=
        min_eq_right (le_trans tsub_le_self (le_max_left _ _))
      have h3 : min (r - s) (max r t) = r - s :=
        min_eq_left (le_trans tsub_le_self (le_max_left _ _))
      have h4 : min (r - s) (r - t) = r - t :=
        min_eq_right (tsub_le_tsub_left hst _)
      rw [h1, h2, h3, h4]
      by_cases hs : s ≤ r
      · rw [max_eq_left hs, NNReal.coe_sub hs]
        ring
      · have hs' : r ≤ s := le_of_not_ge hs
        simp [max_eq_right hs', tsub_eq_zero_of_le hs']
    all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- One-particle path reversal. -/
private noncomputable def reversePath (r : ℝ≥0) (w : C(ℝ≥0, Pos)) : C(ℝ≥0, Pos) :=
  ⟨fun s => w (max r s) - w (r - s),
    (w.continuous.comp (continuous_const.max continuous_id)).sub
      (w.continuous.comp (continuous_const.sub continuous_id))⟩

/-- Evaluation at each time is the difference of two measurable evaluations. -/
private theorem measurable_reversePath (r : ℝ≥0) : Measurable (reversePath r) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  exact (ContinuousMap.measurable_eval (max r t)).sub (ContinuousMap.measurable_eval (r-t))

/-- The joint coordinate evaluation map generates the measurable space of continuous vector paths. -/
private def evalCoords (w : C(ℝ≥0, Pos)) : Fin 3 → ℝ≥0 → ℝ :=
  fun i t => w t i

/-- Each coordinate path, considered as a function of time, is measurable. -/
private theorem measurable_evalCoords_coord (i : Fin 3) :
    Measurable (fun w => evalCoords w i) := by
  apply measurable_pi_iff.2
  intro t
  exact (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp
    (ContinuousMap.measurable_eval t)

/-- The vector of coordinate paths is measurable. -/
private theorem measurable_evalCoords : Measurable evalCoords :=
  measurable_pi_iff.2 measurable_evalCoords_coord

/-- The joint coordinate evaluations generate the Borel sigma algebra on continuous paths. -/
private theorem comap_evalCoords :
    MeasurableSpace.comap evalCoords (inferInstance : MeasurableSpace (Fin 3 → ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace C(ℝ≥0, Pos)) := by
  apply le_antisymm measurable_evalCoords.comap_le
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun t => ?_
  let ev : (Fin 3 → ℝ≥0 → ℝ) → Pos := fun x =>
    WithLp.toLp 2 (fun i => x i t)
  have hev : Measurable ev := by
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))
  have heq : (fun w : C(ℝ≥0, Pos) => w t) = ev ∘ evalCoords := by
    funext w
    ext i
    rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hev.comap_le

/-- Reversal preserves the single-vector path law. -/
private theorem wiener_reversePath (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (r : ℝ≥0) : W.map (reversePath r) = W := by
  let := hW.isProbabilityMeasure
  let rev : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t => f (max r t) - f (r - t)
  have hmrev : Measurable rev := measurable_pi_iff.2 fun t =>
    (measurable_pi_apply (max r t)).sub (measurable_pi_apply (r - t))
  have hcoord (i : Fin 3) :
      W.map (fun w => rev (evalCoords w i)) = W.map (fun w => evalCoords w i) := by
    have hB := (hW.isBrownianReal_coord i).toIsPreBrownianReal
    have hr := preBrownian_rev hB r
    refine (map_eq_iff_forall_finset_map_restrict_eq
      (hmrev.comp (measurable_evalCoords_coord i)).aemeasurable
      (measurable_evalCoords_coord i).aemeasurable).2 ?_
    intro J
    exact (hr.hasLaw J).map_eq.trans (hB.hasLaw J).map_eq.symm
  have hind : iIndepFun (fun i w => evalCoords w i) W := hW.iIndepFun_coord
  have hind' := hind.comp (fun _ => rev) (fun _ => hmrev)
  have heq : (evalCoords ∘ reversePath r) = fun w i => rev (evalCoords w i) := by
    funext w i t
    rfl
  have hmap : W.map (evalCoords ∘ reversePath r) = W.map evalCoords := by
    rw [heq]
    calc
      W.map (fun w i => rev (evalCoords w i)) =
          Measure.pi (fun i => W.map (fun w => rev (evalCoords w i))) := by
        simpa only [Function.comp_def] using hind'.map_fun_eq_pi_map (fun i =>
          (hmrev.comp (measurable_evalCoords_coord i)).aemeasurable)
      _ = Measure.pi (fun i => W.map (fun w => evalCoords w i)) := by simp_rw [hcoord]
      _ = W.map evalCoords := (hind.map_fun_eq_pi_map (fun i =>
        (measurable_evalCoords_coord i).aemeasurable)).symm
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap evalCoords inferInstance] S := by
    rw [comap_evalCoords]
    exact hS
  obtain ⟨U, hU, rfl⟩ := hS'
  calc
    (W.map (reversePath r)) (evalCoords ⁻¹' U) =
        ((W.map (reversePath r)).map evalCoords) U :=
      (Measure.map_apply measurable_evalCoords hU).symm
    _ = (W.map evalCoords) U := by
      rw [Measure.map_map measurable_evalCoords (measurable_reversePath r), hmap]
    _ = W (evalCoords ⁻¹' U) := Measure.map_apply measurable_evalCoords hU

/-- Time reversal through any horizon preserves the independent Wiener paths. -/
theorem wiener_rev {N : ℕ} (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (r : ℝ≥0) :
    (Measure.pi fun _ : Fin N => W).map (revNoise N r) = Measure.pi fun _ : Fin N => W := by
  let := hW.isProbabilityMeasure
  have heq : revNoise N r = fun w i => reversePath r (w i) := rfl
  rw [heq, Measure.pi_map_pi (fun _ => (measurable_reversePath r).aemeasurable)]
  simp_rw [wiener_reversePath W hW r]

end VPFPChaos
