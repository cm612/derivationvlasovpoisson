module

public import VPFPChaos.Infra.Dynkin.Space
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Independence of the past and of the future increment path of a Wiener path

For a Wiener measure `W` on `C(ℝ≥0, Pos)` and a time `r`, the restriction of the path to `[0,r]`
is independent of the future increment process `h ↦ w (r + h) - w r` (weak Markov property,
whole path).  Two derived paths are introduced:

* `trkCK_incrPath r w`: the path `q ↦ w (max q r) - w r` (the future increments, frozen before `r`);
* `stopPath r w` (from `Infra.Dynkin.Space`): the path `q ↦ w (min q r)`.

Main declarations: `trkCK_indepFun_restr_incrProc`, `trkCK_indepFun_stop_incr`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin
open scoped NNReal ENNReal

/-- The future increment process after time `r`: `h ↦ w (r + h) - w r`. -/
noncomputable def trkCK_incrProc (r : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ≥0 → Pos :=
  fun h => w (r + h) - w r

/-- The path `q ↦ w (max q r) - w r`: the future increments, frozen before `r`. -/
noncomputable def trkCK_incrPath (r : ℝ≥0) (w : C(ℝ≥0, Pos)) : C(ℝ≥0, Pos) :=
  ⟨fun q => w (max q r) - w r,
    (w.continuous.comp (continuous_id.max continuous_const)).sub continuous_const⟩

/-- A path-valued map is measurable for a given σ-algebra on its domain as soon as each
evaluation is. -/
lemma measurable_of_eval' {Z : Type*} {mZ : MeasurableSpace Z} {g : Z → C(ℝ≥0, Pos)}
    (h : ∀ q : ℝ≥0, Measurable[mZ] fun z => g z q) : Measurable[mZ] g :=
  ContinuousMap.measurable_iff_eval.2 h

/-- The increment process is measurable. -/
lemma measurable_trkCK_incrProc (r : ℝ≥0) : Measurable (trkCK_incrProc r) :=
  measurable_pi_iff.2 fun h =>
    ((ContinuousMap.measurable_eval (r + h)).sub (ContinuousMap.measurable_eval r))

/-- The frozen future increment path is measurable. -/
lemma measurable_trkCK_incrPath (r : ℝ≥0) : Measurable (trkCK_incrPath r) :=
  measurable_of_eval' fun q => by
    have h1 : Measurable fun w : C(ℝ≥0, Pos) => w (max q r) := ContinuousMap.measurable_eval _
    have h2 : Measurable fun w : C(ℝ≥0, Pos) => w r := ContinuousMap.measurable_eval _
    exact h1.sub h2

/-- The coordinate-wise Markov property: the restriction to `[0,t]` is independent of the
future increment process of the noise. -/
theorem trkCK_indepFun_restr_incrProc {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (t : ℝ≥0) :
    IndepFun (restrPath t) (trkCK_incrProc t) W := by
  haveI := hW.isProbabilityMeasure
  let X : Fin 3 → C(ℝ≥0, Pos) → (ℝ≥0 → ℝ) := fun j w s => w s j
  let Ψ : (ℝ≥0 → ℝ) → (Set.Iic t → ℝ) := fun x s => x s
  let Λ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun x h => x (t + h) - x t
  have hX : ∀ j, Measurable (X j) := fun j =>
    measurable_pi_iff.2 fun s =>
      (measurable_coordPos j).comp (ContinuousMap.measurable_eval (s : ℝ≥0))
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun s => measurable_pi_apply _
  have hΛ : Measurable Λ := measurable_pi_iff.2 fun h =>
    (measurable_pi_apply (t + h)).sub (measurable_pi_apply t)
  have hpair : iIndepFun (fun j w => (Ψ (X j w), Λ (X j w))) W :=
    hW.iIndepFun_coord.comp (fun _ x => (Ψ x, Λ x)) fun _ => hΨ.prodMk hΛ
  have hwithin : ∀ j, IndepFun (fun w => Ψ (X j w)) (fun w => Λ (X j w)) W := by
    intro j
    have hB := (hW.isBrownianReal_coord j).toIsPreBrownianReal.indepFun_shift t
    exact hB.symm
  have hD := indepFun_block (A := Fin 3) (α := fun _ => Set.Iic t → ℝ)
    (β := fun _ => ℝ≥0 → ℝ) (f := fun j w => Ψ (X j w)) (g := fun j w => Λ (X j w))
    (fun j => hΨ.comp (hX j)) (fun j => hΛ.comp (hX j)) hpair hwithin
  let Θ1 : (Fin 3 → (Set.Iic t → ℝ)) → (Set.Iic t → Pos) :=
    fun x s => WithLp.toLp 2 (fun j => x j s)
  let Θ2 : (Fin 3 → (ℝ≥0 → ℝ)) → (ℝ≥0 → Pos) :=
    fun y h => WithLp.toLp 2 (fun j => y j h)
  have hΘ1 : Measurable Θ1 := measurable_pi_iff.2 fun s =>
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun j => (measurable_pi_apply s).comp (measurable_pi_apply j))
  have hΘ2 : Measurable Θ2 := measurable_pi_iff.2 fun h =>
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.2 fun j => (measurable_pi_apply h).comp (measurable_pi_apply j))
  have e1 : restrPath t = Θ1 ∘ (fun w j => Ψ (X j w)) := by
    funext w s
    exact (WithLp.toLp_ofLp 2 (w s)).symm
  have e2 : trkCK_incrProc t = Θ2 ∘ (fun w j => Λ (X j w)) := by
    funext w h
    show w (t + h) - w t = WithLp.toLp 2 (fun j => w (t + h) j - w t j)
    ext j
    simp
  rw [e1, e2]
  exact hD.comp hΘ1 hΘ2

/-- The stopped path is measurable with respect to the restriction to `[0,r]`. -/
lemma trkCK_comap_stop_le (r : ℝ≥0) :
    MeasurableSpace.comap (stopPath r) inferInstance ≤
      MeasurableSpace.comap (restrPath r) inferInstance := by
  apply Measurable.comap_le
  refine measurable_of_eval' fun q => ?_
  exact (measurable_pi_apply (⟨min q r, min_le_right q r⟩ : Set.Iic r)).comp
    (comap_measurable (restrPath r))

/-- The frozen future path is measurable with respect to the future increment process. -/
lemma trkCK_comap_incrPath_le (r : ℝ≥0) :
    MeasurableSpace.comap (trkCK_incrPath r) inferInstance ≤
      MeasurableSpace.comap (trkCK_incrProc r) inferInstance := by
  apply Measurable.comap_le
  refine measurable_of_eval' fun q => ?_
  have hfun : (fun w => trkCK_incrPath r w q) =
      (fun x : ℝ≥0 → Pos => x (max q r - r)) ∘ trkCK_incrProc r := by
    funext w
    simp only [Function.comp, trkCK_incrPath, trkCK_incrProc, ContinuousMap.coe_mk,
      add_tsub_cancel_of_le (le_max_right q r)]
  rw [hfun]
  exact (measurable_pi_apply _).comp (comap_measurable (trkCK_incrProc r))

/-- The stopped path and the frozen future increments are independent under a Wiener measure. -/
theorem trkCK_indepFun_stop_incr {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (r : ℝ≥0) :
    IndepFun (stopPath r) (trkCK_incrPath r) W := by
  haveI := hW.isProbabilityMeasure
  have hR := trkCK_indepFun_restr_incrProc hW r
  rw [IndepFun_iff_Indep] at hR ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hR (trkCK_comap_stop_le r))
    (trkCK_comap_incrPath_le r)

end VPFPChaos.Tracking.Core
