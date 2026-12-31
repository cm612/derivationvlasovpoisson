module

public import VPFPChaos.Tracking.X2.DRowMean
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# X2: deterministic and probabilistic estimates for the maximal row

This file prepares the maximal-row summand of `trkX2_D`: the pointwise real kernel
`trkX2_rowPhi`, its uniform mean bound under the spatial marginal of `initialMeasure fIn`,
and the identity of the `ℝ≥0∞` row with the `ofReal` of its real counterpart.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Fubini for a product of one-dimensional `ℝ≥0∞` integrands under a finite product measure. -/
lemma trkX2_lintegral_fin_prod {n : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ X : Fin n → α, ∏ i : Fin n, f i (X i) ∂(Measure.pi fun _ => ν)
      = ∏ i : Fin n, ∫⁻ x : α, f i x ∂ν := by
  induction n with
  | zero =>
      haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => ν) := inferInstance
      simp [Finset.univ_eq_empty]
  | succ n ih =>
      classical
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (0 : Fin (n + 1))
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => ν)
          (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (0 : Fin (n + 1))
      let F : (Fin (n + 1) → α) → ℝ≥0∞ := fun X => ∏ i : Fin (n + 1), f i (X i)
      let G : α × (Fin n → α) → ℝ≥0∞ := fun p =>
        f 0 p.1 * ∏ j : Fin n, f (Fin.succ j) (p.2 j)
      have hFmeas : Measurable F := by
        apply Finset.measurable_prod
        intro i _
        exact (hf i).comp (measurable_pi_apply i)
      have hGmeas : Measurable G := by
        have h1 : Measurable (f 0) := hf 0
        have h2 : Measurable fun p : α × (Fin n → α) => ∏ j : Fin n, f (Fin.succ j) (p.2 j) := by
          apply Finset.measurable_prod
          intro j _
          exact (hf (Fin.succ j)).comp ((measurable_pi_apply j).comp measurable_snd)
        exact h1.comp measurable_fst |>.mul h2
      have hFcomp : (fun X : Fin (n + 1) → α => ∏ i : Fin (n + 1), f i (X i))
          = fun X => G (e X) := by
        funext X
        simp only [G, e]
        rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        change ∏ i : Fin (n + 1), f i (X i) =
          f 0 (X 0) * ∏ j : Fin n, f (Fin.succ j) (X (Fin.succAbove 0 j))
        rw [Fin.prod_univ_succAbove (fun i => f i (X i)) 0]
        rfl
      rw [hFcomp, hmp.lintegral_comp hGmeas]
      rw [lintegral_prod _ hGmeas.aemeasurable]
      have hinner : ∀ x : α,
          ∫⁻ Y : Fin n → α, G (x, Y) ∂(Measure.pi fun _ : Fin n => ν)
            = f 0 x * ∏ j : Fin n, ∫⁻ y : α, f (Fin.succ j) y ∂ν := by
        intro x
        have hGx : (fun Y : Fin n → α => G (x, Y))
            = fun Y => f 0 x * ∏ j : Fin n, f (Fin.succ j) (Y j) := by
          funext Y; rfl
        rw [hGx, lintegral_const_mul _ (by
          apply Finset.measurable_prod
          intro j _
          exact (hf (Fin.succ j)).comp (measurable_pi_apply j))]
        congr 1
        exact ih (fun j => f (Fin.succ j)) (fun j => hf (Fin.succ j))
      calc ∫⁻ x : α, ∫⁻ Y : Fin n → α, G (x, Y) ∂(Measure.pi fun _ : Fin n => ν) ∂ν
          = ∫⁻ x : α, f 0 x * ∏ j : Fin n, ∫⁻ y : α, f (Fin.succ j) y ∂ν ∂ν :=
            lintegral_congr hinner
        _ = (∫⁻ x : α, f 0 x ∂ν) * ∏ j : Fin n, ∫⁻ y : α, f (Fin.succ j) y ∂ν :=
            lintegral_mul_const _ (hf 0)
        _ = ∏ i : Fin (n + 1), ∫⁻ x : α, f i x ∂ν := by
            rw [Fin.prod_univ_succAbove (fun i => ∫⁻ x : α, f i x ∂ν) 0]
            rfl

/-- A "star" product integral: for an i.i.d. product measure, integrating
`∏_{j ≠ i} g (X i) (X j)` costs one factor `B` per `j ≠ i`. -/
lemma trkX2_star_integral_le {n : ℕ} {ν : Measure Pos} [IsProbabilityMeasure ν]
    (g : Pos → Pos → ℝ≥0∞) (hg : Measurable fun p : Pos × Pos => g p.1 p.2)
    {B : ℝ≥0∞} (hB : ∀ x : Pos, ∫⁻ y : Pos, g x y ∂ν ≤ B)
    (i : Fin (n + 1)) :
    ∫⁻ X : Fin (n + 1) → Pos,
        ∏ j : Fin n, g (X i) (X (i.succAbove j)) ∂(Measure.pi fun _ => ν)
      ≤ B ^ n := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Pos) i
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => ν)
      (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  let f : Pos × (Fin n → Pos) → ℝ≥0∞ := fun p => ∏ j : Fin n, g p.1 (p.2 j)
  have hf : Measurable f := by
    apply Finset.measurable_prod
    intro j _
    exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hFcomp : (fun X : Fin (n + 1) → Pos => ∏ j : Fin n, g (X i) (X (i.succAbove j)))
      = fun X => f (e X) := by
    funext X
    simp only [f, e]
    rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    congr 1
  rw [hFcomp, hmp.lintegral_comp hf, lintegral_prod _ hf.aemeasurable]
  have hinner : ∀ x : Pos,
      ∫⁻ Y : Fin n → Pos, f (x, Y) ∂(Measure.pi fun _ : Fin n => ν) ≤ B ^ n := by
    intro x
    have hfx : Measurable fun Y : Fin n → Pos => f (x, Y) := hf.comp (measurable_const.prodMk measurable_id)
    have h1 : ∫⁻ Y : Fin n → Pos, f (x, Y) ∂(Measure.pi fun _ : Fin n => ν)
        = ∏ j : Fin n, ∫⁻ y : Pos, g x y ∂ν := by
      have hFc : (fun Y : Fin n → Pos => f (x, Y))
          = fun Y => ∏ j : Fin n, (fun y : Pos => g x y) (Y j) := by
        funext Y; rfl
      rw [hFc]
      exact trkX2_lintegral_fin_prod (fun _ y => g x y) (fun _ => hg.comp (measurable_const.prodMk measurable_id))
    rw [h1]
    calc ∏ j : Fin n, ∫⁻ y : Pos, g x y ∂ν
        ≤ ∏ _j : Fin n, B := by
          apply Finset.prod_le_prod
          intro j _
          exact hB x
      _ = B ^ n := by simp
  calc ∫⁻ x : Pos, ∫⁻ Y : Fin n → Pos, f (x, Y) ∂(Measure.pi fun _ : Fin n => ν) ∂ν
      ≤ ∫⁻ _x : Pos, B ^ n ∂ν := lintegral_mono hinner
    _ = B ^ n := by
        rw [lintegral_const]
        simp


end VPFPChaos.Tracking.X2
