module

public import ChaosF.Barrier.Outward
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Section 13, B2(c): calculus for the bootstrap (derivatives of labels, mean value, integrability)
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- First component of a derivative. -/
theorem bd_fst_deriv {f : ℝ → Phase} {f' : Phase} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun r => (f r).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Second component of a derivative. -/
theorem bd_snd_deriv {f : ℝ → Phase} {f' : Phase} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun r => (f r).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Along an entire solution, each label has position derivative velocity and velocity derivative the force. -/
theorem bd_label_deriv {N : ℕ} {K : Pos → Pos} {γ : ℝ → Config N}
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun r => (γ r i).1) ((γ t i).2) t ∧
      HasDerivAt (fun r => (γ r i).2) (CoulombCutoff.particleForce K (γ t) i) t := by
  have h := (hasDerivAt_pi.mp (hγ t)) i
  have hv : (CoulombCutoff.particleField K (γ t) i) = ((γ t i).2, CoulombCutoff.particleForce K (γ t) i) := rfl
  rw [hv] at h
  exact ⟨bd_fst_deriv h, bd_snd_deriv h⟩

/-- Mean value inequality: a derivative bounded by `M` on `[0, t)` controls the increment. -/
theorem bd_mv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f f' : ℝ → E) {t M : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hM : ∀ s ∈ Ico 0 t, ‖f' s‖ ≤ M) :
    ‖f t - f 0‖ ≤ M * t := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (f := f) (f' := f')
    (fun x _ => (hf x).hasDerivWithinAt) hM t ⟨ht, le_rfl⟩
  simpa using this

/-- Measurability of a derivative: `s ↦ f'(s)` is measurable when `f` has derivative `f'` everywhere. -/
theorem bd_meas_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (f f' : ℝ → E) (hf : ∀ s, HasDerivAt f (f' s) s) :
    Measurable f' := by
  have : f' = deriv f := funext fun s => (hf s).deriv.symm
  rw [this]
  exact measurable_deriv f

/-- A measurable real function bounded on `[a, b]` is interval integrable there. -/
theorem bd_intervalIntegrable_of_bound {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hg : Measurable g)
    (hM : ∀ s ∈ Icc a b, |g s| ≤ M) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  apply Measure.integrableOn_of_bounded (M := M) (by simp)
  · exact hg.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => by
      simpa [Real.norm_eq_abs] using hM s hs
