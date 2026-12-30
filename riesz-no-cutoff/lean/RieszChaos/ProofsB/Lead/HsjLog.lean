module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace RieszChaos.ProofsB

lemma hsj_log_abs_int (t : ℝ) (ht : 0 < t) :
    ∫ s in (0:ℝ)..t, |Real.log s| ≤ t * (1 + |Real.log t|) := by
  have hint1 : IntervalIntegrable (fun s => |Real.log s|) volume 0 t :=
    intervalIntegral.intervalIntegrable_log'.abs
  have hint2 : IntervalIntegrable (fun s => |Real.log t| + (Real.log t - Real.log s)) volume 0 t :=
    intervalIntegrable_const.add (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
  have hpt : ∀ x ∈ Ioc (0:ℝ) t, |Real.log x| ≤ |Real.log t| + (Real.log t - Real.log x) := by
    intro x hx
    have hxt : Real.log x ≤ Real.log t := Real.log_le_log hx.1 hx.2
    calc |Real.log x| = |Real.log t - (Real.log t - Real.log x)| := by ring_nf
      _ ≤ |Real.log t| + |Real.log t - Real.log x| := abs_sub _ _
      _ = |Real.log t| + (Real.log t - Real.log x) := by
          rw [abs_of_nonneg (show (0:ℝ) ≤ Real.log t - Real.log x by linarith)]
  have hmono : ∫ s in (0:ℝ)..t, |Real.log s|
      ≤ ∫ s in (0:ℝ)..t, (|Real.log t| + (Real.log t - Real.log s)) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ht.le hint1 hint2
      (fun x hx => hpt x ⟨hx.1, hx.2.le⟩)
  have hval : ∫ s in (0:ℝ)..t, (|Real.log t| + (Real.log t - Real.log s))
      = t * |Real.log t| + t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'),
      intervalIntegral.integral_const, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log]
    simp
  linarith [hmono, hval]

lemma hsj_log_abs_int_sub (t : ℝ) (ht : 0 < t) :
    ∫ r in (0:ℝ)..t, |Real.log (t - r)| ≤ t * (1 + |Real.log t|) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t) (fun s => |Real.log s|) t
  simp only [sub_self, sub_zero] at h
  rw [h]
  exact hsj_log_abs_int t ht

lemma hsj_log_abs_sub_int (t : ℝ) :
    IntervalIntegrable (fun r => |Real.log (t - r)|) volume 0 t := by
  have hf : IntervalIntegrable (fun s => |Real.log s|) volume 0 t :=
    intervalIntegral.intervalIntegrable_log'.abs
  have h2 := hf.comp_sub_left t
  simpa only [sub_self, sub_zero] using h2.symm

end RieszChaos.ProofsB
