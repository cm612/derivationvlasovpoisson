module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace RieszChaos.ProofsB

private theorem varSup_perturb_primitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t)
    (A : ℝ → E) (ha : ContinuousOn A (Icc 0 t)) :
    ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun u => ∫ r in (0 : ℝ)..u, A r)
      (A s) (Icc 0 t) s := by
  let B (r : ℝ) := A (projIcc 0 t ht r)
  have hB : Continuous B :=
    ha.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun r => (projIcc 0 t ht r).property)
  have hEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : B s = A s := by
    simp only [B, projIcc_of_mem ht hs]
  intro s hs
  have hd := intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable 0 s)
    hB.aestronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
  rw [hEq s hs] at hd
  refine hd.hasDerivWithinAt.congr_of_mem (fun u hu => ?_) hs
  exact intervalIntegral.integral_congr fun r hr =>
    (hEq r (uIcc_subset_Icc ⟨le_rfl, ht⟩ hu hr)).symm

/-- Continuity of the cancellation term in the integrated-generator
perturbation identity. -/
theorem varSup_perturb_cont {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t) (T R U V : ℝ → E →L[ℝ] E)
    (hc : ContinuousOn T (Icc 0 t)) (hr : ContinuousOn R (Icc 0 t))
    (hu : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt U (-(T s * U s)) (Icc 0 t) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt V (V s * R s) (Icc 0 t) s) :
    let F (s : ℝ) := ∫ r in (0 : ℝ)..s, T r - R r
    ContinuousOn (fun s => V s * (R s * F s - F s * T s) * U s) (Icc 0 t) := by
  intro F
  have hf : ContinuousOn F (Icc 0 t) := fun s hs =>
    (varSup_perturb_primitive ht _ (hc.sub hr) s hs).continuousWithinAt
  have hU : ContinuousOn U (Icc 0 t) := fun s hs => (hu s hs).continuousWithinAt
  have hV : ContinuousOn V (Icc 0 t) := fun s hs => (hv s hs).continuousWithinAt
  exact (hV.mul ((hr.mul hf).sub (hf.mul hc))).mul hU

/-- Integrating the derivative of `V (1 + F) U` isolates the integrated
generator difference `F` in the perturbation formula. -/
theorem varSup_perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t) (T R U V : ℝ → E →L[ℝ] E)
    (hc : ContinuousOn T (Icc 0 t)) (hr : ContinuousOn R (Icc 0 t))
    (hu : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt U (-(T s * U s)) (Icc 0 t) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt V (V s * R s) (Icc 0 t) s)
    (hu0 : U 0 = 1) (hvt : V t = 1) :
    let F (s : ℝ) := ∫ r in (0 : ℝ)..s, T r - R r
    V 0 - U t = F t * U t - ∫ s in (0 : ℝ)..t, V s * (R s * F s - F s * T s) * U s := by
  intro F
  let W (s : ℝ) := V s * (1 + F s) * U s
  let G (s : ℝ) := V s * (R s * F s - F s * T s) * U s
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : HasDerivWithinAt W (G s) (Icc 0 t) s := by
    have hF : HasDerivWithinAt F (T s - R s) (Icc 0 t) s :=
      varSup_perturb_primitive ht _ (hc.sub hr) s hs
    have hh : HasDerivWithinAt (fun s => 1 + F s) (T s - R s) (Icc 0 t) s := hF.const_add 1
    refine (((hv s hs).mul hh).mul (hu s hs)).congr_deriv ?_
    dsimp only [G, Pi.mul_apply]
    noncomm_ring
  have hW : ContinuousOn W (Icc 0 t) := fun s hs => (hd s hs).continuousWithinAt
  have hG : ContinuousOn G (Icc 0 t) := varSup_perturb_cont ht T R U V hc hr hu hv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hW
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hG.intervalIntegrable_of_Icc ht)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  change V 0 - U t = F t * U t - ∫ s in (0 : ℝ)..t, G s
  rw [hFTC]
  simp only [W, hu0, hvt, hF0, add_zero, one_mul, mul_one, add_mul]
  abel

end RieszChaos.ProofsB
