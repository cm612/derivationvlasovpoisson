module

public import RieszChaos.ProofsB.VarSup.ProcessAdjointCurve

/-! # Empirical derivatives in physical coordinates (TeX 648–664) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
  {P : VarSupExperiment hf} {φ : ProcessTest f T} {ψ : AdjointRepresentative P.D φ}

/-- The empirical test along the actual particle flow, with both endpoints
free. Its derivative is taken in the running time only. -/
noncomputable def varSupFieldSweep (A : VarSupAdjointCurve P ψ) (n : ℕ) :
    VarSupSweep T n where
  F t s z := empiricalField (A.a t s) (P.S n s z)
  G t s z := (n : ℝ)^(-(1/2 : ℝ)) * ∑ i,
    (A.c t s (P.S n s z i) + A.g t s (P.S n s z i)
      (RieszChaos.rieszAcceleration α (P.S n s z) i -
        rieszField α f s (position (P.S n s z i))))
  measurable t s hs := by
    have ha : Continuous (A.a t s) :=
      (A.continuous t t.2).comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hs,mem_univ x⟩)
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ =>
      ha.measurable.comp ((measurable_pi_apply i).comp ((P.hS n).measurable s))
  continuous t z hz := by
    have hS : Continuous fun s => P.S n s z :=
      continuous_iff_continuousAt.mpr fun s => ((P.hS n).deriv s z hz).continuousAt
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    exact (A.continuous t t.2).comp
      (continuous_id.prodMk ((continuous_apply i).comp hS)).continuousOn
      (fun s hs => ⟨hs,mem_univ _⟩)
  deriv t z hz s hs := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum (A := fun i r => A.a t r (P.S n r z i))
    intro i _
    exact A.deriv t t.2 s hs (fun r => P.S n r z i)
      (RieszChaos.rieszAcceleration α (P.S n s z) i) (hasDerivAt_pi.mp ((P.hS n).deriv s z hz) i)

/-- Both endpoints agree exactly, including the normalization of the
adjoint sample. -/
theorem varSup_field_endpoints (A : VarSupAdjointCurve P ψ) (n : ℕ) (z : Config n)
    (t : processTimeInterval T) :
    (varSupFieldSweep A n).F t t z - (varSupFieldSweep A n).F t 0 z =
      processFieldAt P.D (P.S n) t (φ.toFun t) z - varSupAdjointSample ψ z t := by
  simp only [varSupFieldSweep,empiricalField, (P.hS n).zero, A.initial t t.2, A.terminal t t.2,
    processFieldAt,pulledBackEmpiricalField,vlasovPullback,backwardCharacteristic,
    varSupAdjointSample,Real.sqrt_eq_rpow,Real.rpow_neg (Nat.cast_nonneg n)]

end RieszChaos.ProofsB
