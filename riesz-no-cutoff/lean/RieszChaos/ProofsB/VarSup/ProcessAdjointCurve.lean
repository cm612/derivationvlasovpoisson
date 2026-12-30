module

public import RieszChaos.ProofsB.VarSup.ProcessFieldCost
public import RieszChaos.ProofsB.VarSup.ProcessFieldAlgebra

/-! # The adjoint transport identity in physical coordinates (TeX 648–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The physical test and its transport equation along an arbitrary forced
characteristic. The last integral gives the first projection with its sign.
The first time argument is the terminal parameter. -/
structure VarSupAdjointCurve (P : VarSupExperiment hf) {φ : ProcessTest f T}
    (ψ : AdjointRepresentative P.D φ) where
  a : ℝ → ℝ → Phase → ℝ
  g : ℝ → ℝ → Phase → Pos →L[ℝ] ℝ
  c : ℝ → ℝ → Phase → ℝ
  initial : ∀ t ∈ processTimeInterval T, ∀ x, a t 0 x = ψ.ψ t x
  terminal : ∀ t ∈ processTimeInterval T, ∀ x, a t t x = φ.toFun t (P.D.Φ 0 t x)
  continuous : ∀ t ∈ processTimeInterval T, ContinuousOn (Function.uncurry (a t))
    (Icc 0 t ×ˢ (univ : Set Phase))
  deriv : ∀ t ∈ processTimeInterval T, ∀ s ∈ Ioo (0 : ℝ) t,
    ∀ (x : ℝ → Phase) (b : Pos), HasDerivAt x (velocity (x s), b) s →
      HasDerivAt (fun r => a t r (x r))
        (c t s (x s) + g t s (x s) (b - rieszField α f s (position (x s)))) s
  B : ℝ
  nonneg : 0 ≤ B
  meas : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, Measurable (g t s) ∧ Measurable (c t s)
  bound : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, ∀ x,
    ‖g t s x‖ ≤ B ∧ |c t s x| ≤ B
  lip : ∀ s ∈ Ioo (0 : ℝ) T, ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
    ∀ x, ‖g u s x - g v s x‖ ≤ B * dist u v ∧ |c u s x - c v s x| ≤ B * dist u v
  projection : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, ∀ y,
    c t s y = -(∫ x, g t s x (linearisedForceKernel α f s x y) ∂vlasovMeasure f s)

variable {P : VarSupExperiment hf} {φ : ProcessTest f T}
  {ψ : AdjointRepresentative P.D φ}

/-- The differentiated ordered-pair kernel of the physical test. -/
noncomputable def varSupFieldH (A : VarSupAdjointCurve P ψ) (s t : ℝ) (x y : Phase) :=
  A.g t s x (linearisedForceKernel α f s x y) + A.c t s y

theorem varSup_field_H_cont (A : VarSupAdjointCurve P ψ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) (x y : Phase) :
    ContinuousOn (fun t => varSupFieldH A s t x y) (processTimeInterval T) := by
  have hg : LipschitzOnWith ⟨A.B,A.nonneg⟩ (fun t => A.g t s x) (processTimeInterval T) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [dist_eq_norm]
      exact (A.lip s hs u hu v hv x).1
  have hc : LipschitzOnWith ⟨A.B,A.nonneg⟩ (fun t => A.c t s y) (processTimeInterval T) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [Real.dist_eq]
      exact (A.lip s hs u hu v hv y).2
  exact (hg.continuousOn.clm_apply continuousOn_const).add hc.continuousOn

end RieszChaos.ProofsB
