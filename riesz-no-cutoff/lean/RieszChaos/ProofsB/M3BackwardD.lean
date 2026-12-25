module

public import RieszChaos.ProofsB.M3BackwardLp
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.SchurOperator

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3_isSchurKernel_transposed {μ : Measure Phase} {K : Phase → Phase → ℝ}
    (hK : IsSchurKernel μ K) :
    IsSchurKernel μ (transposedKernel K) where
  measurable := by
    have hfun : Function.uncurry (transposedKernel K) = Function.uncurry K ∘ Prod.swap := by
      funext p
      rfl
    rw [hfun]
    exact hK.measurable.comp measurable_swap
  row := by
    obtain ⟨C, hC⟩ := hK.column
    exact ⟨C, by simpa [transposedKernel] using hC⟩
  column := by
    obtain ⟨C, hC⟩ := hK.row
    exact ⟨C, by simpa [transposedKernel] using hC⟩

noncomputable def m3_backwardD (D : LinearisedPropagatorData 2 T f)
    (a : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ :=
  ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f D.Φ r) z z' * a r z'
    ∂(vlasovMeasure f 0)

lemma m3_backwardD_ae_eq_adjoint [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    m3_backwardD D a r =ᵐ[vlasovMeasure f 0]
      ((((D.Tfam r)†) (m3_backwardLp (μ := vlasovMeasure f 0) hA r) :
          Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) := by
  have hrep := representsIntegralOperator_adjoint_proof
    (D.kernel_schur r hr) (D.propagator.represents r hr)
  have h1 := hrep (m3_backwardLp (μ := vlasovMeasure f 0) hA r)
  filter_upwards [h1] with z hz
  rw [hz]
  unfold m3_backwardD
  refine integral_congr_ae ?_
  filter_upwards [m3_backwardLp_coeFn (μ := vlasovMeasure f 0) hA hr] with z' hz'
  rw [hz']

lemma m3_backwardD_memLp [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    MemLp (m3_backwardD D a r) 2 (vlasovMeasure f 0) := by
  have hmem : MemLp
      ((((D.Tfam r)†) (m3_backwardLp (μ := vlasovMeasure f 0) hA r) :
          Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) 2 (vlasovMeasure f 0) :=
    Lp.memLp _
  exact hmem.ae_eq (m3_backwardD_ae_eq_adjoint D hA hr).symm

end RieszChaos.ProofsB
