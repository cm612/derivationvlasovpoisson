module

public import RieszChaos.ProofsB.Schatten4Bridge

/-! # Spectral conversion of the physical composition majorant on any interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal NNReal InnerProduct InnerProductSpace

theorem infoGram_short_schatten4_of_comp {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (A : ℝ → Phase → Phase → ℝ) {K : ℝ}
    (hcomp : ∀ s (hs : s ∈ profileTimeInterval T),
      Schatten4CompBound (vlasovMeasure f 0)
        (pulledBackKernel α f D.Φ s) (A s))
    (hA : ∀ s (hs : s ∈ profileTimeInterval T),
      kernelHSNorm (vlasovMeasure f 0) (A s) ≤ K) :
    ∃ hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s),
      ∀ s (hs : s ∈ profileTimeInterval T),
        schatten4Norm (D.Tfam s) (hT4 s hs) ≤ Real.sqrt K := by
  have hbound : ∀ s (hs : s ∈ profileTimeInterval T),
      ∃ h : IsSchatten4 (D.Tfam s),
        schatten4Norm (D.Tfam s) h ≤ Real.sqrt K := by
    intro s hs
    have hS := D.kernel_schur s hs
    let hSdata : Schatten4SchurData (vlasovMeasure f 0)
        (pulledBackKernel α f D.Φ s) :=
      ⟨hS.measurable, hS.row, hS.column⟩
    have hmain := isSchatten4_of_compBound (μ := vlasovMeasure f 0)
      hSdata (hcomp s hs) (D.propagator.represents s hs)
    refine ⟨hmain.1, ?_⟩
    have hsq : schatten4Norm (D.Tfam s) hmain.1 ^ 2 ≤ K :=
      (hmain.2 hmain.1).trans (hA s hs)
    have hx0 : 0 ≤ schatten4Norm (D.Tfam s) hmain.1 :=
      schatten4Norm_nonneg _ _
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hx0] at hsqrt
  classical
  let hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s) :=
    fun s hs => Classical.choose (hbound s hs)
  refine ⟨hT4, ?_⟩
  intro s hs
  exact Classical.choose_spec (hbound s hs)

theorem infoGram_short_schatten4_of_physical_comp {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {C K : ℝ} (hC : 0 ≤ C)
    (hphys_hs : ∀ s (hs : s ∈ profileTimeInterval T),
      IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C))
    (hphys_comp : ∀ s (hs : s ∈ profileTimeInterval T),
      ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
        ∫⁻ w, ‖linearisedKernel α f s w p.1 * linearisedKernel α f s w p.2‖ₑ
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2))
    (hA : ∀ s (hs : s ∈ profileTimeInterval T),
      kernelHSNorm (vlasovMeasure f 0) (schatten4EndpointMajorant D.Φ s C) ≤ K) :
    ∃ hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s),
      ∀ s (hs : s ∈ profileTimeInterval T),
        schatten4Norm (D.Tfam s) (hT4 s hs) ≤ Real.sqrt K := by
  refine infoGram_short_schatten4_of_comp D (fun s => schatten4EndpointMajorant D.Φ s C)
    (K := K) ?_ ?_
  · intro s hs
    exact schatten4CompBound_of_phys D hs hC (hphys_hs s hs) (hphys_comp s hs)
  · intro s hs
    exact hA s hs



end RieszChaos.ProofsB
