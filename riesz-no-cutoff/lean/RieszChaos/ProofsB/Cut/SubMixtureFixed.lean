module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.SubMixturePhysicalReg
public import RieszChaos.ProofsB.Cut.SubMixtureFixedMoments
public import RieszChaos.ProofsB.Cut.SubMixtureSource
public import RieszChaos.ProofsB.Cut.NineFixed

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The remaining integrability inputs are the two physical transport residuals. -/
def cut_sub_mix_fixed_residuals (D : CutTrial) (sc : MidScales) (N : ℕ) : Prop :=
  let P := cut_mix_P (N:=N) D sc
  let Z := cut_mix_Z (N:=N) D sc
  let W := cut_mix_W (N:=N) D sc
  ∀ s ∈ Icc 0 D.T,
    Integrable (fun X => particleTransportDerivative D.T (D.S N) P s X +
      pairKernelAverage (cut_mix_q D (sc.r N) N s) X + W s X)
      (productLaw (D.F N) s N) ∧
    Integrable (fun X => particleTransportDerivative D.T (D.S N) Z s X - W s X)
      (productLaw (D.F N) s N)

set_option maxHeartbeats 730000 in
theorem cut_sub_mix_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D)
    {N : ℕ} (hN : 2 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    (hrh : sc.r N ≤ sc.h N) (he : cut_sub_mix_fixed_residuals D sc N) :
    let P := cut_mix_P (N:=N) D sc
    let Z := cut_mix_Z (N:=N) D sc
    let W := cut_mix_W (N:=N) D sc
    cut_mix_physical_reg D P Z ∧ cut_nine_fixed D.T (D.F N) (cut_mix_q D (sc.r N) N) (D.S N) P Z W ∧
      ∀ s ∈ Icc 0 D.T,
        Measurable (pairKernelAverage (N := N) (cut_mix_q D (sc.r N) N s)) ∧
        Integrable (fun X : Config N => (pairKernelAverage (cut_mix_q D (sc.r N) N s) X)^2) (productLaw (D.F N) s N) := by
  intro P Z W
  have hN' : 1 ≤ N := by omega
  have hreg : cut_mix_physical_reg D P Z := cut_sub_mix_physical_reg D hm ha hN' sc hsc
  have hmom (s : ℝ) (hs : s ∈ Icc 0 D.T) := cut_sub_mix_fixed_moments D hm ha hN sc hsc hrh hs
  refine ⟨hreg,⟨hreg.symP,hreg.symZ,hreg.measP,hreg.measZ,hreg.tdP,hreg.tdZ,
    fun s hs => (hmom s hs).1,
    fun s hs => (hmom s hs).2.1,
    fun s hs => (hmom s hs).2.2.1,
    fun s hs => (hmom s hs).2.2.2.1.aestronglyMeasurable,
    fun s hs => (hmom s hs).2.2.2.2.2,
    fun s hs => (he s hs).1,
    fun s hs => (he s hs).2⟩,fun s hs => ?_⟩
  have h := cut_sub_mix_source_integrable D hm ha hN hsc.1 hs
  exact ⟨h.1,h.2.2⟩

end RieszChaos.ProofsB
