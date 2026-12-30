module

public import RieszChaos.ProofsB.VarSup.OverlapData
public import RieszChaos.ProofsB.VarSup.OverlapSource

@[expose] public section

open Set
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

/-- Along every collision-free path the corrected likelihood is continuous on
the closed time interval and has the prescribed derivative in its interior. -/
theorem varSup_overlap_path {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousOn (fun r => varSupCorrected f S P r Z) (Icc 0 T) ∧
      ∀ r ∈ Ioo 0 T, HasDerivAt (fun u => varSupCorrected f S P u Z)
        (varSupCorrectedDeriv T f S P r Z) r := by
  have hI : Icc (0 : ℝ) T ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨hr.1, by linarith [hr.2]⟩
  have hflow (r : ℝ) : (fun u => P u (S (u - r) (S r Z))) = fun u => P u (S u Z) := by
    funext u
    rw [← hS.flow_add (u - r) r Z hZ, sub_add_cancel]
  have hDP (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      HasDerivWithinAt (fun u => P u (S u Z))
        (derivWithin (fun u => P u (S (u - r) (S r Z))) (profileTimeInterval T) r)
        (profileTimeInterval T) r := by
    rw [← hflow r]
    exact (hP r hr (S r Z) (hS.preserves_collisionFree r Z hZ)).hasDerivWithinAt
  have hcontP : ContinuousOn (fun r => P r (S r Z)) (Icc 0 T) :=
    fun r hr => ((hDP r (hI hr)).continuousWithinAt.mono hI)
  have htraj : Continuous (fun r => S r Z) :=
    continuous_iff_continuousAt.mpr fun r => (hS.deriv r Z hZ).continuousAt
  have hpart (i : Fin N) : ContinuousOn (fun r => Real.log (f r (S r Z i))) (Icc 0 T) := by
    have hpair : Continuous (fun r => (r, S r Z i)) :=
      continuous_id.prodMk ((continuous_apply i).comp htraj)
    have hden : ContinuousOn (fun r => f r (S r Z i)) (Icc 0 T) :=
      hf.classical.contDiffOn.continuousOn.comp hpair.continuousOn
        (fun r hr => ⟨hI hr, mem_univ _⟩)
    exact hden.log (fun r hr => (hf.positive r (hI hr) _).ne')
  have hlog : ContinuousOn (fun r => pathLogRatio S f (f 0) r Z) (Icc 0 T) := by
    unfold pathLogRatio
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hpart i)
  refine ⟨Real.continuous_exp.comp_continuousOn (hcontP.sub hlog), ?_⟩
  intro r hr
  have hrT : r < T + 1 := by linarith [hr.2]
  have hPr := (hDP r (hI ⟨hr.1.le, hr.2.le⟩)).hasDerivAt (Icc_mem_nhds hr.1 hrT)
  have hLr := varSup_overlap_source hf hS hN hr.1 hr.2 hZ
  refine ((hPr.sub hLr).exp).congr_deriv ?_
  unfold varSupCorrectedDeriv varSupCorrected varSupResidualAt varSupSelfField
  simp only [Pi.sub_apply]
  ring

end RieszChaos.ProofsB
