module
public import ChaosF.Section4.Proofs.MissContinuous

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

set_option maxHeartbeats 500000 in
theorem square_dev_max {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (back : Bool) :
    ∃ s : Fin N → ℝ, (∀ i,0 ≤ s i) ∧
      (∀ i,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖ ≤ s i) ∧
      ∀ i,∃ t∈Icc I.a I.b,s i=‖I.dev E Z back t i‖ := by
  classical
  have hphys (j : Fin N) : ContinuousOn (fun u=>Z u j) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) j).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hcont (i : Fin N) : ContinuousOn (fun u=>‖I.dev E Z back u i‖) (Icc I.a I.b) := by
    unfold Step.dev
    exact (((show ContinuousOn (fun _ : ℝ => I.h⁻¹) (Icc I.a I.b) from continuousOn_const).smul ((hphys i).fst.sub (href i).fst)).prodMk ((hphys i).snd.sub (href i).snd)).norm
  choose tmax htmax hmax using (fun i : Fin N => isCompact_Icc.exists_isMaxOn ⟨I.a,le_rfl,ht.order⟩ (hcont i))
  let s := fun i=>‖I.dev E Z back (tmax i) i‖
  refine ⟨s,fun i=>norm_nonneg _,?_,?_⟩
  · intro i t ht
    exact hmax i ht
  · exact fun i=>⟨tmax i,htmax i,rfl⟩
end ChaosF.Proofs
