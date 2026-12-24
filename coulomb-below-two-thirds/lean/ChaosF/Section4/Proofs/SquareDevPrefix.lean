module
public import ChaosF.Section4.Proofs.PointwiseDev

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
set_option maxHeartbeats 600000 in
/-- The physical step deviation on an oriented prefix is the exact
physical impulse with the original step normalization. This is independent of the list and of any sampling event. -/
theorem square_dev_prefix {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i : Fin N) (t : ℝ) (ht : t∈Icc I.a I.b) :
    I.dev E Z back t i =
      impulseVec I.h (I.from' back) t
      (fun u=>(∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-
                      ChaosF.E E.f u (I.ref E Z back u i).1) := by
  have hst : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by cases back <;> simp [Step.from',Step.to',uIcc_comm I.b I.a,uIcc_of_le hI.order]
  have hsub : uIcc (I.from' back) t⊆Icc I.a I.b := by
    rw [←hst]
    exact uIcc_subset_uIcc left_mem_uIcc (hst.symm ▸ ht)
  let X := fun u=>(Z u i).1-(I.ref E Z back u i).1
  let V := fun u=>(Z u i).2-(I.ref E Z back u i).2
  let F := fun u=>(∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-
                      ChaosF.E E.f u (I.ref E Z back u i).1
  obtain ⟨hdX,hdV,hX0,hV0⟩ := pointwise_step_derivatives hE I hI Z hZ back i
  have hFi : ContinuousOn F (Icc I.a I.b) := by
    have hsum : ContinuousOn (fun u=>∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1)) (Icc I.a I.b) := by
      apply continuousOn_finsetSum
      intro k _
      exact (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul (pointwise_pair_cont hE hN I hI Z hZ back i k).1
    exact hsum.sub (pointwise_field_cont hE I hI back Z i)
  have hx : ∀ u∈uIcc (I.from' back) t,HasDerivAt X (V u) u := fun u hu => hdX u (hsub hu)
  have hv : ∀ u∈uIcc (I.from' back) t,HasDerivAt V (F u) u := fun u hu => hdV u (hsub hu)
  have hf : ContinuousOn F (uIcc (I.from' back) t) := hFi.mono hsub
  have he := pointwise_duhamel (I.from' back) t I.h hh X V F hx hv hf hX0 hV0
  exact he
end ChaosF.Proofs
