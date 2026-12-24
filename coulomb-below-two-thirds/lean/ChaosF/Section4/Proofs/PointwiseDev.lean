module
public import ChaosF.Section4.Proofs.PointwiseDuhamel
public import ChaosF.Section4.Proofs.PointwiseContinuity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

theorem pointwise_step_derivatives {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (Z : ℝ→Config N) (hZ : E.Solution Z)
    (back : Bool) (i : Fin N) :
    let X := fun u=>(Z u i).1-(I.ref E Z back u i).1
    let V := fun u=>(Z u i).2-(I.ref E Z back u i).2
    let F := fun u=>(∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-
                      ChaosF.E E.f u (I.ref E Z back u i).1
    (∀ u∈Icc I.a I.b,HasDerivAt X (V u) u) ∧
    (∀ u∈Icc I.a I.b,HasDerivAt V (F u) u) ∧ X (I.from' back)=0 ∧ V (I.from' back)=0 := by
  intro X V F
  have hp := hE.data.pad_pos
  have hw (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hu.1],by linarith [hI.stop,hu.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  have hpD (u : ℝ) : HasDerivAt (fun t=>Z t i) ((Z u i).2,∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1)) u := by
    have he := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)
    dsimp [Env.K,Env.ε,charge,newtonField,CoulombCutoff.particleField,CoulombCutoff.particleForce,Function.comp_def] at he ⊢
    rw [smul_sum] at he
    exact he
  have hrD (u : ℝ) (hu : u∈Icc I.a I.b) : HasDerivAt (fun t=>I.ref E Z back t i)
      ((I.ref E Z back u i).2,ChaosF.E E.f u (I.ref E Z back u i).1) u :=
    hE.flow.deriv (I.from' back) (hw _ hf) u (hw u hu) (Z (I.from' back) i)
  have hself : I.ref E Z back (I.from' back) i=Z (I.from' back) i :=
    hE.flow.self _ (hw _ hf) _
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hpD u)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hrD u hu))
  · intro u hu
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hpD u)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hrD u hu))
  · dsimp only [X]; rw [hself,sub_self]
  · dsimp only [V]; rw [hself,sub_self]

/-- Continuity of all pair forces on both arrays. -/
theorem pointwise_pair_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.InTime E.T)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i k : Fin N) :
    ContinuousOn (fun u=>E.K N ((Z u i).1-(Z u k).1)) (Icc I.a I.b) ∧
    ContinuousOn (fun u=>E.K N ((I.ref E Z back u i).1-(I.ref E Z back u k).1)) (Icc I.a I.b) := by
  have hp := hE.data.pad_pos
  have hh (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hu.1],by linarith [hI.stop,hu.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hK := pointwise_core_cont hE.cut hε
  have hphys (j : Fin N) : ContinuousOn (fun u=>Z u j) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) j).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href (j : Fin N) : ContinuousOn (fun u=>I.ref E Z back u j) (Icc I.a I.b) :=
    fun u hu=>(hE.flow.deriv (I.from' back) (hh _ hf) u (hh u hu) (Z (I.from' back) j)).continuousAt.continuousWithinAt
  exact ⟨hK.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _),
    hK.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _)⟩

set_option maxHeartbeats 600000 in
/-- The physical step deviation equals the exact centred physical
impulse. This is independent of the list and of any sampling event. -/
theorem pointwise_dev_identity {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (back : Bool) (i : Fin N) :
    I.dev E Z back (I.to' back) i =
      impulseVec I.h (I.from' back) (I.to' back)
      (fun u=>(∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-
                      ChaosF.E E.f u (I.ref E Z back u i).1) := by
  have hst : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by cases back <;> simp [Step.from',Step.to',uIcc_comm I.b I.a,uIcc_of_le hI.order]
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
  have hx : ∀ u∈uIcc (I.from' back) (I.to' back),HasDerivAt X (V u) u := by rw [hst]; exact hdX
  have hv : ∀ u∈uIcc (I.from' back) (I.to' back),HasDerivAt V (F u) u := by rw [hst]; exact hdV
  have hf : ContinuousOn F (uIcc (I.from' back) (I.to' back)) := by rw [hst]; exact hFi
  have he := pointwise_duhamel (I.from' back) (I.to' back) I.h hh X V F hx hv hf hX0 hV0
  exact he
end ChaosF.Proofs
