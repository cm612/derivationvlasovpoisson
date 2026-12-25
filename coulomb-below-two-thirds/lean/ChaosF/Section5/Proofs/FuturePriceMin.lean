module
public import ChaosF.Section5.Proofs.FutureJointSameHit
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S3

/-- The frozen price radius is attained at an actual time; its lower
bound by the physical core is preserved. -/
theorem future_price_min {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T) (back : Bool) (x y : Phase) :
    0<I.pr E back x y ∧ ∃ t∈Icc I.a I.b,
      I.pr E back x y=max (E.ε N) ‖(I.path E back t x).1-(I.path E back t y).1‖ := by
  have hp := hE.data.pad_pos
  have hwin (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hu.1],by linarith [hI.stop,hu.2]⟩
  have hfrom : I.from' back∈Icc I.a I.b := by
    cases back <;> simp [Step.from',hI.order]
  let R := fun u : ℝ=>max (E.ε N) ‖(I.path E back u x).1-(I.path E back u y).1‖
  have hx (z : Phase) : ContinuousOn (fun u=>I.path E back u z) (Icc I.a I.b) := by
    exact hE.flow.joint_continuous.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun u hu=>⟨hwin u hu,hwin (I.from' back) hfrom,mem_univ z⟩)
  have hRc : ContinuousOn R (Icc I.a I.b) := continuous_const.continuousOn.sup ((hx x).fst.sub (hx y).fst).norm
  obtain ⟨t,ht,htmin⟩ := isCompact_Icc.exists_isMinOn ⟨I.a,le_rfl,hI.order⟩ hRc
  have hleast : IsLeast (R '' Icc I.a I.b) (R t) :=
    ⟨⟨t,ht,rfl⟩,fun z hz=>by obtain ⟨s,hs,rfl⟩:=hz; exact htmin hs⟩
  have heq : I.pr E back x y=R t := hleast.csInf_eq
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; apply Real.rpow_pos_of_pos; exact_mod_cast (show 0<N by omega)
  exact ⟨by rw [heq]; exact hε.trans_le (le_max_left _ _),t,ht,heq⟩

/-- Reference price at the end b: the minimizing encounter of the
actual past reference path, with a controlled exact velocity. -/
theorem future_price_hit {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hsmall₁ : Cf*I.h≤1/16) (hsmall₂ : Cf*I.h^2≤1/16)
    (back : Bool) (x y : Phase) :
    let r := I.pr E back x y
    let u := I.pu E back x y
    let x' := I.path E back I.b x
    let y' := I.path E back I.b y
    0<r ∧ 0<u ∧ r≤I.h*u ∧ ∃ a∈Icc 0 I.h,
      ‖(ref E.φ I.b (-a) x').1-(ref E.φ I.b (-a) y').1‖≤r ∧
      ‖(ref E.φ I.b (-a) x').2-(ref E.φ I.b (-a) y').2‖≤2*u := by
  let r := I.pr E back x y
  let u := I.pu E back x y
  let x' := I.path E back I.b x
  let y' := I.path E back I.b y
  obtain ⟨hr,t,ht,heq⟩ := future_price_min hE hN I hI back x y
  have hu : 0<u := (div_pos hr hh).trans_le (le_max_right _ _)
  have hru : r≤I.h*u := by
    unfold u Step.pu
    have h := (div_le_iff₀ hh).mp (show I.pr E back x y/I.h≤max ‖x.2-y.2‖ (I.pr E back x y/I.h) by exact le_max_right _ _)
    simpa [r,mul_comm] using h
  have hru' : r≤u := hru.trans (mul_le_of_le_one_left hu.le hh1)
  have hX : ‖(I.path E back t x).1-(I.path E back t y).1‖≤r := by rw [show r=_ from heq]; exact le_max_right _ _
  have hp := hE.data.pad_pos
  have hwin (s : ℝ) (hs : s∈Icc I.a I.b) : s∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hs.1],by linarith [hI.stop,hs.2]⟩
  have hfrom : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  let X := fun s=> (I.path E back s x).1-(I.path E back s y).1
  let V := fun s=> (I.path E back s x).2-(I.path E back s y).2
  let F := fun s=>RepulsiveChaos.E E.f s (I.path E back s x).1-RepulsiveChaos.E E.f s (I.path E back s y).1
  have hXd (s : ℝ) (hs : s∈Icc I.a I.b) : HasDerivAt X (V s) s :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (hE.flow.deriv (I.from' back) (hwin _ hfrom) s (hwin s hs) x)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (hE.flow.deriv (I.from' back) (hwin _ hfrom) s (hwin s hs) y))
  have hVd (s : ℝ) (hs : s∈Icc I.a I.b) : HasDerivAt V (F s) s :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (hE.flow.deriv (I.from' back) (hwin _ hfrom) s (hwin s hs) x)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (hE.flow.deriv (I.from' back) (hwin _ hfrom) s (hwin s hs) y))
  have hFb (s : ℝ) (hs : s∈Icc I.a I.b) : ‖F s‖≤Cf*‖X s‖ := sp_E_lip E.T pad Cf cf E.f hE.data s (hwin s hs) _ _
  have hV0 : V (I.from' back)=x.2-y.2 := by unfold V Step.path; rw [hE.flow.self _ (hwin _ hfrom) x,hE.flow.self _ (hwin _ hfrom) y]
  have hvel0 : ‖V (I.from' back)‖≤u := by rw [hV0]; exact le_max_left _ _
  have hsm₁ : Cf*(I.b-I.a)≤1/16 := (mul_le_mul_of_nonneg_left hI.length hE.data.C_pos.le).trans hsmall₁
  have hsm₂ : Cf*(I.b-I.a)^2≤1/16 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hI.order) hI.length 2) hE.data.C_pos.le).trans hsmall₂
  have hstab := future_matrix_speed (X:=X) (V:=V) (F:=F) (a:=I.a) (b:=I.b) (o:=I.from' back) (t:=t)
    Cf r u hfrom ht hE.data.C_pos.le hsm₁ hsm₂ hr.le hu hru' hXd hVd hFb hX hvel0
  have hv : ‖V t‖≤2*u := by linarith [hstab t ht,norm_sub_norm_le (V t) (V (I.from' back))]
  let a := I.b-t
  have ha : a∈Icc 0 I.h := ⟨by unfold a; linarith [ht.2],by unfold a; linarith [ht.1,hI.length]⟩
  have htb : I.b+(-a)=t := by unfold a; ring
  have hcomp (z : Phase) : ref E.φ I.b (-a) (I.path E back I.b z)=I.path E back t z := by
    unfold ref Step.path
    rw [htb,hE.flow.comp t (hwin t ht) I.b (hwin I.b ⟨hI.order,le_rfl⟩) (I.from' back) (hwin _ hfrom) z]
  refine ⟨hr,hu,hru,a,ha,?_,?_⟩
  · simpa only [x',y',hcomp] using hX
  · simpa only [V,x',y',hcomp] using hv
end ChaosF.Proofs
