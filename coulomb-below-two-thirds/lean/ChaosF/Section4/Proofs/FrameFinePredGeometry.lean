module
public import ChaosF.Section4.Proofs.FrameFineNodeInputs
public import ChaosF.Section4.Proofs.FrameFineGeometry
public import ChaosF.Section4.Proofs.FrameNearPartition

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6

theorem frame_fine_smoothed_mono {B B' : ℕ→ℝ} {K Kt : Pos→Pos} {ρ : ℝ}
    (hρ : 0≤ρ) (h : IsSmoothed B K ρ Kt) (hB : ∀ j,B j≤B' j) : IsSmoothed B' K ρ Kt :=
  ⟨h.smooth,h.radial,h.outside,fun j x=>(h.bounds j x).trans (mul_le_mul_of_nonneg_right (hB j) (by positivity)),h.moments⟩

theorem frame_fine_trunc_mono {B B' : ℕ→ℝ} {KR : Pos→Pos} {ρ : ℝ}
    (hρ : 0≤ρ) (h : IsTrunc B ρ KR) (hB : ∀ j,B j≤B' j) : IsTrunc B' ρ KR :=
  ⟨h.smooth,h.radial,h.outside,fun j x=>(h.bounds j x).trans (mul_le_mul_of_nonneg_right (hB j) (by positivity))⟩

noncomputable def frameFinePred (E : Env) (Kt KR : Pos→Pos) (P : Prof) (T : ℝ) (N : ℕ) (te : ℝ) (g : ℕ) : Pred :=
  ⟨E,Kt,KR,P,startOf (avgLen T N) g,endOf (avgLen T N) te g⟩

/-- The marker at an inner launch is zero at the start of the outer
interval and the indicator of the preceding inner step otherwise. -/
noncomputable def frameFinePrevTime (T : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  if j%nInner T N=0 then startOf (innerLen T N) j else startOf (innerLen T N) (j-1)

noncomputable def frameFinePrevMark (T : ℝ) (N : ℕ) (j : ℕ) : ℝ→ℝ :=
  if j%nInner T N=0 then fun _=>0 else inMark (frameFinePrevTime T N j) (startOf (innerLen T N) j)

/-- The geometry and the uniform setup on an outer interval. -/
theorem frame_fine_outer_geom {N : ℕ} (E : Env) (Kt KR : Pos→Pos) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf te : ℝ) (hE : E.Good pad Cf cf) (hET : E.T=T) (hN : 2≤N) (hte : te∈Icc 0 T)
    (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt) (hKR : IsTrunc Bs (scRf N) KR)
    (hna : 1≤nAvg T N) (hO : outerLen T N∈Icc (sch1 N/2) (sch1 N))
    (hA : avgLen T N∈Icc (scTau N/2) (scTau N))
    (j : ℕ) (hj : j<nSteps (outerLen T N) te) :
    let F := frameFinePred E Kt KR P T N te (j/nAvg T N)
    let a := startOf (outerLen T N) j
    let b := endOf (outerLen T N) te j
    F.Setup a P Bs T pad Cf cf N ∧ F.Setup b P Bs T pad Cf cf N ∧
      F.Setup F.α P Bs T pad Cf cf N ∧ a≤b ∧ b-a≤sch1 N ∧ b≤F.θ := by
  intro F a b
  have ho : 0<outerLen T N := (by unfold sch1 powScale; positivity : 0<sch1 N/2).trans_le hO.1
  have ha : 0<nAvg T N := by omega
  have heq : avgLen T N=(nAvg T N:ℝ)*outerLen T N := rfl
  have hg : j/nAvg T N<nSteps (avgLen T N) te := frame_fine_slot _ _ te _ ho heq ha j hj
  have hApos : 0<avgLen T N := by rw [heq]; positivity
  have hparent := frame_fine_interval (avgLen T N) te hApos hte.1 _ hg
  have hchild := frame_fine_interval (outerLen T N) te ho hte.1 j hj
  have hnest := frame_fine_nested (outerLen T N) (avgLen T N) te _ ho ha heq j
  have hFstart : 0 ≤ F.α := by simpa [F, frameFinePred, startOf] using hparent.1
  have hForder : F.α ≤ F.θ := by
    simpa [F, frameFinePred, startOf, endOf, Nat.cast_add, Nat.cast_one] using hparent.2.1
  have hFstop : F.θ ≤ E.T := by
    have h := hparent.2.2.1.trans (hte.2.trans_eq hET.symm)
    simpa [F, frameFinePred, endOf, Nat.cast_add, Nat.cast_one] using h
  have hFlength : F.θ-F.α ≤ scTau N := by
    have h := hparent.2.2.2.trans hA.2
    simpa [F, frameFinePred, startOf, endOf, Nat.cast_add, Nat.cast_one] using h
  have hOk : F.Ok N Bs := ⟨by simpa [F,frameFinePred] using hKt,by simpa [F,frameFinePred] using hKR,
    hFstart,hForder,by simpa [F,frameFinePred] using hFstop,hFlength⟩
  have hsetup (s : ℝ) (hs : s∈Icc F.α F.θ) : F.Setup s P Bs T pad Cf cf N := by
    exact ⟨by simpa [F,frameFinePred] using hE,by simpa [F,frameFinePred] using hET,rfl,hOk,hs,hN⟩
  have hab : a≤b := by simpa [a,b,startOf,endOf,Nat.cast_add,Nat.cast_one] using hchild.2.1
  have hαa : F.α≤a := by simpa [F,frameFinePred,a,startOf] using hnest.1
  have hbθ : b≤F.θ := by simpa [F,frameFinePred,b,endOf,Nat.cast_add,Nat.cast_one] using hnest.2
  have hlen : b-a≤sch1 N := by
    simpa [a,b,startOf,endOf,Nat.cast_add,Nat.cast_one] using hchild.2.2.2.trans hO.2
  exact ⟨hsetup a ⟨hαa,hab.trans hbθ⟩,hsetup b ⟨hαa.trans hab,hbθ⟩,
    hsetup F.α ⟨le_rfl,hOk.order⟩,hab,hlen,hbθ⟩

set_option maxHeartbeats 700000 in
/-- The inner interval has the same fixed predictor as its parent
outer interval. The preceding marker lies inside the same outer
interval and the endpoint T' is the parent's clipped right endpoint. -/
theorem frame_fine_inner_geom {N : ℕ} (E : Env) (Kt KR : Pos→Pos) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf te : ℝ) (hE : E.Good pad Cf cf) (hET : E.T=T) (hN : 2≤N) (hte : te∈Icc 0 T)
    (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt) (hKR : IsTrunc Bs (scRf N) KR)
    (hni : 1≤nInner T N) (hna : 1≤nAvg T N)
    (hI : innerLen T N∈Icc (scH N/2) (scH N))
    (hO : outerLen T N∈Icc (sch1 N/2) (sch1 N))
    (hA : avgLen T N∈Icc (scTau N/2) (scTau N))
    (hpart : outerLen T N=(nInner T N:ℝ)*innerLen T N)
    (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
    let jo := j/nInner T N
    let F := frameFinePred E Kt KR P T N te (jo/nAvg T N)
    let a := startOf (innerLen T N) j
    let b := endOf (innerLen T N) te j
    let T' := endOf (outerLen T N) te jo
    let ap := frameFinePrevTime T N j
    let Em := frameFinePrevMark T N j
    jo<nSteps (outerLen T N) te ∧ F.Setup a P Bs T pad Cf cf N ∧ F.Setup b P Bs T pad Cf cf N ∧
    ap∈Icc F.α a ∧ a-ap≤scH N ∧ b∈Icc a F.θ ∧ b-a≤scH N ∧ T'∈Icc b F.θ ∧ T'-a≤sch1 N ∧
    (Em=inMark ap a ∨ Em=fun _=>0) := by
  intro jo F a b T' ap Em
  have hi : 0< innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hI.1
  have hk : 0<nInner T N := by omega
  have hjo : jo<nSteps (outerLen T N) te := frame_fine_slot _ _ te _ hi hpart hk j hj
  obtain ⟨hsetupA,hsetupB,hsetupParent,habO,hlenO,hstop⟩ :=
    frame_fine_outer_geom E Kt KR P Bs T pad Cf cf te hE hET hN hte hKt hKR hna hO hA jo hjo
  have hchild := frame_fine_interval (innerLen T N) te hi hte.1 j hj
  have hnest := frame_fine_nested (innerLen T N) (outerLen T N) te _ hi hk hpart j
  have hnestA : startOf (outerLen T N) jo ≤ a := by
    simpa [jo,a,startOf] using hnest.1
  have hnestB : b ≤ T' := by
    simpa [jo,b,T',endOf,Nat.cast_add,Nat.cast_one] using hnest.2
  have hparentA : F.α ≤ startOf (outerLen T N) jo := by
    simpa [F] using hsetupA.mem.1
  have hparentB : T' ≤ F.θ := by
    simpa [F,T'] using hstop
  have hAstart : F.α≤a := hparentA.trans hnestA
  have hab : a≤b := by simpa [a,b,startOf,endOf,Nat.cast_add,Nat.cast_one] using hchild.2.1
  have hbθ : b≤F.θ := hnestB.trans hparentB
  have hsetup (s : ℝ) (hs : s∈Icc F.α F.θ) : F.Setup s P Bs T pad Cf cf N := by
    exact ⟨by simpa [F,frameFinePred] using hE,by simpa [F,frameFinePred] using hET,rfl,
      by simpa [F] using hsetupA.ok,hs,hN⟩
  have hlenO' : T'-startOf (outerLen T N) jo≤sch1 N := by simpa [T'] using hlenO
  have hlenT : T'-a≤sch1 N := by linarith [hnestA,hlenO']
  have hlen : b-a≤scH N := by
    simpa [a,b,startOf,endOf,Nat.cast_add,Nat.cast_one] using hchild.2.2.2.trans hI.2
  refine ⟨hjo,hsetup a ⟨hAstart,hab.trans hbθ⟩,hsetup b ⟨hAstart.trans hab,hbθ⟩,?_,?_,⟨hab,hbθ⟩,
    hlen,⟨hnestB,hparentB⟩,hlenT,?_⟩
  · by_cases hmod : j%nInner T N=0
    · have he : ap=a := if_pos hmod
      rw [he]; exact ⟨hAstart,le_rfl⟩
    · have hjpos : 0<j := Nat.pos_of_ne_zero (fun h0 => hmod (by rw [h0, Nat.zero_mod]))
      have hnat : jo*nInner T N≤j-1 := by
        have h := Nat.mod_add_div j (nInner T N)
        rw [Nat.mul_comm (nInner T N) (j/nInner T N)] at h
        unfold jo
        omega
      have hprev : startOf (outerLen T N) jo≤ap := by
        unfold ap frameFinePrevTime; rw [if_neg hmod,startOf,startOf,hpart,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hi.le
      have hprevA : ap≤a := by
        unfold ap frameFinePrevTime a; rw [if_neg hmod,startOf,startOf]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hi.le
      exact ⟨hparentA.trans hprev,hprevA⟩
  · by_cases hmod : j%nInner T N=0
    · rw [show ap=a from if_pos hmod,sub_self]
      unfold scH powScale; positivity
    · have hjpos : 0<j := Nat.pos_of_ne_zero (fun h0 => hmod (by rw [h0, Nat.zero_mod]))
      unfold ap frameFinePrevTime a
      rw [if_neg hmod,startOf,startOf,Nat.cast_sub (by omega : 1≤j),Nat.cast_one]
      have hh := hI.2
      nlinarith
  · by_cases hmod : j%nInner T N=0
    · exact Or.inr (if_pos hmod)
    · exact Or.inl (if_neg hmod)
end ChaosF.Proofs
