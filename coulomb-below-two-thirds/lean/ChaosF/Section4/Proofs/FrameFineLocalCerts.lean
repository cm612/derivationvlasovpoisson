module
public import ChaosF.Section4.Proofs.FrameFineRestartData
public import ChaosF.Section4.Proofs.FrameFinePredGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6
set_option backward.isDefEq.respectTransparency false

/-- The three genuine local equations from the five frozen restart
nodes and the initial product test. -/
structure FrameFineLocalCerts {N : ℕ} (R : Run N) (E : Env) (Kt KR : Pos→Pos) (P : Prof)
    (A : ℝ) (m₀ : ℕ) (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N)) (Λ c : ℝ) : Prop where
  initial : ∀ g<nSteps (avgLen E.T N) te,
    let F := frameFinePred E Kt KR P E.T N te g
    |frameFinePi F A m₀ F.α (Z F.α) (outMark P N F.α) (Icc F.α F.θ)|≤
      (N:ℝ)^(-c)*(likelihoodScale N*scTau N)
  outer : ∀ jo<nSteps (outerLen E.T N) te,
    let F := frameFinePred E Kt KR P E.T N te (jo/nAvg E.T N)
    let a := startOf (outerLen E.T N) jo
    let b := endOf (outerLen E.T N) te jo
    |frameFinePi F A m₀ a (Z a) (outMark P N a) (Icc a F.θ)-
      frameFinePi F A m₀ a (Z a) (fun _=>0) (Icc a b)-
      frameFinePi F A m₀ b (Z b) (outMark P N b) (Icc b F.θ)|≤
      Λ*R.outerP E Z te jo*sStar2 E N+(N:ℝ)^(-c)*(likelihoodScale N*sch1 N)
  inner : ∀ j<nSteps (innerLen E.T N) te,
    let F := frameFinePred E Kt KR P E.T N te (j/nInner E.T N/nAvg E.T N)
    let I := R.inner E Z te j
    let T' := endOf (outerLen E.T N) te (j/nInner E.T N)
    |frameFinePi F A m₀ I.a (Z I.a) (frameFinePrevMark E.T N j) (Icc I.a T')-
      frameFineWorkAt R E Kt Z te S j-
      frameFinePi F A m₀ I.b (Z I.b) (inMark I.a I.b) (Icc I.b T')|≤
      Λ*I.P*sStar2 E N+(N:ℝ)^(-c)*(likelihoodScale N*scH N)

theorem frame_fine_pi_singleton {N : ℕ} (F : Pred) (A : ℝ) (m : ℕ) (s t : ℝ)
    (Z : Config N) (Em : ℝ→ℝ) : frameFinePi F A m s Z Em (Icc t t)=0 := by
  simp [frameFinePi,Pred.Pi,Pred.work,Pred.workAt,Set.Icc_self]

set_option maxHeartbeats 700000 in
/-- The clipped outer and inner forecast arrays telescope exactly at
the common endpoints, and the current outer term is the initial
inner forecast, not a newly sampled predictor. -/
theorem frame_fine_local_to_restart {N : ℕ} (R : Run N) (E : Env) (Kt KR : Pos→Pos) (P : Prof)
    (A : ℝ) (m₀ : ℕ) (Z : ℝ→Config N) (te : ℝ) (hte : 0≤te) (S : ℕ→Finset (Fin N)) (Λ c : ℝ)
    (hni : 1≤nInner E.T N) (hna : 1≤nAvg E.T N)
    (hI : 0< innerLen E.T N) (hO : 0<outerLen E.T N)
    (hpart : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N)
    (hCert : FrameFineLocalCerts R E Kt KR P A m₀ Z te S Λ c) (g : ℕ) :
    Nonempty (FrameFineRestartData R E Kt Z te S g Λ c) := by
  let a := nAvg E.T N
  let b := nInner E.T N
  let n := nSteps (innerLen E.T N) te
  let m := nSteps (outerLen E.T N) te
  let p := min a (m-g*a)
  have ha : 0<a := by unfold a; omega
  have hb : 0<b := by unfold b; omega
  have havg : avgLen E.T N=(a:ℝ)*outerLen E.T N := rfl
  have hτ0 : 0≤(N:ℝ)^(-c)*(likelihoodScale N*scTau N) := by unfold likelihoodScale scTau powScale; positivity
  have hs0 : 0≤(N:ℝ)^(-c)*(likelihoodScale N*sch1 N) := by unfold likelihoodScale sch1 powScale; positivity
  by_cases hp : p=0
  · refine ⟨⟨fun _=>0,fun _=>0,fun _ _=>0,by rw [abs_zero]; exact hτ0,rfl,?_,?_,?_,?_⟩⟩ <;>
      intro j hj <;> change j<p at hj <;> omega
  have hp₁ : 0<p := Nat.pos_of_ne_zero hp
  have hjo (j : ℕ) (hj : j<p) : g*a+j<m ∧ (g*a+j)/a=g := frame_fine_local_index m a g ha j hj
  have hg : g<nSteps (avgLen E.T N) te := by
    have h := frame_fine_slot _ _ te a hO havg ha (g*a+0) (hjo 0 hp₁).1
    rwa [(hjo 0 hp₁).2] at h
  let F := frameFinePred E Kt KR P E.T N te g
  let tO := fun j=>frameNearEnd (outerLen E.T N) te (g*a+j)
  let tI := fun j i=>frameNearEnd (innerLen E.T N) te ((g*a+j)*b+i)
  let q := fun j=>min b (n-(g*a+j)*b)
  let eo := fun j=>outMark P N (tO j)
  let ei := fun j i=>if i=0 then (fun _=>0) else inMark (tI j (i-1)) (tI j i)
  let fo := fun j=>frameFinePi F A m₀ (tO j) (Z (tO j)) (eo j) (Icc (tO j) F.θ)
  let cu := fun j=>frameFinePi F A m₀ (tO j) (Z (tO j)) (fun _=>0) (Icc (tO j) (tO (j+1)))
  let fi := fun j i=>frameFinePi F A m₀ (tI j i) (Z (tI j i)) (ei j i) (Icc (tI j i) (tO (j+1)))
  have hclipO := (frame_near_endpoints hO hte).2.2.1
  have hclipI := (frame_near_endpoints hI hte).2.2.1
  have hOuterEnds (j : ℕ) (hj : j<p) : tO j=startOf (outerLen E.T N) (g*a+j) ∧
      tO (j+1)=endOf (outerLen E.T N) te (g*a+j) := by
    have h := hclipO (g*a+j) (hjo j hj).1
    exact ⟨h.1,by simpa [tO,Nat.add_assoc] using h.2⟩
  have hInnerIdx (j : ℕ) (i : ℕ) (hi : i<q j) :
      (g*a+j)*b+i<n ∧ ((g*a+j)*b+i)/b=g*a+j := frame_fine_local_index n b (g*a+j) hb i hi
  have hInnerEnds (j i : ℕ) (hi : i<q j) :
      tI j i=startOf (innerLen E.T N) ((g*a+j)*b+i) ∧
      tI j (i+1)=endOf (innerLen E.T N) te ((g*a+j)*b+i) := by
    have h := hclipI ((g*a+j)*b+i) (hInnerIdx j i hi).1
    exact ⟨h.1,by simpa [tI,Nat.add_assoc] using h.2⟩
  have hOstartEnd : tO 0=F.α ∧ tO p=F.θ := by
    have h := frame_fine_clipped_group (outerLen E.T N) (avgLen E.T N) te a g hO ha havg hg
    exact ⟨by simpa [tO,frameNearEnd,F,frameFinePred,startOf] using h.1,
      by simpa [tO,p,m,frameNearEnd,F,frameFinePred,endOf,nSteps] using h.2⟩
  have hIstartEnd (j : ℕ) (hj : j<p) : tI j 0=tO j ∧ tI j (q j)=tO (j+1) := by
    have h := frame_fine_clipped_group (innerLen E.T N) (outerLen E.T N) te b (g*a+j) hI hb hpart (hjo j hj).1
    rw [(hOuterEnds j hj).1,(hOuterEnds j hj).2]
    exact ⟨by simpa [tI,frameNearEnd,startOf] using h.1,
      by simpa [tI,q,n,nSteps,frameNearEnd,endOf] using h.2⟩
  refine ⟨⟨fo,cu,fi,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold fo eo; rw [hOstartEnd.1]
    exact hCert.initial g hg
  · unfold fo; rw [hOstartEnd.2]
    exact frame_fine_pi_singleton F A m₀ F.θ F.θ (Z F.θ) (eo p)
  · intro j hj
    have hj' : j<p := hj
    have h := hCert.outer (g*a+j) (hjo j hj').1
    have hdiv : (g*a+j)/nAvg E.T N=g := (hjo j hj').2
    simp only [hdiv] at h
    unfold fo cu eo
    rw [(hOuterEnds j hj').1,(hOuterEnds j hj').2]
    exact h
  · intro j hj
    have hj' : j<p := hj
    have he : cu j=fi j 0 := by
      unfold cu fi ei
      rw [if_pos rfl,(hIstartEnd j hj').1]
    rw [he,sub_self,abs_zero]
    exact hs0
  · intro j hj
    have hj' : j<p := hj
    change fi j (q j)=0
    unfold fi
    rw [(hIstartEnd j hj').2]
    exact frame_fine_pi_singleton F A m₀ (tO (j+1)) (tO (j+1)) (Z (tO (j+1))) (ei j (q j))
  · intro j hj i hi
    have hj' : j<p := hj
    have hi' : i<q j := hi
    let k := (g*a+j)*b+i
    have hk := hInnerIdx j i hi'
    have hkdiv : k/b=g*a+j := hk.2
    have hmod : k%b=i := by
      show ((g*a+j)*b+i)%b=i
      rw [Nat.add_comm,Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi' (min_le_left _ _))
    have hPrev : ei j i=frameFinePrevMark E.T N k := by
      by_cases hz : i=0
      · unfold ei frameFinePrevMark; rw [hz,if_pos rfl]
        have hm : k%nInner E.T N=0 := by change k%b=0; rw [hmod,hz]
        rw [if_pos hm]
      · have hprev : (g*a+j)*b+(i-1)<n := by unfold k at hk; omega
        have hEq : (g*a+j)*b+(i-1)=k-1 := by unfold k; omega
        have htime : tI j (i-1)=startOf (innerLen E.T N) (k-1) := by
          unfold tI; rw [hEq]; exact (hclipI (k-1) (by omega : k-1<n)).1
        unfold ei frameFinePrevMark frameFinePrevTime
        have hm : k%nInner E.T N≠0 := by change k%b≠0; rw [hmod]; exact hz
        rw [if_neg hz,if_neg hm,if_neg hm,htime,(hInnerEnds j i hi').1]
    have hnext : ei j (i+1)=inMark (tI j i) (tI j (i+1)) := by unfold ei; rw [if_neg (by omega : i+1≠0),Nat.add_sub_cancel]
    have h := hCert.inner k hk.1
    have hg' : k/nInner E.T N/nAvg E.T N=g := by change k/b/a=g; rw [hkdiv,(hjo j hj').2]
    have ht' : tO (j+1)=endOf (outerLen E.T N) te (k/nInner E.T N) := by
      rw [show k/nInner E.T N=g*a+j from hkdiv]; exact (hOuterEnds j hj').2
    unfold fi
    rw [hPrev,hnext,(hInnerEnds j i hi').1,(hInnerEnds j i hi').2,ht']
    simpa only [hg',F,Run.inner,Run.bare] using h

end ChaosF.Proofs
