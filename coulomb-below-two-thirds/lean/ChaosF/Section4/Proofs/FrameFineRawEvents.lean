module
public import ChaosF.Section4.Proofs.FrameFineLocalCerts
public import ChaosF.Section4.Proofs.FrameFineLocalRestart

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6
set_option backward.isDefEq.respectTransparency false

/-- All reference events, on the same actual run, with a common
weakened exponent. These are just the conclusions of the frozen
restart/marker/current nodes. -/
structure FrameFineRawEvents {N : ℕ} (R : Run N) (E : Env) (Kt KR : Pos→Pos) (P : Prof)
    (A : ℝ) (m₀ : ℕ) (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N))
    (Λo Λi Λcur d : ℝ) : Prop where
  markers : ∀ j<nSteps (innerLen E.T N) te,
    let jo := j/nInner E.T N
    let F := frameFinePred E Kt KR P E.T N te (jo/nAvg E.T N)
    FrameFineOuterMarkerAt F P A m₀ (startOf (outerLen E.T N) jo) (endOf (outerLen E.T N) te jo) d
      (Z (startOf (outerLen E.T N) jo)) ∧
    FrameFineInnerMarkerAt F A m₀ (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j)
      (endOf (outerLen E.T N) te jo) d (frameFinePrevMark E.T N j) (Z (startOf (innerLen E.T N) j)) ∧
    FrameFineInitialAt F A m₀ d (Z F.α)
  outer : ∀ jo<nSteps (outerLen E.T N) te,
    let F := frameFinePred E Kt KR P E.T N te (jo/nAvg E.T N)
    let a := startOf (outerLen E.T N) jo
    let b := endOf (outerLen E.T N) te jo
    |frameFinePi F A m₀ a (Z a) (outMark P N b) (Icc b F.θ)-
      frameFinePi F A m₀ b (Z b) (outMark P N b) (Icc b F.θ)|≤
      Λo*(R.outerP E Z te jo*sStar2 E N)+(N:ℝ)^(-d)*(likelihoodScale N*sch1 N)
  inner : ∀ j<nSteps (innerLen E.T N) te,
    let I := R.inner E Z te j
    let F := frameFinePred E Kt KR P E.T N te (j/nInner E.T N/nAvg E.T N)
    let T' := endOf (outerLen E.T N) te (j/nInner E.T N)
    |frameFinePi F A m₀ I.a (Z I.a) (inMark I.a I.b) (Icc I.b T')-
      frameFinePi F A m₀ I.b (Z I.b) (inMark I.a I.b) (Icc I.b T')|≤
      Λi*(I.P*sStar2 E N)+(N:ℝ)^(-d)*(likelihoodScale N*scH N)
  current : ∀ j<nSteps (innerLen E.T N) te,
    let I := R.inner E Z te j
    let F := frameFinePred E Kt KR P E.T N te (j/nInner E.T N/nAvg E.T N)
    |frameFinePi F A m₀ I.a (Z I.a) (fun _=>0) (Icc I.a I.b)-
      frameFineWorkAt R E Kt Z te S j|≤
      Λcur*(I.P*sStar2 E N)+(N:ℝ)^(-d)*(likelihoodScale N*scH N)

set_option maxHeartbeats 700000 in
/-- From raw bounds to a common error for each local restart, with
the initial marker paid once per averaging interval. -/
theorem frame_fine_cert_from_events {N : ℕ} (R : Run N) (E : Env) (Kt KR : Pos→Pos) (P : Prof) (Bs : ℕ→ℝ)
    (A : ℝ) (m₀ : ℕ) (Z : ℝ→Config N) (te : ℝ) (S : ℕ→Finset (Fin N))
    (Λo Λi Λcur Λ d c : ℝ)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hN : 2≤N) (hte : te∈Icc 0 E.T)
    (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt) (hKR : IsTrunc Bs (scRf N) KR)
    (hni : 1≤nInner E.T N) (hna : 1≤nAvg E.T N)
    (hI : innerLen E.T N∈Icc (scH N/2) (scH N)) (hO : outerLen E.T N∈Icc (sch1 N/2) (sch1 N))
    (hA : avgLen E.T N∈Icc (scTau N/2) (scTau N))
    (hpart : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N)
    (hΛo : Λo≤Λ) (hΛi : Λi+Λcur≤Λ) (hpow : 4*(N:ℝ)^(-d)≤(N:ℝ)^(-c))
    (hAdd : ∀ (F : Pred) (s : ℝ),F.Setup s P Bs E.T pad Cf cf N→∀ (Z : Config N) (Em : ℝ→ℝ),
      ∀ x y z : ℝ,s≤x→x≤y→y≤z→z≤F.θ→
        frameFinePi F A m₀ s Z Em (Icc x z)=frameFinePi F A m₀ s Z Em (Icc x y)+frameFinePi F A m₀ s Z Em (Icc y z))
    (hEvents : FrameFineRawEvents R E Kt KR P A m₀ Z te S Λo Λi Λcur d) :
    FrameFineLocalCerts R E Kt KR P A m₀ Z te S Λ c := by
  have hl : 0< innerLen E.T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hI.1
  have hOpos : 0<outerLen E.T N := (by unfold sch1 powScale; positivity : 0<sch1 N/2).trans_le hO.1
  have hni' : 0<nInner E.T N := by omega
  have hna' : 0<nAvg E.T N := by omega
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hss : 0≤sStar2 E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hpP (j : ℕ) : 0≤(R.inner E Z te j).P := by
    have h : (R.inner E Z te j).P=likelihoodScale N+((R.inner E Z te j).touched Z).card := rfl
    rw [h]; positivity
  have hpO (j : ℕ) : 0≤R.outerP E Z te j := by
    unfold Run.outerP
    exact add_nonneg (by unfold likelihoodScale sch1 scH powScale; positivity) (sum_nonneg fun i _=>hpP i)
  have hpow₂ (X : ℝ) (hX : 0≤X) : 2*((N:ℝ)^(-d)*X)≤(N:ℝ)^(-c)*X := by
    have h := mul_le_mul_of_nonneg_right hpow hX
    nlinarith [mul_nonneg (show 0≤(N:ℝ)^(-d) by positivity) hX]
  have hpow₃ (X : ℝ) (hX : 0≤X) : 3*((N:ℝ)^(-d)*X)≤(N:ℝ)^(-c)*X := by
    have h := mul_le_mul_of_nonneg_right hpow hX
    nlinarith [mul_nonneg (show 0≤(N:ℝ)^(-d) by positivity) hX]
  have hpow₄ (X : ℝ) (hX : 0≤X) : 4*((N:ℝ)^(-d)*X)≤(N:ℝ)^(-c)*X := by
    calc
      _ = (4*(N:ℝ)^(-d))*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hX
  have hfirst (jo : ℕ) (hjo : jo<nSteps (outerLen E.T N) te) :
      jo*nInner E.T N<nSteps (innerLen E.T N) te :=
    frame_fine_first_index _ _ te _ hl hni' hpart jo hjo
  have hQuot (jo : ℕ) : jo*nInner E.T N/nInner E.T N=jo := Nat.mul_div_cancel _ hni'
  refine ⟨?_,?_,?_⟩
  · intro g hg F
    let jo := g*nAvg E.T N
    have hjo : jo<nSteps (outerLen E.T N) te := frame_fine_first_index _ _ te _ hOpos hna' rfl g hg
    let j := jo*nInner E.T N
    have hj : j<nSteps (innerLen E.T N) te := hfirst jo hjo
    have hjq : j/nInner E.T N=jo := hQuot jo
    have hjoq : jo/nAvg E.T N=g := Nat.mul_div_cancel _ hna'
    have hα : startOf (outerLen E.T N) jo=F.α := by unfold jo F frameFinePred startOf avgLen; push_cast; ring
    have hMarks := hEvents.markers j hj
    simp only [hjq,hjoq,hα] at hMarks
    have hm₁ := hMarks.1.2.2
    have hm₂ := hMarks.2.2
    have hb := abs_add_le
      (frameFinePi F A m₀ F.α (Z F.α) (outMark P N F.α) (Icc F.α F.θ)-frameFinePi F A m₀ F.α (Z F.α) (fun _=>0) (Icc F.α F.θ))
      (frameFinePi F A m₀ F.α (Z F.α) (fun _=>0) (Icc F.α F.θ))
    rw [sub_add_cancel] at hb
    refine (hb.trans (add_le_add hm₁ hm₂)).trans ?_
    have h := hpow₂ (likelihoodScale N*scTau N) (by unfold likelihoodScale scTau powScale; positivity)
    linarith only [h]
  · intro jo hjo F a b
    obtain ⟨hs,_,_,hab,hlen,hb⟩ := frame_fine_outer_geom E Kt KR P Bs E.T pad Cf cf te hE rfl hN hte hKt hKR hna hO hA jo hjo
    have hSplit := hAdd F a hs (Z a) (outMark P N a) a b F.θ le_rfl hab hb le_rfl
    let j := jo*nInner E.T N
    have hj : j<nSteps (innerLen E.T N) te := hfirst jo hjo
    have hjq : j/nInner E.T N=jo := hQuot jo
    have hmarks := (hEvents.markers j hj).1
    simp only [hjq] at hmarks
    have hrestart := hEvents.outer jo hjo
    have h := frame_fine_outer_local F P A m₀ a b (Z a) (Z b) _ _ hSplit hmarks.2.1 hmarks.1 hrestart
    refine h.trans (add_le_add ?_ (hpow₃ _ (by unfold likelihoodScale sch1 powScale; positivity)))
    exact (mul_le_mul_of_nonneg_right hΛo (mul_nonneg (hpO jo) hss)).trans_eq (by ring)
  · intro j hj F I T'
    obtain ⟨_,hs,_,_,_,hb,_,hT',_,_⟩ :=
      frame_fine_inner_geom E Kt KR P Bs E.T pad Cf cf te hE rfl hN hte hKt hKR hni hna hI hO hA hpart j hj
    have hSplit := hAdd F I.a hs (Z I.a) (frameFinePrevMark E.T N j) I.a I.b T' le_rfl hb.1 hT'.1 hT'.2
    have hmarks := (hEvents.markers j hj).2.1
    have hcur := hEvents.current j hj
    have hrestart := hEvents.inner j hj
    have h := frame_fine_inner_local F A m₀ I.a I.b T' (Z I.a) (Z I.b) (frameFinePrevMark E.T N j)
      (frameFineWorkAt R E Kt Z te S j) _ _ _ hSplit hmarks.2 hmarks.1 hcur hrestart
    refine h.trans (add_le_add ?_ (hpow₄ _ (by unfold likelihoodScale scH powScale; positivity)))
    have h' := mul_le_mul_of_nonneg_right hΛi (mul_nonneg (hpP j) hss)
    nlinarith only [h']
end ChaosF.Proofs
