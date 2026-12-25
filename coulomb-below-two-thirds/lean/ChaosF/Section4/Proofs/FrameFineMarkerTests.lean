module
public import ChaosF.Section4.Proofs.FrameFinePredGeometry
public import ChaosF.Section4.Proofs.FrameFineGrid
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6
set_option backward.isDefEq.respectTransparency false

def FrameFineOuterMarkerAt {N : ℕ} (F : Pred) (P : Prof) (A : ℝ) (m : ℕ) (a b c : ℝ) (Z : Config N) : Prop :=
  let Pj := frameFinePi F A m a Z
  |Pj (outMark P N a) (Icc b F.θ)-Pj (outMark P N b) (Icc b F.θ)|≤(N:ℝ)^(-c)*(likelihoodScale N*sch1 N) ∧
  |Pj (outMark P N a) (Icc a b)-Pj (fun _=>0) (Icc a b)|≤(N:ℝ)^(-c)*(likelihoodScale N*sch1 N) ∧
  |Pj (outMark P N a) (Icc a F.θ)-Pj (fun _=>0) (Icc a F.θ)|≤(N:ℝ)^(-c)*(likelihoodScale N*scTau N)

def FrameFineInnerMarkerAt {N : ℕ} (F : Pred) (A : ℝ) (m : ℕ) (a b T' c : ℝ) (Em : ℝ→ℝ) (Z : Config N) : Prop :=
  let Pj := frameFinePi F A m a Z
  |Pj Em (Icc b T')-Pj (inMark a b) (Icc b T')|≤(N:ℝ)^(-c)*(likelihoodScale N*scH N) ∧
  |Pj Em (Icc a b)-Pj (fun _=>0) (Icc a b)|≤(N:ℝ)^(-c)*(likelihoodScale N*scH N)

def FrameFineInitialAt {N : ℕ} (F : Pred) (A : ℝ) (m : ℕ) (c : ℝ) (Z : Config N) : Prop :=
  |frameFinePi F A m F.α Z (fun _=>0) (Icc F.α F.θ)|≤(N:ℝ)^(-c)*(likelihoodScale N*scTau N)

set_option maxHeartbeats 700000 in
/-- Lift the exact three reference tests on the fixed averaging
interval. Every outer step and every nonempty averaging group has a
first inner step; a single canonical inner catalogue covers them. -/
theorem frame_fine_marker_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hT : 0<T)
    (hOut : FrameFineMarkerOuterInput) (hInner : FrameFineMarkerInnerInput) (hInitial : FrameFineInitialInput) :
    ∃ A₀ : ℝ,20≤A₀ ∧ ∀ A≥A₀,∃ m₀ : ℕ,∀ m≥m₀,∀ a : ℝ,0<a →
      ∃ co ci cp : ℝ,0<co ∧ 0<ci ∧ 0<cp ∧ ∃ n₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥n₀,2≤N→
        ∀ Kt KR : Pos→Pos,IsSmoothed Bs (E.K N) (scRho N) Kt→IsTrunc Bs (scRf N) KR→
        Tested (N:=N) E a 18 (fun Z te=>∀ j<nSteps (innerLen T N) te,
          let jo := j/nInner T N
          let F := frameFinePred E Kt KR P T N te (jo/nAvg T N)
          FrameFineOuterMarkerAt F P A m (startOf (outerLen T N) jo) (endOf (outerLen T N) te jo) co
            (Z (startOf (outerLen T N) jo)) ∧
          FrameFineInnerMarkerAt F A m (startOf (innerLen T N) j) (endOf (innerLen T N) te j)
            (endOf (outerLen T N) te jo) ci (frameFinePrevMark T N j) (Z (startOf (innerLen T N) j)) ∧
          FrameFineInitialAt F A m cp (Z F.α)) := by
  obtain ⟨Ao,hAo,ho⟩ := hOut P hP Bs T pad Cf cf
  obtain ⟨Ai,hAi,hi⟩ := hInner P hP Bs T pad Cf cf
  refine ⟨max Ao Ai,hAo.trans (le_max_left _ _),?_⟩
  intro A hA
  have hAo' : Ao≤A := (le_max_left _ _).trans hA
  have hAi' : Ai≤A := (le_max_right _ _).trans hA
  obtain ⟨mo,ho'⟩ := ho A hAo'
  obtain ⟨mi,hi'⟩ := hi A hAi'
  obtain ⟨mp,hp'⟩ := hInitial P hP Bs T pad Cf cf A (hAo.trans hAo')
  refine ⟨max mo (max mi mp),?_⟩
  intro m hm a ha
  obtain ⟨co,hco,no,hOtest⟩ := ho' m (by omega) (a+2+1) (by linarith)
  obtain ⟨ci,hci,ni,hItest⟩ := hi' m (by omega) (a+2+1) (by linarith)
  obtain ⟨cp,hcp,np,hPtest⟩ := hp' m (by omega) (a+2+1) (by linarith)
  obtain ⟨ng,hgrid⟩ := frame_fine_grid_lift T (a+2) hT
  obtain ⟨nl,hpart⟩ := partition_lengths_proof T hT
  refine ⟨co,ci,cp,hco,hci,hcp,no+ni+np+ng+nl,?_⟩
  intro E hE hET N hN h2 Kt KR hKt hKR
  obtain ⟨hno,hni,hna,hB,hO,hI,hA,hp₁,hp₂⟩ := hpart N (by omega)
  let F := fun te j=>frameFinePred E Kt KR P T N te (j/nInner T N/nAvg T N)
  let oa := fun (_te : ℝ) j=>startOf (outerLen T N) (j/nInner T N)
  let ob := fun te j=>endOf (outerLen T N) te (j/nInner T N)
  let ia := fun (_te : ℝ) j=>startOf (innerLen T N) j
  let ib := fun te j=>endOf (innerLen T N) te j
  let α := fun te j=>(F te j).α
  have hOuter (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j<nSteps (innerLen T N) te) :=
    frame_fine_inner_geom E Kt KR P Bs T pad Cf cf te hE hET h2 hte hKt hKR hni hna hI hO hA hp₂ j hj
  have hjo (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
      j/nInner T N<nSteps (outerLen T N) te := (hOuter te hte j hj).1
  have hGeom (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j<nSteps (innerLen T N) te) :=
    frame_fine_outer_geom E Kt KR P Bs T pad Cf cf te hE hET h2 hte hKt hKR hna hO hA (j/nInner T N) (hjo te hte j hj)
  have hoGrid := hgrid E hET N (by omega) h2 hI.1 oa
    (fun te j Z=>FrameFineOuterMarkerAt (F te j) P A m (oa te j) (ob te j) co Z) (by
      intro te hte j hj
      obtain ⟨hs,_,_,hab,hlen,hb⟩ := hGeom te hte j hj
      have ht : (F te j).θ≤te := by unfold F frameFinePred endOf; exact min_le_right _ _
      refine ⟨⟨hs.ok.start.trans hs.mem.1,hs.mem.2.trans ht⟩,?_⟩
      exact hOtest (F te j) N (oa te j) (by omega) hs (ob te j) ⟨hab,hb⟩ hlen)
  have hiGrid := hgrid E hET N (by omega) h2 hI.1 ia
    (fun te j Z=>FrameFineInnerMarkerAt (F te j) A m (ia te j) (ib te j) (ob te j) ci (frameFinePrevMark T N j) Z) (by
      intro te hte j hj
      obtain ⟨_,hs,_,hap,hdap,hb,hlen,hT',hlenT,hEm⟩ := hOuter te hte j hj
      have ht : (F te j).θ≤te := by unfold F frameFinePred endOf; exact min_le_right _ _
      refine ⟨⟨hs.ok.start.trans hs.mem.1,hs.mem.2.trans ht⟩,?_⟩
      exact hItest (F te j) N (ia te j) (by omega) hs (frameFinePrevTime T N j) hap hdap (ib te j) hb hlen
        (ob te j) hT' hlenT (frameFinePrevMark T N j) hEm)
  have hpGrid := hgrid E hET N (by omega) h2 hI.1 α
    (fun te j Z=>FrameFineInitialAt (F te j) A m cp Z) (by
      intro te hte j hj
      obtain ⟨_,_,hs,_,_,_⟩ := hGeom te hte j hj
      have ht : (F te j).θ≤te := by unfold F frameFinePred endOf; exact min_le_right _ _
      refine ⟨⟨hs.ok.start,hs.ok.order.trans ht⟩,?_⟩
      exact ⟨_,hPtest (F te j) N (α te j) (by omega) hs (α te j) (F te j).θ le_rfl hs.ok.order le_rfl,fun _ h=>h⟩)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have h₁ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith) hoGrid hiGrid hp
  have h₂ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith) hpGrid hpGrid hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith) h₁ h₂ hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass j hj
  obtain ⟨⟨hto,hti⟩,⟨htp,_⟩⟩ := hAll te hte Z hZ hPass
  exact ⟨hto j hj,hti j hj,htp j hj⟩
end ChaosF.Proofs
