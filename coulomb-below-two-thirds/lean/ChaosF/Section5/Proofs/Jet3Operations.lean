module
public import ChaosF.Section5.Proofs.ParametricJets

@[expose] public section
namespace ChaosF.Proofs

section
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Spatial C³ with continuous jets in time, without time differentiation. -/
structure Jet3 (F : ℝ → X → Y) : Prop where
  first : Jet2 F
  deriv : Jet2 (fun t=>fderiv ℝ (F t))

lemma Jet1.retime {F : ℝ → X → Y} (h : Jet1 F) (a : ℝ → ℝ) (ha : Continuous a) :
    Jet1 (fun t=>F (a t)) :=
  ⟨h.joint.comp ((ha.comp continuous_fst).prodMk continuous_snd),fun t=>h.diff (a t),
    h.derivative.comp ((ha.comp continuous_fst).prodMk continuous_snd)⟩

lemma Jet2.retime {F : ℝ → X → Y} (h : Jet2 F) (a : ℝ → ℝ) (ha : Continuous a) :
    Jet2 (fun t=>F (a t)) := ⟨h.first.retime a ha,h.second.retime a ha⟩

lemma Jet3.retime {F : ℝ → X → Y} (h : Jet3 F) (a : ℝ → ℝ) (ha : Continuous a) :
    Jet3 (fun t=>F (a t)) := ⟨h.first.retime a ha,h.deriv.retime a ha⟩

lemma Jet3.contDiff {F : ℝ → X → Y} (h : Jet3 F) (t : ℝ) : ContDiff ℝ 3 (F t) := by
  rw [show (3:WithTop ℕ∞)=2+1 by norm_num,contDiff_succ_iff_fderiv]
  exact ⟨h.first.first.diff t,by simp,h.deriv.contDiff t⟩

lemma Jet3.constParam {g : X → Y} (hg : ContDiff ℝ 3 g) : Jet3 (fun _=>g) :=
  ⟨Jet2.constParam (hg.of_le (by norm_num)),Jet2.constParam (hg.fderiv_right (m:=2) (by norm_num))⟩

lemma Jet3.add {F G : ℝ → X → Y} (hF : Jet3 F) (hG : Jet3 G) : Jet3 (fun t x=>F t x+G t x) := by
  refine ⟨hF.first.add hG.first,?_⟩
  have he : (fun t=>fderiv ℝ (fun x=>F t x+G t x)) =
      fun t x=>fderiv ℝ (F t) x+fderiv ℝ (G t) x := by
    funext t x
    exact fderiv_add (hF.first.first.diff t x) (hG.first.first.diff t x)
  rw [he]
  exact hF.deriv.add hG.deriv

lemma Jet3.pre {F : ℝ → X → Y} (hF : Jet3 F) (L : W →L[ℝ] X) : Jet3 (fun t x=>F t (L x)) := by
  refine ⟨hF.first.pre L,?_⟩
  have he : (fun t=>fderiv ℝ (fun x=>F t (L x))) =
      fun t x=>(fderiv ℝ (F t) (L x)).comp L := by
    funext t x
    exact ((hF.first.first.diff t (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [he]
  exact (hF.deriv.pre L).post ((ContinuousLinearMap.compL ℝ W X Y).flip L)

lemma Jet3.post {F : ℝ → X → Y} (hF : Jet3 F) (L : Y →L[ℝ] Z) : Jet3 (fun t x=>L (F t x)) := by
  refine ⟨hF.first.post L,?_⟩
  have he : (fun t=>fderiv ℝ (fun x=>L (F t x))) =
      fun t x=>L.comp (fderiv ℝ (F t) x) := by
    funext t x
    exact (L.hasFDerivAt.comp x (hF.first.first.diff t x).hasFDerivAt).fderiv
  rw [he]
  exact hF.deriv.post (ContinuousLinearMap.compL ℝ X Y Z L)

lemma Jet3.prod {F : ℝ → X → Y} {G : ℝ → X → Z} (hF : Jet3 F) (hG : Jet3 G) :
    Jet3 (fun t x=>(F t x,G t x)) := by
  convert (hF.post (ContinuousLinearMap.inl ℝ Y Z)).add (hG.post (ContinuousLinearMap.inr ℝ Y Z)) using 1
  funext t x
  simp

end
end ChaosF.Proofs
