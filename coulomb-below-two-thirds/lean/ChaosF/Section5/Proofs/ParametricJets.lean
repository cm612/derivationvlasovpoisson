module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Continuous spatial jets for merely continuous time-dependent fields.
The operations keep the parameter undifferentiated. -/

@[expose] public section
namespace ChaosF.Proofs

section
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Jet1 (F : ℝ → X → Y) : Prop where
  joint : Continuous (Function.uncurry F)
  diff : ∀ t, Differentiable ℝ (F t)
  derivative : Continuous (fun p : ℝ×X => fderiv ℝ (F p.1) p.2)

structure Jet2 (F : ℝ → X → Y) : Prop where
  first : Jet1 F
  second : Jet1 (fun t => fderiv ℝ (F t))

lemma Jet1.contDiff {F : ℝ → X → Y} (h : Jet1 F) (t : ℝ) : ContDiff ℝ 1 (F t) := by
  rw [contDiff_one_iff_fderiv]
  exact ⟨h.diff t,h.derivative.comp (continuous_const.prodMk continuous_id)⟩

lemma Jet2.contDiff {F : ℝ → X → Y} (h : Jet2 F) (t : ℝ) : ContDiff ℝ 2 (F t) := by
  rw [show (2:WithTop ℕ∞)=1+1 by norm_num,contDiff_succ_iff_fderiv]
  exact ⟨h.first.diff t,by simp,h.second.contDiff t⟩

lemma Jet1.constParam {f : X → Y} (hf : ContDiff ℝ 1 f) : Jet1 (fun _ => f) := by
  refine ⟨hf.continuous.comp continuous_snd,fun _=>hf.differentiable (by norm_num),?_⟩
  exact (hf.continuous_fderiv (by norm_num)).comp continuous_snd

lemma Jet2.constParam {f : X → Y} (hf : ContDiff ℝ 2 f) : Jet2 (fun _ => f) :=
  ⟨Jet1.constParam (hf.of_le (by norm_num)),Jet1.constParam (hf.fderiv_right (m:=1) (by norm_num))⟩

lemma Jet1.add {F G : ℝ → X → Y} (hF : Jet1 F) (hG : Jet1 G) : Jet1 (fun t x=>F t x+G t x) := by
  refine ⟨hF.joint.add hG.joint,fun t=>(hF.diff t).add (hG.diff t),?_⟩
  have he : (fun p : ℝ×X => fderiv ℝ (fun x=>F p.1 x+G p.1 x) p.2) =
      fun p => fderiv ℝ (F p.1) p.2+fderiv ℝ (G p.1) p.2 := by
    funext p
    exact fderiv_add (hF.diff p.1 p.2) (hG.diff p.1 p.2)
  rw [he]
  exact hF.derivative.add hG.derivative

lemma Jet1.post {F : ℝ → X → Y} (hF : Jet1 F) (L : Y →L[ℝ] Z) : Jet1 (fun t x=>L (F t x)) := by
  refine ⟨L.continuous.comp hF.joint,fun t=>L.differentiable.comp (hF.diff t),?_⟩
  have he : (fun p : ℝ×X => fderiv ℝ (fun x=>L (F p.1 x)) p.2) =
      fun p => L.comp (fderiv ℝ (F p.1) p.2) := by
    funext p
    exact (L.hasFDerivAt.comp p.2 (hF.diff p.1 p.2).hasFDerivAt).fderiv
  rw [he]
  exact (ContinuousLinearMap.compL ℝ X Y Z L).continuous.comp hF.derivative

lemma Jet1.pre {F : ℝ → X → Y} (hF : Jet1 F) (L : W →L[ℝ] X) : Jet1 (fun t x=>F t (L x)) := by
  refine ⟨hF.joint.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)),
    fun t=>(hF.diff t).comp L.differentiable,?_⟩
  have he : (fun p : ℝ×W => fderiv ℝ (fun x=>F p.1 (L x)) p.2) =
      fun p => (fderiv ℝ (F p.1) (L p.2)).comp L := by
    funext p
    exact ((hF.diff p.1 (L p.2)).hasFDerivAt.comp p.2 L.hasFDerivAt).fderiv
  rw [he]
  exact (((ContinuousLinearMap.compL ℝ W X Y).flip L).continuous.comp
    (hF.derivative.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd))))

lemma Jet1.bilin {F : ℝ → X → Y} {G : ℝ → X → Z} (hF : Jet1 F) (hG : Jet1 G)
    (B : Y →L[ℝ] Z →L[ℝ] W) : Jet1 (fun t x=>B (F t x) (G t x)) := by
  refine ⟨(B.continuous.comp hF.joint).clm_apply hG.joint,fun t x=>?_ ,?_⟩
  · exact ((B.hasFDerivAt.comp x (hF.diff t x).hasFDerivAt).clm_apply (hG.diff t x).hasFDerivAt).differentiableAt
  · have he : (fun p : ℝ×X => fderiv ℝ (fun x=>B (F p.1 x) (G p.1 x)) p.2) =
        fun p => (B (F p.1 p.2)).comp (fderiv ℝ (G p.1) p.2) +
          (B.flip (G p.1 p.2)).comp (fderiv ℝ (F p.1) p.2) := by
      funext p
      exact B.fderiv_of_bilinear (hF.diff p.1 p.2) (hG.diff p.1 p.2)
    rw [he]
    exact ((B.continuous.comp hF.joint).clm_comp hG.derivative).add
      ((B.flip.continuous.comp hG.joint).clm_comp hF.derivative)

lemma Jet2.add {F G : ℝ → X → Y} (hF : Jet2 F) (hG : Jet2 G) : Jet2 (fun t x=>F t x+G t x) := by
  refine ⟨hF.first.add hG.first,?_⟩
  have he : (fun t => fderiv ℝ (fun x=>F t x+G t x)) =
      fun t x=>fderiv ℝ (F t) x+fderiv ℝ (G t) x := by
    funext t x
    exact fderiv_add (hF.first.diff t x) (hG.first.diff t x)
  rw [he]
  exact hF.second.add hG.second

lemma Jet2.post {F : ℝ → X → Y} (hF : Jet2 F) (L : Y →L[ℝ] Z) : Jet2 (fun t x=>L (F t x)) := by
  refine ⟨hF.first.post L,?_⟩
  have he : (fun t => fderiv ℝ (fun x=>L (F t x))) =
      fun t x => L.comp (fderiv ℝ (F t) x) := by
    funext t x
    exact (L.hasFDerivAt.comp x (hF.first.diff t x).hasFDerivAt).fderiv
  rw [he]
  exact hF.second.post (ContinuousLinearMap.compL ℝ X Y Z L)

lemma Jet2.pre {F : ℝ → X → Y} (hF : Jet2 F) (L : W →L[ℝ] X) : Jet2 (fun t x=>F t (L x)) := by
  refine ⟨hF.first.pre L,?_⟩
  have he : (fun t => fderiv ℝ (fun x=>F t (L x))) =
      fun t x => (fderiv ℝ (F t) (L x)).comp L := by
    funext t x
    exact ((hF.first.diff t (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [he]
  exact (hF.second.pre L).post ((ContinuousLinearMap.compL ℝ W X Y).flip L)

lemma Jet2.bilin {F : ℝ → X → Y} {G : ℝ → X → Z} (hF : Jet2 F) (hG : Jet2 G)
    (B : Y →L[ℝ] Z →L[ℝ] W) : Jet2 (fun t x=>B (F t x) (G t x)) := by
  refine ⟨hF.first.bilin hG.first B,?_⟩
  have he : (fun t => fderiv ℝ (fun x=>B (F t x) (G t x))) =
      fun t x => (B (F t x)).comp (fderiv ℝ (G t) x) +
          (B.flip (G t x)).comp (fderiv ℝ (F t) x) := by
    funext t x
    exact B.fderiv_of_bilinear (hF.first.diff t x) (hG.first.diff t x)
  rw [he]
  exact ((hF.first.post B).bilin hG.second (ContinuousLinearMap.compL ℝ X Z W)).add
    ((hG.first.post B.flip).bilin hF.second (ContinuousLinearMap.compL ℝ X Y W))

end
end ChaosF.Proofs
