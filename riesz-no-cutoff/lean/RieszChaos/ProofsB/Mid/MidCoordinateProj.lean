module

public import RieszChaos.ProofsB.Mid.MidLiftMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Conditional integration of one coordinate of an independent tuple. -/
noncomputable def midP (a : ι) (V : (ι→X)→ℝ) (z : ι→X) : ℝ :=
  ∫ x,V (Function.update z a x) ∂μ

/-- Component kernel centered in a specified coordinate. -/
noncomputable def midC (a : ι) (V : (ι→X)→ℝ) : (ι→X)→ℝ :=
  V-midP μ a V

/-- Pointwise projection is independent of the integrated mark, with
measurability and a uniform bound inherited. -/
theorem midP_basic (a : ι) (V : (ι→X)→ℝ) (hm : Measurable V)
    {B : ℝ} (hb : ∀ z,|V z|≤B) :
    Measurable (midP μ a V) ∧
    (∀ z,|midP μ a V z|≤B) ∧
    (∀ z x,midP μ a V (Function.update z a x)=midP μ a V z) ∧
    midP μ a (midP μ a V)=midP μ a V := by
  have hm' : Measurable (fun p : (ι→X)×X=>V (Function.update p.1 a p.2)) :=
    hm.comp measurable_update'
  have hmeas : Measurable (midP μ a V) := hm'.stronglyMeasurable.integral_prod_right'.measurable
  have hconst (z : ι→X) (x : X) : midP μ a V (Function.update z a x)=midP μ a V z := by
    unfold midP
    simp only [Function.update_idem]
  refine ⟨hmeas,?_,hconst,?_⟩
  · intro z
    have hI : Integrable (fun x=>V (Function.update z a x)) μ :=
      (integrable_const B).mono' (hm.comp (measurable_update z)).aestronglyMeasurable
        (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb (Function.update z a x))
    exact abs_integral_le_integral_abs.trans ((integral_mono hI.abs (integrable_const B)
      (fun x=>hb _)).trans_eq (by simp))
  · funext z
    change (∫ x,midP μ a V (Function.update z a x) ∂μ)=_
    simp [hconst]

/-- Integrating two different marks commutes for bounded measurable
kernels. Hence no hidden order dependence in the table of projections. -/
theorem midP_comm (a b : ι) (V : (ι→X)→ℝ) (hm : Measurable V)
    {B : ℝ} (hb : ∀ z,|V z|≤B) :
    midP μ a (midP μ b V)=midP μ b (midP μ a V) := by
  by_cases hab : a=b
  · subst b; rfl
  funext z
  let F (x y : X) := V (Function.update (Function.update z a x) b y)
  have hF : Measurable (Function.uncurry F) := by
    have hmap : Measurable (fun p : X×X=>(Function.update z a p.1,p.2)) :=
      ((measurable_update z).comp measurable_fst).prodMk measurable_snd
    exact hm.comp (measurable_update'.comp hmap)
  have hI : Integrable (Function.uncurry F) (μ.prod μ) :=
    (integrable_const B).mono' hF.aestronglyMeasurable (ae_of_all _ fun p=>by
      change ‖V (Function.update (Function.update z a p.1) b p.2)‖≤B
      rw [Real.norm_eq_abs]; exact hb _)
  change (∫ x,∫ y,F x y ∂μ ∂μ)=∫ y,∫ x,V (Function.update (Function.update z b y) a x) ∂μ ∂μ
  rw [integral_integral_swap hI]
  congr 1
  funext y
  congr 1
  funext x
  unfold F
  rw [Function.update_comm hab]

/-- Centering in any mark yields exact zero projection and costs at
most factor two in a pointwise bound. -/
theorem midC_basic (a : ι) (V : (ι→X)→ℝ) (hm : Measurable V)
    {B : ℝ} (hb : ∀ z,|V z|≤B) :
    Measurable (midC μ a V) ∧
    (∀ z,|midC μ a V z|≤2*B) ∧ midP μ a (midC μ a V)=0 := by
  obtain ⟨hm',hb',hconst,hidem⟩ := midP_basic μ a V hm hb
  refine ⟨hm.sub hm',?_,?_⟩
  · intro z
    exact (abs_sub _ _).trans (by linarith [hb z,hb' z])
  · funext z
    change (∫ x,V (Function.update z a x)-midP μ a V (Function.update z a x) ∂μ)=0
    simp_rw [hconst]
    have hI : Integrable (fun x=>V (Function.update z a x)) μ :=
      (integrable_const B).mono' (hm.comp (measurable_update z)).aestronglyMeasurable
        (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb (Function.update z a x))
    rw [integral_sub hI (integrable_const _)]
    change midP μ a V z-(∫ _ : X,midP μ a V z ∂μ)=0
    simp

end RieszChaos.ProofsB
