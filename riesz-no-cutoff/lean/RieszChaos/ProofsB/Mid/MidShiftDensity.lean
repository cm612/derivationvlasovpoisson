module

public import RieszChaos.ProofsB.Mid.MidShiftMeasure
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- The strong profile gives a uniform density ratio for every
bounded velocity shift. The estimate does not require a lower
bound on the rapidly decaying reference density. -/
theorem mid_velocity_density_ratio {α T : ℝ} {f : ℝ→Phase→ℝ}
    (h : StrongProfile α T f) :
    ∃ M : ℝ,0≤M ∧ ∀ s∈profileTimeInterval T,∀ x v t : Pos,
      f s (x,v)≤Real.exp (M*‖t‖)*f s (x,v+t) := by
  obtain ⟨M,hM,hder⟩ := h.strong_log_derivatives.bound 1 (by decide)
  refine ⟨M,hM,?_⟩
  intro s hs x v t
  let G := fun z : Phase=>Real.log (f s z)
  have hG : Differentiable ℝ G := (h.toBaseProfile.log_contDiff s hs).differentiable (by simp)
  have hnorm (z : Phase) : ‖fderiv ℝ G z‖≤M := by
    rw [←norm_iteratedFDeriv_one]
    exact hder s hs z
  have H := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f:=G) (fun z _=>hG z)
    (fun z _=>hnorm z) (show (x,v+t)∈(univ : Set Phase) from trivial) (show (x,v)∈(univ : Set Phase) from trivial)
  have hd : ‖(x,v)-(x,v+t)‖=‖t‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    rw [show v-(v+t)=-t by abel,norm_neg,max_eq_right (norm_nonneg _)]
  rw [hd,Real.norm_eq_abs] at H
  have H' : Real.log (f s (x,v))≤M*‖t‖+Real.log (f s (x,v+t)) := by
    dsimp [G] at H
    linarith [le_abs_self (Real.log (f s (x,v))-Real.log (f s (x,v+t)))]
  have he := Real.exp_le_exp.mpr H'
  rwa [Real.exp_add,Real.exp_log (h.positive s hs _),Real.exp_log (h.positive s hs _)] at he

/-- Common translation in the velocity fibre at fixed positions and
fixed relative velocity. The bound is uniform in all frozen marks and
in the offset function, so subsequent integration of other marks
carries no power of N. -/
theorem mid_common_translation_fibre {α T : ℝ} {f : ℝ→Phase→ℝ}
    (h : StrongProfile α T f) :
    ∃ C : ℝ,0<C ∧ ∀ s∈profileTimeInterval T,∀ x x' w : Pos,
      ∀ δ : Pos→Pos,LipschitzWith (1/2 : ℝ≥0) δ→(∀ v,‖δ v‖≤1)→
      ∀ H : Pos→ℝ≥0∞,Measurable H→
      (∫⁻ v,H (v+δ v)*ENNReal.ofReal (f s (x,v)*f s (x',v+w)) ∂volume)≤
        ENNReal.ofReal C*(∫⁻ v,H v*ENNReal.ofReal (f s (x,v)*f s (x',v+w)) ∂volume) := by
  obtain ⟨M,hM,hD⟩ := mid_velocity_density_ratio h
  let C := 8*Real.exp (2*M)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro s hs x x' w δ hδ hunit H hH
  let g := fun v : Pos=>ENNReal.ofReal (f s (x,v)*f s (x',v+w))
  have hc := (h.schwartz.contDiff s hs).continuous
  have hm₁ : Measurable (fun v : Pos=>f s (x,v)) := hc.measurable.comp (measurable_const.prodMk measurable_id)
  have hm₂ : Measurable (fun v : Pos=>f s (x',v+w)) :=
    hc.measurable.comp (measurable_const.prodMk (measurable_id.add measurable_const))
  have hgm : Measurable g := (hm₁.mul hm₂).ennreal_ofReal
  have hratio (v : Pos) : g v≤ENNReal.ofReal (Real.exp (2*M))*g (v+δ v) := by
    unfold g
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have H₁ := hD s hs x v (δ v)
    have H₂ := hD s hs x' (v+w) (δ v)
    have hE : Real.exp (M*‖δ v‖)≤Real.exp M :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hunit v) hM])
    have H₁' := H₁.trans (mul_le_mul_of_nonneg_right hE (h.positive s hs _).le)
    have H₂' := H₂.trans (mul_le_mul_of_nonneg_right hE (h.positive s hs _).le)
    have H₃ := mul_le_mul H₁' H₂' (h.positive s hs _).le (mul_nonneg (Real.exp_pos _).le (h.positive s hs _).le)
    rw [show (v+w)+δ v=(v+δ v)+w by abel] at H₃
    have he : Real.exp M*Real.exp M=Real.exp (2*M) := by rw [←Real.exp_add]; congr 1; ring
    exact H₃.trans_eq (by rw [←he]; ring)
  have T := mid_near_identity_weighted δ hδ g H hgm hH _ hratio
  refine T.trans_eq ?_
  unfold C
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8)]
  norm_num
  rfl

end RieszChaos.ProofsB
