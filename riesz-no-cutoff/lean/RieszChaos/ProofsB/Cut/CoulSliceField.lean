module

public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

theorem cut_slice_integral_density {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z) (g : Phase → Pos) :
    ∫ z, g z ∂vlasovMeasure f s = ∫ z, f s z • g z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (hn _)]

theorem cut_slice_integrable_density {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z) (g : Phase → Pos) :
    Integrable g (vlasovMeasure f s) ↔ Integrable (fun z => f s z • g z) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _)]

theorem cut_slice_kernel_fubini {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z) (g : Pos → Pos)
    (hg : Integrable (fun z : Phase => g (position z)) (vlasovMeasure f s)) :
    ∫ z : Phase, g (position z) ∂vlasovMeasure f s =
      ∫ x : Pos, spatialDensity f s x • g x := by
  have hG := (cut_slice_integrable_density hf hn _).mp hg
  rw [cut_slice_integral_density hf hn]
  rw [Measure.volume_eq_prod,integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG)]
  congr 1
  funext x
  exact integral_smul_const (fun v : Pos => f s (x,v)) (g x)

theorem cut_slice_kernel_measurable {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) {K : Pos → Pos} (hK : Measurable K) :
    Measurable (fun x : Pos => ∫ y : Pos, spatialDensity f s y • K (x-y)) := by
  have hρ : StronglyMeasurable (spatialDensity f s) := hf.stronglyMeasurable.integral_prod_right'
  have hG : StronglyMeasurable (fun p : Pos × Pos => spatialDensity f s p.2 • K (p.1-p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hK.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hG.integral_prod_right').measurable

theorem cut_slice_kernel_integrable {f : ℝ → Phase → ℝ} {s : ℝ}
    (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z, f s z ≤ C*japaneseBracket z^(-(8:ℝ)))
    {K : Pos → Pos} (hKm : Measurable K) (hKi : Integrable (fun x : Pos => ‖K x‖*(1+‖x‖)^(-(4:ℝ)))) :
    Integrable (fun z : Phase => K (position z)) (vlasovMeasure f s) := by
  rw [cut_slice_integrable_density hf hn]
  let G := fun z : Phase => f s z • K (position z)
  have hm : AEStronglyMeasurable G (volume : Measure Phase) :=
    (hf.smul (hKm.comp measurable_fst)).aestronglyMeasurable
  refine (integrable_norm_iff hm).1 ?_
  refine pr_integrable_of_G_bound hKi hm.norm hC (fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _),norm_smul,Real.norm_of_nonneg (hn z)]
  calc
    _ ≤ (C*japaneseBracket z^(-(8:ℝ)))*‖K (position z)‖ :=
      mul_le_mul_of_nonneg_right (hF z) (norm_nonneg _)
    _ = _ := by dsimp only [position]; ring

theorem cut_slice_riesz_row {α : ℝ} (hα : IsRieszExponent α)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z, f s z ≤ C*japaneseBracket z^(-(8:ℝ))) (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x-position z)) (vlasovMeasure f s) := by
  let K := fun y => rieszKernel α (x-y)
  have hm : Measurable K := (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)
  refine cut_slice_kernel_integrable hf hn hC hF hm ?_
  simpa only [K,show ∀ y : Pos, x-y = -(y-x) by intro y; abel,rieszKernel_neg,norm_neg] using
    pr_kernel_weight_integrable hα x

end RieszChaos.ProofsB
