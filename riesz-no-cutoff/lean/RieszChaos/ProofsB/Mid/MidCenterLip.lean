module

public import RieszChaos.ProofsB.Mid.MidDensityDifference
public import RieszChaos.ProofsB.Mid.MidImpulseLip

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- A convolution against the strong reference density has value and
local Lipschitz bounds controlled solely by its first absolute row
norm. This is the centering part of N3; the row integral is N2's
untranslated R bound, with no need to bound the derivative of R. -/
theorem mid_center_convolution_lip {α T : ℝ} {f : ℝ→Phase→ℝ} (h : StrongProfile α T f) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ R : Phase→Pos, Measurable R→
      ∀ M : ℝ,0≤M→
      (∀ z,Integrable (fun q=>f s q*‖R (z-q)‖) volume)→
      (∀ z,∫ q,f s q*‖R (z-q)‖≤M)→
      let F := fun z : Phase=>∫ q, f s q • R (z-q)
      (∀ z,‖F z‖≤M) ∧
      (∀ z z' : Phase,‖z'-z‖≤1→‖F z'-F z‖≤C*M*‖z'-z‖) := by
  obtain ⟨C,hC,HC⟩ := mid_density_difference h
  refine ⟨C,hC,?_⟩
  intro s hs R hR M hM hInt hRow F
  have hf : Measurable (f s) := (h.schwartz.contDiff s hs).continuous.measurable
  have hrow (z : Phase) : Integrable (fun q=>f s q • R (z-q)) volume := by
    apply (hInt z).mono' (hf.smul (hR.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    filter_upwards [] with q
    change ‖f s q • R (z-q)‖≤f s q*‖R (z-q)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (h.positive s hs q)]
  constructor
  · intro z
    refine (norm_integral_le_integral_norm _).trans ?_
    change (∫ q,‖f s q • R (z-q)‖)≤M
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (h.positive s hs _)]
    exact hRow z
  · intro z z' hzz
    let a := z'-z
    let D (q : Phase) := (f s (q+a)-f s q) • R (z-q)
    have hmass (q : Phase) : |f s (q+a)-f s q|≤C*f s q*‖a‖ := by
      have H := HC s hs q (q+a) (by rwa [add_sub_cancel_left])
      simpa only [add_sub_cancel_left] using H
    have hbd (q : Phase) : ‖D q‖≤(C*‖a‖)*(f s q*‖R (z-q)‖) := by
      unfold D
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hmass q) (norm_nonneg _)).trans_eq (by ring)
    have hDm : Measurable D :=
      ((hf.comp (measurable_id.add measurable_const)).sub hf).smul (hR.comp (measurable_const.sub measurable_id))
    have hDi : Integrable D volume :=
      ((hInt z).const_mul (C*‖a‖)).mono' hDm.aestronglyMeasurable (ae_of_all _ hbd)
    have he : (fun q : Phase=>f s (q+a) • R (z-q)) =
      fun q=>D q+f s q • R (z-q) := by
      funext q
      unfold D
      rw [←add_smul,sub_add_cancel]
    have hshift : F z' = ∫ q, f s (q+a) • R (z-q) := by
      change (∫ q : Phase,f s q • R (z'-q))=_
      have H := integral_add_right_eq_self (μ:=(volume : Measure Phase))
        (fun q : Phase=>f s q • R (z'-q)) a
      rw [←H]
      congr 1
      funext q
      rw [show z'-(q+a)=z-q by unfold a; abel]
    rw [hshift,he,integral_add hDi (hrow z)]
    change ‖(∫ q,D q)+(∫ q,f s q • R (z-q))-(∫ q,f s q • R (z-q))‖≤_
    rw [add_sub_cancel_right]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hh := integral_mono hDi.norm ((hInt z).const_mul (C*‖a‖)) hbd
    rw [integral_const_mul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hRow z) (by positivity)).trans_eq (by unfold a; ring))

end RieszChaos.ProofsB
