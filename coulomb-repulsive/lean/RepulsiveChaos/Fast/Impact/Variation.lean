module
public import RepulsiveChaos.Fast.Impact.Direction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- P4.5: mean plus total variation controls the pointwise maximum. -/
theorem sup_le_avg_add_variation {g h : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hg : AbsolutelyContinuousOnInterval g α β) (hh : IntegrableOn h (Icc α β))
    (hgh : ∀ᵐ τ ∂(volume.restrict (Icc α β)), |deriv g τ| ≤ h τ) :
    ∀ τ ∈ Icc α β, g τ ≤ (β - α)⁻¹ * (∫ t in Icc α β, g t) + ∫ t in Icc α β, h t := by
  have hnn : ∀ᵐ t ∂(volume.restrict (Icc α β)), 0 ≤ h t := hgh.mono (fun _ ht => (abs_nonneg _).trans ht)
  have hbound (x y : ℝ) (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) (hxy : x ≤ y) :
      |g y-g x| ≤ ∫ t in Icc α β, h t := by
    have hsub : Icc x y ⊆ Icc α β := Icc_subset_Icc hx.1 hy.2
    have hac := hg.mono (by rw [uIcc_of_le hxy,uIcc_of_le hαβ.le]; exact hsub)
    have hftc := hac.integral_deriv_eq_sub
    have hdi := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).1 hac.intervalIntegrable_deriv
    rw [← hftc,intervalIntegral.integral_of_le hxy,← integral_Icc_eq_integral_Ioc]
    calc
      _ ≤ ∫ t in Icc x y, |deriv g t| := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict (Icc x y)) (deriv g)
      _ ≤ ∫ t in Icc x y, h t := integral_mono_ae hdi.norm (hh.mono_set hsub)
        (ae_mono (Measure.restrict_mono hsub le_rfl) hgh)
      _ ≤ ∫ t in Icc α β, h t := setIntegral_mono_set hh hnn (Filter.Eventually.of_forall hsub)
  intro τ hτ
  have hpoint (u : ℝ) (hu : u ∈ Icc α β) : g τ ≤ g u+(∫ t in Icc α β,h t) := by
    rcases le_total u τ with h|h
    · linarith [le_abs_self (g τ-g u),hbound u τ hu hτ h]
    · linarith [neg_le_abs (g u-g τ),hbound τ u hτ hu h]
  have hgi : IntegrableOn g (Icc α β) := (hg.continuousOn.mono (by rw [uIcc_of_le hαβ.le])).integrableOn_Icc
  have hconst : IntegrableOn (fun _ : ℝ => g τ) (Icc α β) := continuous_const.continuousOn.integrableOn_Icc
  have hconst' : IntegrableOn (fun _ : ℝ => ∫ t in Icc α β,h t) (Icc α β) := continuous_const.continuousOn.integrableOn_Icc
  have havg := setIntegral_mono_on hconst (hgi.add hconst') measurableSet_Icc hpoint
  change (∫ _ in Icc α β,g τ) ≤ ∫ u in Icc α β,g u+(∫ t in Icc α β,h t) at havg
  rw [integral_add hgi hconst',setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le hαβ.le]
    at havg
  simp only [smul_eq_mul] at havg
  have hd : 0 < β-α := sub_pos.mpr hαβ
  calc
    _ ≤ ((∫ t in Icc α β,g t)+(β-α)*(∫ t in Icc α β,h t))/(β-α) :=
      (le_div_iff₀ hd).2 (by linarith)
    _ = _ := by field_simp

end RepulsiveChaos
