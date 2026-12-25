module

public import RieszChaos.ProofsB.VarSup.Weight

/-! # Integrability of the three consecutive time-separation factors -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- A uniform row-integral bound, obtained by translating the two sides of the diagonal. -/
private theorem varSupWeight_row (a T : ℝ) (ha : a < 1) (hT : 0 < T) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ s ∈ Icc 0 T,
      (∫⁻ t in Icc 0 T, varSupWeight a s t) ≤ B := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  let f (r : ℝ) := (ENNReal.ofReal r) ^ (-a)
  let g := (Icc 0 T).indicator f
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := hf.indicator measurableSet_Icc
  have hfinite : (∫⁻ r, f r ∂ν) < ⊤ := by
    have hInt : Integrable (fun r : ℝ => r ^ (-a)) ν :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hnonneg : 0 ≤ᵐ[ν] (fun r : ℝ => r ^ (-a)) := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc] with r hr
      exact Real.rpow_nonneg hr.1 _
    rw [lintegral_congr_ae (g := fun r : ℝ => ENNReal.ofReal (r ^ (-a))) ?_]
    · exact (hasFiniteIntegral_iff_ofReal hnonneg).mp hInt.hasFiniteIntegral
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc,
        ν.ae_ne 0] with r hr hr0
      exact ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne hr.1 hr0.symm)
  let C : ℝ≥0∞ := ∫⁻ r, g r
  have hC : C < ⊤ := by
    unfold C g
    rw [lintegral_indicator measurableSet_Icc]
    exact hfinite
  refine ⟨C + C, ENNReal.add_lt_top.mpr ⟨hC,hC⟩, ?_⟩
  intro s hs
  have hm₁ : MeasurePreserving (fun t : ℝ => s - t) volume volume :=
    volume.measurePreserving_sub_left s
  have hm₂ : MeasurePreserving (fun t : ℝ => t - s) volume volume := by
    convert (volume.measurePreserving_sub_left (0 : ℝ)).comp hm₁ using 1
    funext t
    simp only [Function.comp_apply]
    ring
  calc
    _ ≤ ∫⁻ t, g (s-t) + g (t-s) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) T) measurableSet_Icc] with t ht
      rcases le_total t s with h | h
      · have hm : s-t ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr h, by linarith [hs.2, ht.1]⟩
        rw [show g (s-t) = f (s-t) from indicator_of_mem hm _, varSupWeight, abs_of_nonneg hm.1]
        exact le_self_add
      · have hm : t-s ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr h, by linarith [ht.2, hs.1]⟩
        rw [show g (t-s) = f (t-s) from indicator_of_mem hm _, varSupWeight, abs_sub_comm s t,
          abs_of_nonneg hm.1]
        exact le_add_self
    _ ≤ ∫⁻ t, g (s-t) + g (t-s) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = C + C := by
      have hm : Measurable (fun t => g (s-t)) := hg.comp hm₁.measurable
      rw [lintegral_add_left hm]
      exact congrArg₂ (· + ·) (hm₁.lintegral_comp hg) (hm₂.lintegral_comp hg)

/-- The product of the three consecutive time weights is integrable on the four time variables. -/
theorem varSupWeight_chain (α T : ℝ) (hα : 2 < α ∧ α < 3) (hT : 0 < T) :
    let ν := (volume : Measure ℝ).restrict (Icc 0 T)
    (∫⁻ s, ∫⁻ t, ∫⁻ u, ∫⁻ v,
      varSupWeight (α/3) s t * varSupWeight (α/3) t u * varSupWeight (α/3) u v ∂ν ∂ν ∂ν ∂ν) < ⊤ := by
  intro ν
  let w := varSupWeight (α/3)
  obtain ⟨B,hB,hrow⟩ := varSupWeight_row (α/3) T (by linarith [hα.2]) hT
  have hm (s : ℝ) : Measurable (w s) :=
    (varSupWeight_meas (α/3)).comp (measurable_const.prodMk measurable_id)
  have hmem : ∀ᵐ s ∂ν, s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hstep (s : ℝ) (hs : s ∈ Icc 0 T) (k : ℝ → ℝ≥0∞) (A : ℝ≥0∞)
      (hk : ∀ t ∈ Icc 0 T, k t ≤ A) : (∫⁻ t, w s t * k t ∂ν) ≤ B*A := by
    calc
      _ ≤ ∫⁻ t, w s t * A ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hmem] with t ht
        exact mul_le_mul' le_rfl (hk t ht)
      _ = (∫⁻ t, w s t ∂ν) * A := lintegral_mul_const A (hm s)
      _ ≤ B*A := mul_le_mul' (hrow s hs) le_rfl
  have hinner (s t u : ℝ) (hu : u ∈ Icc 0 T) :
      (∫⁻ v, w s t * w t u * w u v ∂ν) ≤ (w s t * w t u)*B := by
    rw [lintegral_const_mul _ (hm u)]
    exact mul_le_mul' le_rfl (hrow u hu)
  have hmiddle (s t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫⁻ u, ∫⁻ v, w s t * w t u * w u v ∂ν ∂ν) ≤ w s t * (B*B) := by
    calc
      _ ≤ ∫⁻ u, w s t * (w t u * B) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hmem] with u hu
        simpa only [mul_assoc] using hinner s t u hu
      _ = w s t * (∫⁻ u, w t u * B ∂ν) := lintegral_const_mul _ ((hm t).mul measurable_const)
      _ ≤ w s t * (B*B) := mul_le_mul' le_rfl (hstep t ht _ B (fun _ _ => le_rfl))
  have houter (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫⁻ t, ∫⁻ u, ∫⁻ v, w s t * w t u * w u v ∂ν ∂ν ∂ν) ≤ B*(B*B) := by
    refine (lintegral_mono_ae ?_).trans (hstep s hs _ (B*B) (fun _ _ => le_rfl))
    filter_upwards [hmem] with t ht
    exact hmiddle s t ht
  refine (lintegral_mono_ae (f := fun s => ∫⁻ t, ∫⁻ u, ∫⁻ v, w s t * w t u * w u v ∂ν ∂ν ∂ν)
    (g := fun _ => B*(B*B)) ?_).trans_lt ?_
  · filter_upwards [hmem] with s hs
    exact houter s hs
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hB (ENNReal.mul_lt_top hB hB)) (measure_lt_top ν univ)

end RieszChaos.ProofsB
