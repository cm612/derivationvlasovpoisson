module

public import RieszChaos.ProofsB.VarSup.OverlapFTC

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- An integrable majorant on the observation window bounds the absolute
error in the fundamental theorem of calculus on a prefix. -/
theorem varSup_process_prefix_ftc {T t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (F G b : ℝ → ℝ) (B : ℝ → ℝ≥0∞)
    (hc : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (G s) s)
    (hb : IntervalIntegrable b volume 0 t)
    (hB : (∫⁻ s in Ioo (0:ℝ) T, B s) < ∞)
    (hm : Measurable G)
    (h : ∀ s ∈ Ioo 0 t, ENNReal.ofReal |G s - b s| ≤ B s) :
    ENNReal.ofReal |F t - F 0 - ∫ s in (0:ℝ)..t, b s| ≤ ∫⁻ s in Ioo (0:ℝ) T, B s := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hμ : μ = (volume : Measure ℝ).restrict (Ioc 0 t) := restrict_Ioo_eq_restrict_Ioc
  have hbi : Integrable b μ := by
    rw [hμ]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hb
  have hdom : (∫⁻ s, ‖G s - b s‖ₑ ∂μ) ≤ ∫⁻ s in Ioo (0:ℝ) T, B s := by
    calc
      _ ≤ ∫⁻ s, B s ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo (s := Ioo 0 t)]
          with s hs
        simpa only [← ofReal_norm, Real.norm_eq_abs] using h s hs
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo le_rfl ht.2)
  have hdiff : Integrable (fun s => G s - b s) μ :=
    ⟨hm.aestronglyMeasurable.sub hbi.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr (hdom.trans_lt hB)⟩
  have hGi : Integrable G μ := by
    refine (hdiff.add hbi).congr (Eventually.of_forall fun s => ?_)
    change G s - b s + b s = G s
    exact sub_add_cancel _ _
  have hGint : IntervalIntegrable G volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    change Integrable G (volume.restrict (Ioc 0 t))
    rwa [← hμ]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) hd hGint
  rw [← hftc, ← intervalIntegral.integral_sub hGint hb, intervalIntegral.integral_of_le ht.1,
    ← hμ]
  have hnorm := eNorm_integral_le_lintegral_eNorm (μ := μ) (fun s => G s - b s)
  rw [← Real.norm_eq_abs, ofReal_norm]
  exact hnorm.trans hdom

/-- A strict violation at a positive time is detected at some earlier
point of any dense time grid. -/
theorem varSup_process_prefix_dense {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (g : ℕ → Icc (0:ℝ) T) (hg : DenseRange g) (x : Icc (0:ℝ) T → ℝ)
    (hc : Continuous x) (h0 : x ⟨0,le_rfl,hT.le⟩ = 0)
    {t : Icc (0:ℝ) T} (ht : ε < |x t|) :
    ∃ i, g i ≤ t ∧ ε < |x (g i)| := by
  have htpos : 0 < (t : ℝ) := by
    by_contra! hbad
    have heq : t = ⟨0, le_rfl, hT.le⟩ := Subtype.ext (le_antisymm hbad t.2.1)
    rw [heq, h0, abs_zero] at ht
    exact (hε.trans ht).false
  let U : Set (Icc (0:ℝ) T) := {s | ε < |x s|}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp hc)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  obtain ⟨s, hleft, hright⟩ := exists_between
    (show max 0 ((t : ℝ) - η) < (t : ℝ) from max_lt htpos (sub_lt_self _ hη))
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hleft.le
  let s' : Icc (0:ℝ) T := ⟨s, hs0, hright.le.trans t.2.2⟩
  have hsball : s' ∈ Metric.ball t η := by
    change dist s (t : ℝ) < η
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hright)]
    linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) ((t : ℝ)-η)) hleft]
  have hopen : IsOpen (U ∩ {s : Icc (0:ℝ) T | (s : ℝ) < (t : ℝ)}) :=
    hU.inter (isOpen_lt continuous_subtypeVal continuous_const)
  obtain ⟨i, hi⟩ := hg.exists_mem_open hopen ⟨s', hball hsball, hright⟩
  exact ⟨i, hi.2.le, hi.1⟩

end RieszChaos.ProofsB
