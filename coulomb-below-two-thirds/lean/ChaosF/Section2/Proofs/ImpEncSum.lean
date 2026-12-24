module

public import ChaosF.Section2.Proofs.ImpEnc
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Part F, Section 2: the row second moment of the time-integrated kernel (file ImpEncSum)

Helper prefix `ie_`.  Here `H2` of `ImpEnc` is discharged from `RepulsiveChaos.two_time_mass`, and the
row second moment `∫ ‖im_UI‖² dμ ≤ C q² l (1 + |log d|)³` is proved from the encounter bounds `ie_EA_a`, `ie_EA_b`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The two-time estimate `H2` of `ImpEnc`, with constants from `RepulsiveChaos.two_time_mass`. -/
lemma ie_H2_inst {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧ ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)) := by
  obtain ⟨B, u₀, hB, hu₀, hTM⟩ := RepulsiveChaos.two_time_mass T pad Cf cf
  refine ⟨B, u₀, hB, hu₀, fun t s w y r ht hs hst hsu hy hr => ?_⟩
  have htr : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) = CoulombCutoff.initialMeasure (f s) :=
    fun t ht s hs => im_map hf hφ hs ht
  exact hTM f hf.toRepulsive φ hφ htr t ht s hs hst hsu w y r hy hr

/-- The dyadic level: for `0 < d ≤ 1` there is `K` with `4/d ≤ 2^K ≤ 8/d` and `K ≤ 6 (1 + |log d|)`. -/
lemma ie_K_exists {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ K : ℕ, 4 / d ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 8 / d ∧ (K : ℝ) ≤ 6 * (1 + |Real.log d|) := by
  have hx1 : (1 : ℝ) ≤ 4 / d := by rw [le_div_iff₀ hd]; linarith
  set x := Real.logb 2 (4 / d) with hxdef
  have hx0 : 0 ≤ x := Real.logb_nonneg (by norm_num) hx1
  have hpow : (2 : ℝ) ^ x = 4 / d := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  refine ⟨⌈x⌉₊, ?_, ?_, ?_⟩
  · have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((⌈x⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [hpow, Real.rpow_natCast] at h2
    exact h2
  · have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have h2 : (2 : ℝ) ^ ((⌈x⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
    rw [Real.rpow_natCast] at h2
    rw [Real.rpow_add (by norm_num), hpow, Real.rpow_one] at h2
    have : (2 : ℝ) * (4 / d) = 8 / d := by ring
    linarith
  · have hlog : x * Real.log 2 = Real.log (4 / d) := by
      rw [hxdef, Real.logb, div_mul_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num)))]
    have hl2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog4 : Real.log (4 / d) ≤ 3 + |Real.log d| := by
      rw [Real.log_div (by norm_num) hd.ne']
      have h4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
      have h5 : -Real.log d ≤ |Real.log d| := neg_le_abs _
      linarith
    have hxl : x * 0.69 ≤ 3 + |Real.log d| := by
      have : x * 0.69 ≤ x * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hx0
      linarith
    have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have habs : 0 ≤ |Real.log d| := abs_nonneg _
    nlinarith

/-- Generic Fubini step: `∫ (∫_I A_u)² dμ = ∫∫_{I²} ∫ A_u A_v dμ`, bounded by an integrable majorant `Gb` of the pair means. -/
lemma iq_sq_fubini {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (I : Set ℝ) [IsFiniteMeasure (volume.restrict I)] (A : ℝ → α → ℝ) {M : ℝ}
    (hA0 : ∀ u z, 0 ≤ A u z) (hAM : ∀ u z, A u z ≤ M)
    (hAm : Measurable (fun p : ℝ × α => A p.1 p.2))
    (Gb : ℝ × ℝ → ℝ) (hGi : Integrable Gb ((volume.restrict I).prod (volume.restrict I)))
    (hG : ∀ᵐ p ∂((volume.restrict I).prod (volume.restrict I)), ∫ z, A p.1 z * A p.2 z ∂μ ≤ Gb p) :
    ∫ z, (∫ u in I, A u z) ^ 2 ∂μ ≤ ∫ p, Gb p ∂((volume.restrict I).prod (volume.restrict I)) := by
  have hsq : ∀ z, (∫ u in I, A u z) ^ 2 = ∫ p, A p.1 z * A p.2 z ∂((volume.restrict I).prod (volume.restrict I)) := by
    intro z
    rw [sq]
    exact (integral_prod_mul (fun u => A u z) (fun v => A v z)).symm
  have hint : Integrable (Function.uncurry fun (z : α) (p : ℝ × ℝ) => A p.1 z * A p.2 z)
      (μ.prod ((volume.restrict I).prod (volume.restrict I))) := by
    have h1 : Measurable (fun q : α × (ℝ × ℝ) => A q.2.1 q.1) :=
      hAm.comp (measurable_snd.fst.prodMk measurable_fst)
    have h2 : Measurable (fun q : α × (ℝ × ℝ) => A q.2.2 q.1) :=
      hAm.comp (measurable_snd.snd.prodMk measurable_fst)
    refine Integrable.of_bound (h1.mul h2).aestronglyMeasurable (M * M) (ae_of_all _ fun q => ?_)
    show ‖A q.2.1 q.1 * A q.2.2 q.1‖ ≤ M * M
    rw [Real.norm_of_nonneg (mul_nonneg (hA0 _ _) (hA0 _ _))]
    exact mul_le_mul (hAM _ _) (hAM _ _) (hA0 q.2.2 q.1) ((hA0 q.2.1 q.1).trans (hAM q.2.1 q.1))
  calc ∫ z, (∫ u in I, A u z) ^ 2 ∂μ
      = ∫ z, ∫ p, A p.1 z * A p.2 z ∂((volume.restrict I).prod (volume.restrict I)) ∂μ := by
        simp_rw [hsq]
    _ = ∫ p, ∫ z, A p.1 z * A p.2 z ∂μ ∂((volume.restrict I).prod (volume.restrict I)) :=
        integral_integral_swap hint
    _ ≤ ∫ p, Gb p ∂((volume.restrict I).prod (volume.restrict I)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun z => ?_) hGi hG
        exact mul_nonneg (hA0 _ _) (hA0 _ _)

/-- A bounded measurable function is integrable on `Ioc c e`. -/
lemma ic_intOn_Ioc {g : ℝ → ℝ} (hg : Measurable g) (c e C : ℝ) (hb : ∀ v, |g v| ≤ C) :
    IntegrableOn g (Ioc c e) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top hg.aestronglyMeasurable C ?_
  exact ae_of_all _ fun v => by simpa using hb v

/-- The one-sided log bound, right tail: `∫_{(c,e]} 1{u+d ≤ v} (v-u)⁻¹ dv ≤ log((e-c)/d)`. -/
lemma ic_plus_le {c e u d : ℝ} (hd : 0 < d) (hcu : c ≤ u) (hue : u ≤ e) (hdl : d ≤ e - c) :
    ∫ v in Ioc c e, (if u + d ≤ v then (v - u)⁻¹ else 0) ≤ Real.log ((e - c) / d) := by
  have hmeas : Measurable (fun v : ℝ => if u + d ≤ v then (v - u)⁻¹ else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) ((measurable_id.sub_const u).inv)
      measurable_const
  have hbd : ∀ v, |(if u + d ≤ v then (v - u)⁻¹ else 0)| ≤ d⁻¹ := by
    intro v
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ hd (by linarith)
    · simp [inv_nonneg.2 hd.le]
  have hint := ic_intOn_Ioc hmeas c e _ hbd
  by_cases hc : u + d ≤ e
  · set g : ℝ → ℝ := Set.indicator (Icc (u + d) e) (fun v => (v - u)⁻¹) with hg
    have hgm : Measurable g := ((measurable_id.sub_const u).inv).indicator measurableSet_Icc
    have hgb : ∀ v, |g v| ≤ d⁻¹ := by
      intro v
      by_cases hv : v ∈ Icc (u + d) e
      · rw [hg, Set.indicator_of_mem hv, abs_of_nonneg (inv_nonneg.2 (by linarith [hv.1]))]
        exact inv_anti₀ hd (by linarith [hv.1])
      · rw [hg, Set.indicator_of_notMem hv, abs_zero]
        exact inv_nonneg.2 hd.le
    have hgi := ic_intOn_Ioc hgm c e _ hgb
    have stepA : ∫ v in Ioc c e, (if u + d ≤ v then (v - u)⁻¹ else 0) ≤ ∫ v in Ioc c e, g v := by
      refine setIntegral_mono_on hint hgi measurableSet_Ioc fun v hv => ?_
      by_cases h : u + d ≤ v
      · rw [(if_pos h), hg, Set.indicator_of_mem (show v ∈ Icc (u + d) e from ⟨h, hv.2⟩)]
      · rw [if_neg h]
        rw [hg]
        apply Set.indicator_nonneg
        intro w hw
        exact inv_nonneg.2 (by linarith [hw.1])
    have stepB : ∫ v in Ioc c e, g v ≤ ∫ v in Icc (u + d) e, (v - u)⁻¹ := by
      rw [hg, setIntegral_indicator measurableSet_Icc]
      refine setIntegral_mono_set ?_ ?_ ?_
      · exact (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀
          (Continuous.continuousOn (continuous_id.sub continuous_const)) fun v hv =>
            (by linarith [hv.1] : (0 : ℝ) < v - u).ne'))
      · exact ae_restrict_of_forall_mem measurableSet_Icc fun v hv => inv_nonneg.2 (by linarith [hv.1])
      · exact ae_of_all _ fun v hv => hv.2
    have stepC : ∫ v in Icc (u + d) e, (v - u)⁻¹ = ∫ v in (u + d)..e, (v - u)⁻¹ := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc]
    have stepD : ∫ v in (u + d)..e, (v - u)⁻¹ = ∫ w in d..(e - u), w⁻¹ := by
      have := intervalIntegral.integral_comp_sub_right (fun w : ℝ => w⁻¹) (a := u + d) (b := e) u
      simpa [add_sub_cancel_left] using this
    have hpos : 0 < e - u := by linarith
    have stepE : ∫ w in d..(e - u), w⁻¹ = Real.log ((e - u) / d) := integral_inv_of_pos hd hpos
    have stepF : Real.log ((e - u) / d) ≤ Real.log ((e - c) / d) := by
      apply Real.log_le_log (by positivity)
      gcongr
    linarith
  · have hzero : ∫ v in Ioc c e, (if u + d ≤ v then (v - u)⁻¹ else 0) ≤ 0 := by
      have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc c e) := integrableOn_zero
      have hle : ∀ v ∈ Ioc c e, (if u + d ≤ v then (v - u)⁻¹ else 0) ≤ (fun _ : ℝ => (0 : ℝ)) v := by
        intro v hv
        rw [if_neg (show ¬ (u + d ≤ v) from fun h => hc (h.trans hv.2))]
      have := setIntegral_mono_on hint hz measurableSet_Ioc hle
      simpa using this
    have hlog : 0 ≤ Real.log ((e - c) / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    linarith

/-- The one-sided log bound, left tail: `∫_{(c,e]} 1{v+d ≤ u} (u-v)⁻¹ dv ≤ log((e-c)/d)`. -/
lemma ic_minus_le {c e u d : ℝ} (hd : 0 < d) (hcu : c ≤ u) (hue : u ≤ e) (hdl : d ≤ e - c) :
    ∫ v in Ioc c e, (if v + d ≤ u then (u - v)⁻¹ else 0) ≤ Real.log ((e - c) / d) := by
  have hmeas : Measurable (fun v : ℝ => if v + d ≤ u then (u - v)⁻¹ else 0) :=
    Measurable.ite (measurableSet_le (measurable_id.add_const d) measurable_const)
      ((measurable_const.sub measurable_id).inv) measurable_const
  have hbd : ∀ v, |(if v + d ≤ u then (u - v)⁻¹ else 0)| ≤ d⁻¹ := by
    intro v
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ hd (by linarith)
    · simp [inv_nonneg.2 hd.le]
  have hint := ic_intOn_Ioc hmeas c e _ hbd
  by_cases hc : c ≤ u - d
  · set g : ℝ → ℝ := Set.indicator (Icc c (u - d)) (fun v => (u - v)⁻¹) with hg
    have hgm : Measurable g := ((measurable_const.sub measurable_id).inv).indicator measurableSet_Icc
    have hgb : ∀ v, |g v| ≤ d⁻¹ := by
      intro v
      by_cases hv : v ∈ Icc c (u - d)
      · rw [hg, Set.indicator_of_mem hv, abs_of_nonneg (inv_nonneg.2 (by linarith [hv.2]))]
        exact inv_anti₀ hd (by linarith [hv.2])
      · rw [hg, Set.indicator_of_notMem hv, abs_zero]
        exact inv_nonneg.2 hd.le
    have hgi := ic_intOn_Ioc hgm c e _ hgb
    have stepA : ∫ v in Ioc c e, (if v + d ≤ u then (u - v)⁻¹ else 0) ≤ ∫ v in Ioc c e, g v := by
      refine setIntegral_mono_on hint hgi measurableSet_Ioc fun v hv => ?_
      by_cases h : v + d ≤ u
      · rw [if_pos h, hg, Set.indicator_of_mem (show v ∈ Icc c (u - d) from ⟨hv.1.le, by linarith⟩)]
      · rw [if_neg h, hg]
        apply Set.indicator_nonneg
        intro w hw
        exact inv_nonneg.2 (by linarith [hw.2])
    have stepB : ∫ v in Ioc c e, g v ≤ ∫ v in Icc c (u - d), (u - v)⁻¹ := by
      rw [hg, setIntegral_indicator measurableSet_Icc]
      refine setIntegral_mono_set ?_ ?_ ?_
      · exact (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀
          (Continuous.continuousOn (continuous_const.sub continuous_id)) fun v hv =>
            (by linarith [hv.2] : (0 : ℝ) < u - v).ne'))
      · exact ae_restrict_of_forall_mem measurableSet_Icc fun v hv => inv_nonneg.2 (by linarith [hv.2])
      · exact ae_of_all _ fun v hv => hv.2
    have stepC : ∫ v in Icc c (u - d), (u - v)⁻¹ = ∫ v in c..(u - d), (u - v)⁻¹ := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hc]
    have stepD : ∫ v in c..(u - d), (u - v)⁻¹ = ∫ w in d..(u - c), w⁻¹ := by
      have := intervalIntegral.integral_comp_sub_left (fun w : ℝ => w⁻¹) (a := c) (b := u - d) u
      simpa [sub_sub_cancel] using this
    have hpos : 0 < u - c := by linarith
    have stepE : ∫ w in d..(u - c), w⁻¹ = Real.log ((u - c) / d) := integral_inv_of_pos hd hpos
    have stepF : Real.log ((u - c) / d) ≤ Real.log ((e - c) / d) := by
      apply Real.log_le_log (by positivity)
      gcongr
    linarith
  · have hle : ∀ v ∈ Ioc c e, (if v + d ≤ u then (u - v)⁻¹ else 0) ≤ (fun _ : ℝ => (0 : ℝ)) v := by
      intro v hv
      rw [if_neg (show ¬ (v + d ≤ u) from fun h => hc (by linarith [hv.1]))]
    have := setIntegral_mono_on hint integrableOn_zero measurableSet_Ioc hle
    have hlog : 0 ≤ Real.log ((e - c) / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    simp only [integral_zero] at this
    linarith

/-- The pair kernel `1{d ≤ |u-v|} |u-v|⁻¹` has `∫_{(c,e]} dv ≤ 2 log((e-c)/d)` for `u ∈ [c,e]`. -/
lemma ic_H_le {c e u d : ℝ} (hd : 0 < d) (hcu : c ≤ u) (hue : u ≤ e) (hdl : d ≤ e - c) :
    ∫ v in Ioc c e, (if d ≤ |u - v| then |u - v|⁻¹ else 0) ≤ 2 * Real.log ((e - c) / d) := by
  have hpt : ∀ v : ℝ, (if d ≤ |u - v| then |u - v|⁻¹ else 0) ≤
      (if u + d ≤ v then (v - u)⁻¹ else 0) + (if v + d ≤ u then (u - v)⁻¹ else 0) := by
    intro v
    have hp0 : 0 ≤ (if u + d ≤ v then (v - u)⁻¹ else 0) := by
      split_ifs with h
      · exact inv_nonneg.2 (by linarith)
      · exact le_refl 0
    have hm0 : 0 ≤ (if v + d ≤ u then (u - v)⁻¹ else 0) := by
      split_ifs with h
      · exact inv_nonneg.2 (by linarith)
      · exact le_refl 0
    by_cases h1 : d ≤ |u - v|
    · rw [if_pos h1]
      rcases le_total u v with huv | hvu
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)] at h1 ⊢
        rw [if_pos (show u + d ≤ v by linarith), if_neg (show ¬ (v + d ≤ u) by intro h; linarith)]
        linarith
      · rw [abs_of_nonneg (sub_nonneg.2 hvu)] at h1 ⊢
        rw [if_pos (show v + d ≤ u by linarith), if_neg (show ¬ (u + d ≤ v) by intro h; linarith)]
        linarith
    · rw [if_neg h1]
      linarith
  have hHm : Measurable (fun v : ℝ => if d ≤ |u - v| then |u - v|⁻¹ else 0) :=
    Measurable.ite (measurableSet_le measurable_const (continuous_const.sub continuous_id).abs.measurable)
      ((continuous_const.sub continuous_id).abs.measurable.inv) measurable_const
  have hHb : ∀ v : ℝ, |(if d ≤ |u - v| then |u - v|⁻¹ else 0)| ≤ d⁻¹ := by
    intro v
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (abs_nonneg _))]
      exact inv_anti₀ hd h
    · simp [inv_nonneg.2 hd.le]
  have hPm : Measurable (fun v : ℝ => (if u + d ≤ v then (v - u)⁻¹ else 0)) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) ((measurable_id.sub_const u).inv)
      measurable_const
  have hMm : Measurable (fun v : ℝ => (if v + d ≤ u then (u - v)⁻¹ else 0)) :=
    Measurable.ite (measurableSet_le (measurable_id.add_const d) measurable_const)
      ((measurable_const.sub measurable_id).inv) measurable_const
  have hPb : ∀ v : ℝ, |(if u + d ≤ v then (v - u)⁻¹ else 0)| ≤ d⁻¹ := by
    intro v
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ hd (by linarith)
    · simp [inv_nonneg.2 hd.le]
  have hHi := ic_intOn_Ioc hHm c e _ hHb
  have hPi := ic_intOn_Ioc hPm c e _ hPb
  have hMb : ∀ v : ℝ, |(if v + d ≤ u then (u - v)⁻¹ else 0)| ≤ d⁻¹ := by
    intro v
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      exact inv_anti₀ hd (by linarith)
    · simp [inv_nonneg.2 hd.le]
  have hMi := ic_intOn_Ioc hMm c e _ hMb
  have hsum : ∫ v in Ioc c e, (if d ≤ |u - v| then |u - v|⁻¹ else 0) ≤
      ∫ v in Ioc c e, ((if u + d ≤ v then (v - u)⁻¹ else 0) + (if v + d ≤ u then (u - v)⁻¹ else 0)) :=
    setIntegral_mono_on hHi (hPi.add hMi) measurableSet_Ioc (fun v _ => hpt v)
  have hadd : ∫ v in Ioc c e, ((if u + d ≤ v then (v - u)⁻¹ else 0) + (if v + d ≤ u then (u - v)⁻¹ else 0)) =
      (∫ v in Ioc c e, (if u + d ≤ v then (v - u)⁻¹ else 0)) +
        ∫ v in Ioc c e, (if v + d ≤ u then (u - v)⁻¹ else 0) :=
    integral_add hPi hMi
  have hP := ic_plus_le hd hcu hue hdl
  have hM := ic_minus_le hd hcu hue hdl
  linarith

/-- The near-diagonal kernel `1{|u-v| < d} k` has `∫_{(c,e]} dv ≤ 2 d k`. -/
lemma ic_ball_le {c e u d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) :
    ∫ v in Ioc c e, (if |u - v| < d then k else 0) ≤ 2 * d * k := by
  have hind : (fun v : ℝ => if |u - v| < d then k else 0) =
      (Ioo (u - d) (u + d)).indicator (fun _ => k) := by
    funext v
    by_cases h : |u - v| < d
    · have h' : v ∈ Ioo (u - d) (u + d) := by
        rw [abs_lt] at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [if_pos h, Set.indicator_of_mem h']
    · have h' : v ∉ Ioo (u - d) (u + d) := by
        intro hm
        apply h
        rw [abs_lt]
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [if_neg h, Set.indicator_of_notMem h']
  rw [hind, setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
  have hI : volume.real (Ioo (u - d) (u + d)) = 2 * d := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hmono : volume.real (Ioc c e ∩ Ioo (u - d) (u + d)) ≤ volume.real (Ioo (u - d) (u + d)) :=
    measureReal_mono Set.inter_subset_right
  exact mul_le_mul_of_nonneg_right (hmono.trans hI.le) hk

/-- The product kernel has integral `≤ 2 d k1 (e-c) + k2 · 2 log((e-c)/d) (e-c)` over `(c,e]²`. -/
lemma ic_prod_bound {c e d k1 k2 : ℝ} (hd : 0 < d) (hdl : d ≤ e - c) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) :
    ∫ p, ((if |p.1 - p.2| < d then k1 else 0) + k2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0))
      ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e)))
    ≤ 2 * d * k1 * (e - c) + k2 * (2 * Real.log ((e - c) / d)) * (e - c) := by
  have hce : c ≤ e := by linarith
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hm1 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs.measurable
  have hF1m : Measurable (fun p : ℝ × ℝ => if |p.1 - p.2| < d then k1 else 0) :=
    Measurable.ite (measurableSet_lt hm1 measurable_const) measurable_const measurable_const
  have hF2m : Measurable (fun p : ℝ × ℝ => if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0) :=
    Measurable.ite (measurableSet_le measurable_const hm1) hm1.inv measurable_const
  have hF1b : ∀ p : ℝ × ℝ, |(if |p.1 - p.2| < d then k1 else 0)| ≤ k1 := by
    intro p
    split_ifs
    · exact le_of_eq (abs_of_nonneg hk1)
    · simp [hk1]
  have hF2b : ∀ p : ℝ × ℝ, |(if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)| ≤ d⁻¹ := by
    intro p
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (abs_nonneg _))]
      exact inv_anti₀ hd h
    · simp [inv_nonneg.2 hd.le]
  have hi1 : Integrable (fun p : ℝ × ℝ => if |p.1 - p.2| < d then k1 else 0)
      ((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))) :=
    Integrable.of_bound hF1m.aestronglyMeasurable k1 (ae_of_all _ fun p => hF1b p)
  have hi2 : Integrable (fun p : ℝ × ℝ => if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)
      ((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))) :=
    Integrable.of_bound hF2m.aestronglyMeasurable d⁻¹ (ae_of_all _ fun p => hF2b p)
  have hsplit := integral_add hi1 (hi2.const_mul k2)
  rw [integral_const_mul] at hsplit
  rw [hsplit]
  have hb1 : ∫ p, (if |p.1 - p.2| < d then k1 else 0)
      ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))) ≤ 2 * d * k1 * (e - c) := by
    rw [integral_prod _ hi1]
    calc ∫ u in Ioc c e, ∫ v in Ioc c e, (if |u - v| < d then k1 else 0)
        ≤ ∫ _ in Ioc c e, 2 * d * k1 :=
          setIntegral_mono_on hi1.integral_prod_left (integrableOn_const (measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun u _ => ic_ball_le hd hk1
      _ = 2 * d * k1 * (e - c) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hce]
          ring
  have hb2 : ∫ p, (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)
      ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))) ≤ 2 * Real.log ((e - c) / d) * (e - c) := by
    rw [integral_prod _ hi2]
    calc ∫ u in Ioc c e, ∫ v in Ioc c e, (if d ≤ |u - v| then |u - v|⁻¹ else 0)
        ≤ ∫ _ in Ioc c e, 2 * Real.log ((e - c) / d) :=
          setIntegral_mono_on hi2.integral_prod_left (integrableOn_const (measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun u hu => ic_H_le hd hu.1.le hu.2 hdl
      _ = 2 * Real.log ((e - c) / d) * (e - c) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hce]
          ring
  have hb2' := mul_le_mul_of_nonneg_left hb2 hk2
  linarith

/-- Clamping the time to `[c,e]` does not change the time integrand on `(c,e]`. -/
lemma ic_clamp_eq {c e u : ℝ} (hu : u ∈ Ioc c e) : max c (min u e) = u := by
  rw [min_eq_left hu.2, max_eq_right hu.1.le]

/-- The dyadic minorant is nonnegative. -/
lemma ic_A_nonneg (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z z' : Phase) (u : ℝ) :
    0 ≤ im_A K φ a z z' u :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

/-- The dyadic minorant is bounded uniformly in `u` and the mark. -/
lemma ic_A_le (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z z' : Phase) (u : ℝ) :
    im_A K φ a z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
  unfold im_A
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> first | exact le_rfl | positivity

/-- The encounter bound for an ordered pair `u < v`, in the kernel form `1{v-u<d} 256 B K²/d + 16 B K² 1{d ≤ v-u}/(v-u)`. -/
lemma ic_pair_lt {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (huv : u < v) (hvu : v - u ≤ u₀) {d : ℝ} (hd : 0 < d) {K : ℕ} (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (z : Phase) :
    ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (if v - u < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
        16 * B * (K : ℝ) ^ 2 * (if d ≤ v - u then (v - u)⁻¹ else 0) := by
  by_cases hs : v - u < d
  · rw [if_pos hs, if_neg (not_le.2 hs), mul_zero, add_zero]
    have h := ie_EA_b hf hφ hB H2 ha hu hv huv hvu z K
    have hK : 32 * B * (K : ℝ) ^ 2 * (2 : ℝ) ^ K ≤ 32 * B * (K : ℝ) ^ 2 * (8 / d) :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have heq : 32 * B * (K : ℝ) ^ 2 * (8 / d) = 256 * B * (K : ℝ) ^ 2 / d := by ring
    linarith
  · rw [if_neg hs, if_pos (not_lt.1 hs), zero_add]
    have h := ie_EA_a hf hφ hB H2 ha hu hv huv hvu z K
    have heq : (K : ℝ) ^ 2 * (16 * B / (v - u)) = 16 * B * (K : ℝ) ^ 2 * (v - u)⁻¹ := by ring
    linarith

/-- The pair bound for any two distinct times of `(c,e]` (both orders). -/
lemma ic_pair_gb {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u v : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (hne : u ≠ v) (huv : |u - v| ≤ u₀) {d : ℝ} (hd : 0 < d) {K : ℕ} (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (z : Phase) :
    ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂(RepulsiveChaos.markLaw f a) ≤
      (if |u - v| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
        16 * B * (K : ℝ) ^ 2 * (if d ≤ |u - v| then |u - v|⁻¹ else 0) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 h)]
    rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 h)] at huv
    exact ic_pair_lt hf hφ hB H2 ha hu hv h huv hd hK2 z
  · have hsw : ∫ z', im_A K φ a z z' u * im_A K φ a z z' v ∂(RepulsiveChaos.markLaw f a) =
        ∫ z', im_A K φ a z z' v * im_A K φ a z z' u ∂(RepulsiveChaos.markLaw f a) :=
      integral_congr_ae (ae_of_all _ fun z' => mul_comm _ _)
    rw [hsw, abs_of_pos (sub_pos.2 h)]
    rw [abs_of_pos (sub_pos.2 h)] at huv
    exact ic_pair_lt hf hφ hB H2 ha hv hu h huv hd hK2 z

/-- The off-diagonal set has full measure for the product of Lebesgue restrictions. -/
lemma ic_offdiag_ae (c e : ℝ) :
    ∀ᵐ p ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hset : {p : ℝ × ℝ | ¬ (p.1 ≠ p.2)} = {p : ℝ × ℝ | p.1 = p.2} := by
    ext p; simp
  rw [hset]
  refine (Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)).2 ?_
  refine ae_of_all _ fun x => ?_
  refine measure_mono_null (t := {x}) (fun y hy => ?_) ?_
  · have hxy : x = y := hy
    exact hxy ▸ rfl
  · exact le_antisymm ((Measure.le_iff'.1 Measure.restrict_le_self) {x} |>.trans (by simp)) zero_le

/-- Integrability of the kernel majorant on `(c,e]²`. -/
lemma ic_Gb_int {c e d k1 k2 : ℝ} (hd : 0 < d) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) :
    Integrable (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then k1 else 0) +
        k2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0))
      ((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hm1 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs.measurable
  have hF1m : Measurable (fun p : ℝ × ℝ => if |p.1 - p.2| < d then k1 else 0) :=
    Measurable.ite (measurableSet_lt hm1 measurable_const) measurable_const measurable_const
  have hF2m : Measurable (fun p : ℝ × ℝ => if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0) :=
    Measurable.ite (measurableSet_le measurable_const hm1) hm1.inv measurable_const
  refine Integrable.of_bound (hF1m.add (hF2m.const_mul k2)).aestronglyMeasurable (k1 + k2 * d⁻¹)
    (ae_of_all _ fun p => ?_)
  have b1 : |(if |p.1 - p.2| < d then k1 else 0)| ≤ k1 := by
    split_ifs
    · exact le_of_eq (abs_of_nonneg hk1)
    · simp [hk1]
  have b2 : |(if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)| ≤ d⁻¹ := by
    split_ifs with h
    · rw [abs_of_nonneg (inv_nonneg.2 (abs_nonneg _))]
      exact inv_anti₀ hd h
    · simp [inv_nonneg.2 hd.le]
  calc |(if |p.1 - p.2| < d then k1 else 0) + k2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)|
      ≤ |(if |p.1 - p.2| < d then k1 else 0)| + |k2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)| :=
        abs_add_le _ _
    _ ≤ k1 + k2 * d⁻¹ := by
        rw [abs_mul, abs_of_nonneg hk2]
        exact add_le_add b1 (mul_le_mul_of_nonneg_left b2 hk2)

/-- Final arithmetic of the row bound. -/
lemma iq_arith {B K L lm q S : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hK' : K ≤ 6 * (1 + lm)) (hlm : 0 ≤ lm)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hq : 0 ≤ q)
    (hS : S ≤ 512 * B * K ^ 2 * L + 32 * B * K ^ 2 * lm * L) :
    2 * q ^ 2 * L ^ 2 + 2 * q ^ 2 * S ≤ 2 * (1 + 18432 * B) * q ^ 2 * L * (1 + lm) ^ 3 := by
  have hK2 : K ^ 2 ≤ 36 * (1 + lm) ^ 2 := by
    have := pow_le_pow_left₀ hK hK' 2
    nlinarith
  have hS' : S ≤ 18432 * B * L * (1 + lm) ^ 3 := by
    have h1 : B * K ^ 2 * L * (512 + 32 * lm) ≤ B * (36 * (1 + lm) ^ 2) * L * (512 * (1 + lm)) := by
      have hA : B * K ^ 2 * L ≤ B * (36 * (1 + lm) ^ 2) * L := by
        have := mul_le_mul_of_nonneg_left hK2 (mul_nonneg hB hL0.le)
        nlinarith
      have hB2 : 512 + 32 * lm ≤ 512 * (1 + lm) := by linarith
      exact mul_le_mul hA hB2 (by positivity) (by positivity)
    nlinarith
  have hL2 : L ^ 2 ≤ L := by nlinarith
  have h1 : L ≤ L * (1 + lm) ^ 3 := le_mul_of_one_le_right hL0.le (one_le_pow₀ (by linarith))
  have hq2 : 0 ≤ 2 * q ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left (hL2.trans h1) hq2
  have k2 := mul_le_mul_of_nonneg_left hS' hq2
  nlinarith

/-- The clamped dyadic minorant `u ↦ A_{clamp u}`, equal to `im_A` on `(c,e]`. -/
noncomputable def iq_Ac (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  im_A K φ a z z' (max c (min u e))

lemma iq_Ac_eq {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {z z' : Phase} {u : ℝ}
    (hu : u ∈ Ioc c e) : iq_Ac K φ a c e z z' u = im_A K φ a z z' u := by
  unfold iq_Ac
  rw [ic_clamp_eq hu]

lemma iq_Ac_nonneg (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (z z' : Phase) (u : ℝ) :
    0 ≤ iq_Ac K φ a c e z z' u :=
  ic_A_nonneg K φ a z z' _

lemma iq_Ac_le (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (z z' : Phase) (u : ℝ) :
    iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
  ic_A_le K φ a z z' _

/-- Joint measurability of `(u, z') ↦ A_{clamp u}(z')`, from the joint continuity of the flow on `[c,e]`. -/
lemma iq_Ac_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {K : ℕ} {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e) (z : Phase) :
    Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1) := by
  have hcW : Icc c e ⊆ paddedWindow T pad := fun u hu => (ordConnected_Ioo).out hc he hu
  have hcl : Continuous (fun p : ℝ × Phase => (max c (min p.1 e), p.2)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  have hmap : ∀ p : ℝ × Phase, (max c (min p.1 e), p.2) ∈ Icc c e ×ˢ (univ : Set Phase) :=
    fun p => ⟨⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩, mem_univ _⟩
  have hJ : ContinuousOn (fun p : ℝ × Phase => φ p.1 a p.2) (Icc c e ×ˢ univ) := im_cont_var hφ ha hcW
  have hJ2 : ContinuousOn (fun p : ℝ × Phase => φ p.1 a z) (Icc c e ×ˢ univ) :=
    im_cont_time hφ ha hcW z
  have hR : Continuous (fun p : ℝ × Phase => im_R φ a z p.2 (max c (min p.1 e))) := by
    have c1 : Continuous (fun p : ℝ × Phase => (φ (max c (min p.1 e)) a z).1) :=
      continuous_fst.comp (hJ2.comp_continuous hcl hmap)
    have c2 : Continuous (fun p : ℝ × Phase => (φ (max c (min p.1 e)) a p.2).1) :=
      continuous_fst.comp (hJ.comp_continuous hcl hmap)
    unfold im_R
    exact (c1.sub c2).norm
  unfold iq_Ac im_A
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_le hR.measurable measurable_const) measurable_const measurable_const

/-- The pointwise domination of the row integrand by the dyadic minorant. -/
lemma iq_row_dom {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK1 : 4 / d ≤ (2 : ℝ) ^ K) (hq : 0 ≤ q) {φ : ℝ → ℝ → Phase → Phase} {a c e u : ℝ} {z z' : Phase}
    (hu : u ∈ Ioc c e) :
    ‖q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖ ≤ q * (1 + iq_Ac K φ a c e z z' u) := by
  rw [iq_Ac_eq hu, norm_smul, Real.norm_of_nonneg hq]
  have hdom := ie_dom hχ hζ hε hd hK1 ((φ u a z).1 - (φ u a z').1)
  have h2 : ‖outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖ ≤ 1 + im_A K φ a z z' u := hdom
  gcongr

/-- The row bound by the mean of the minorant, pointwise in the receiver `z'`. -/
lemma iq_UI_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK1 : 4 / d ≤ (2 : ℝ) ^ K) (hq : 0 ≤ q) {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {z : Phase}
    (hce : c ≤ e) (hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1))
    (hAM : ∀ (u : ℝ) (z' : Phase), iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ iq_Ac K φ a c e z z' u) (z' : Phase) :
    ‖im_UI χ ζ ε d q φ a c e z z'‖ ≤ q * ((e - c) + ∫ u in Ioc c e, iq_Ac K φ a c e z z' u) := by
  have hpair : Measurable (fun u : ℝ => ((u, z') : ℝ × Phase)) := measurable_id.prodMk measurable_const
  have hgm : Measurable (fun u : ℝ => iq_Ac K φ a c e z z' u) := by
    have h := hAm.comp hpair
    exact h
  have hgint : IntervalIntegrable (fun u => q * (1 + iq_Ac K φ a c e z z' u)) volume c e := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hce]
    refine ic_intOn_Ioc ((measurable_const.add hgm).const_mul q) c e
      (q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))) (fun u => ?_)
    show |q * (1 + iq_Ac K φ a c e z z' u)| ≤ q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    have h0 := hA0 u z'
    have h1 := hAM u z'
    rw [abs_of_nonneg (mul_nonneg hq (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  have hbd : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc c e →
      ‖q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖ ≤ q * (1 + iq_Ac K φ a c e z z' u) :=
    ae_of_all _ fun u hu => iq_row_dom hχ hζ hε hd hK1 hq hu
  have hA_int : IntervalIntegrable (fun t => iq_Ac K φ a c e z z' t) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hce).2
      (ic_intOn_Ioc hgm c e (∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) (fun t => by
        rw [abs_of_nonneg (hA0 t z')]
        exact hAM t z'))
  have hint := intervalIntegral.norm_integral_le_of_norm_le hce hbd hgint
  unfold im_UI
  refine hint.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hA_int,
    intervalIntegral.integral_const, intervalIntegral.integral_of_le hce, smul_eq_mul, mul_one]

/-- The row mean `Y(z') = ∫_{(c,e]} A_u(z') du` is measurable in the receiver. -/
lemma iq_Y_meas {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {z : Phase}
    (hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1)) :
    Measurable (fun z' : Phase => ∫ u in Ioc c e, iq_Ac K φ a c e z z' u) := by
  have hj : Measurable (fun q : Phase × ℝ => iq_Ac K φ a c e z q.1 q.2) := by
    have h := hAm.comp (measurable_snd.prodMk measurable_fst)
    exact h
  exact (hj.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc c e))).measurable

/-- Bounds `0 ≤ Y(z') ≤ (e-c) M` for the row mean. -/
lemma iq_Y_bounds {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {z z' : Phase}
    (hce : c ≤ e) (hAm : Measurable (fun u : ℝ => iq_Ac K φ a c e z z' u))
    (hAM : ∀ u : ℝ, iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ u : ℝ, 0 ≤ iq_Ac K φ a c e z z' u) :
    0 ≤ ∫ u in Ioc c e, iq_Ac K φ a c e z z' u ∧
      ∫ u in Ioc c e, iq_Ac K φ a c e z z' u ≤ (e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun u _ => hA0 u), ?_⟩
  calc ∫ u in Ioc c e, iq_Ac K φ a c e z z' u
      ≤ ∫ _ in Ioc c e, ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
        setIntegral_mono_on (ic_intOn_Ioc hAm c e _ (fun u => by
          rw [abs_of_nonneg (hA0 u)]
          exact hAM u))
          (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc (fun u _ => hAM u)
    _ = (e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hce]

/-- The square of the row mean is integrable (bounded measurable on a probability space). -/
lemma iq_Y_sq_int {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {z : Phase} {μ : Measure Phase}
    [IsFiniteMeasure μ] (hce : c ≤ e)
    (hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1))
    (hAM : ∀ (u : ℝ) (z' : Phase), iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ iq_Ac K φ a c e z z' u) :
    Integrable (fun z' : Phase => (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2) μ := by
  refine Integrable.of_bound ((iq_Y_meas hAm).pow_const 2).aestronglyMeasurable
    (((e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) ^ 2) (ae_of_all _ fun z' => ?_)
  obtain ⟨h0, h1⟩ := iq_Y_bounds hce (hAm.comp (measurable_id.prodMk measurable_const)
    |> fun h => (by exact h : Measurable (fun u : ℝ => iq_Ac K φ a c e z z' u)))
    (hAM · z') (hA0 · z')
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 h1 2

/-- Almost everywhere on `(c,e]²` off the diagonal, the pair mean is bounded by the kernel majorant. -/
lemma iq_G_ae {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a c e d : ℝ} {K : ℕ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hd : 0 < d) (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (hl : e - c ≤ u₀) (z : Phase) :
    ∀ᵐ p ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))),
      ∫ z', iq_Ac K φ a c e z z' p.1 * iq_Ac K φ a c e z z' p.2 ∂(RepulsiveChaos.markLaw f a) ≤
        (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
          16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0) := by
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))),
      p.1 ∈ Ioc c e ∧ p.2 ∈ Ioc c e := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hp
  filter_upwards [hmem, ic_offdiag_ae c e] with p hp hne
  obtain ⟨hp1, hp2⟩ := hp
  have hfun : (fun z' => iq_Ac K φ a c e z z' p.1 * iq_Ac K φ a c e z z' p.2) =
      fun z' => im_A K φ a z z' p.1 * im_A K φ a z z' p.2 :=
    funext fun z' => by rw [iq_Ac_eq hp1, iq_Ac_eq hp2]
  rw [hfun]
  have hW : ∀ u ∈ Ioc c e, u ∈ paddedWindow T pad := fun u hu =>
    (ordConnected_Ioo).out hc he ⟨hu.1.le, hu.2⟩
  have hu₀ : |p.1 - p.2| ≤ u₀ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
  exact ic_pair_gb hf hφ hB H2 ha (hW p.1 hp1) (hW p.2 hp2) hne hu₀ hd hK2 z

/-- Algebra of the Cauchy–Schwarz step. -/
lemma iq_sq_ineq {N q L Y : ℝ} (hN : 0 ≤ N) (h : N ≤ q * (L + Y)) :
    N ^ 2 ≤ 2 * q ^ 2 * L ^ 2 + 2 * q ^ 2 * Y ^ 2 := by
  have h1 : N ^ 2 ≤ (q * (L + Y)) ^ 2 := pow_le_pow_left₀ hN h 2
  have h2 : 0 ≤ q ^ 2 * (L - Y) ^ 2 := by positivity
  nlinarith

/-- The off-diagonal kernel majorant, evaluated: `2 d k1 L + k2 · 2 log(L/d) L ≤ 512 B K² L + 32 B K² |log d| L`. -/
lemma iq_S_bound {B K d L : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hd : 0 < d) (hL : 0 < L)
    (hlog : Real.log (L / d) ≤ |Real.log d|) :
    2 * d * (256 * B * K ^ 2 / d) * L + 16 * B * K ^ 2 * (2 * Real.log (L / d)) * L ≤
      512 * B * K ^ 2 * L + 32 * B * K ^ 2 * |Real.log d| * L := by
  have h1 : 2 * d * (256 * B * K ^ 2 / d) * L = 512 * B * K ^ 2 * L := by
    field_simp
    ring
  have hc : 0 ≤ 16 * B * K ^ 2 * L := by positivity
  have h2 : 16 * B * K ^ 2 * (2 * Real.log (L / d)) * L ≤ 16 * B * K ^ 2 * (2 * |Real.log d|) * L := by
    have := mul_le_mul_of_nonneg_left (show 2 * Real.log (L / d) ≤ 2 * |Real.log d| by linarith) hc
    linarith [this]
  linarith [h1, h2]

/-- **Row second moment of the time-integrated kernel** (`ie_row_sq`): for `0 < l = e - c ≤ min(1, u₀)`
and `d ≤ l`, `∫ ‖im_UI‖² dμ ≤ C q² l (1 + |log d|)³`, with `C = 2(1 + 18432 B)` depending only on the two-time
constant `B`. -/
theorem ie_row_sq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ z : Phase,
      ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
        C * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := by
  refine ⟨2 * (1 + 18432 * B), by positivity, ?_⟩
  intro ε d q hε hd hd1 hq a c e ha hc he hce hl hl1 hdl z
  obtain ⟨K, hK1, hK2, hK3⟩ := ie_K_exists hd hd1
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hce' : c ≤ e := hce.le
  have hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1) :=
    iq_Ac_meas (K := K) hφ ha hc he hce' z
  have hAM : ∀ (u : ℝ) (z' : Phase), iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
    fun u z' => iq_Ac_le K φ a c e z z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ iq_Ac K φ a c e z z' u :=
    fun u z' => iq_Ac_nonneg K φ a c e z z' u
  have hL0 : 0 < e - c := by linarith
  -- the Fubini step: `∫ Y² dμ ≤ ∫∫ Gb`
  have hGi := ic_Gb_int (c := c) (e := e) hd (k1 := 256 * B * (K : ℝ) ^ 2 / d) (k2 := 16 * B * (K : ℝ) ^ 2)
    (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z' => iq_Ac K φ a c e z z' u)
    (fun u z' => hA0 u z') (fun u z' => hAM u z') hAm
    (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
      16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)) hGi
    (iq_G_ae hf hφ hB H2 ha hc he hd hK2 hl z)
  have hprod := ic_prod_bound (c := c) (e := e) hd hdl (k1 := 256 * B * (K : ℝ) ^ 2 / d)
    (k2 := 16 * B * (K : ℝ) ^ 2) (by positivity) (by positivity)
  have hlog : Real.log ((e - c) / d) ≤ |Real.log d| := by
    rw [Real.log_div hL0.ne' hd.ne']
    have h1 : Real.log (e - c) ≤ 0 := Real.log_nonpos hL0.le hl1
    have h2 : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hS := (hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hd hL0 hlog))
  have hUI : ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
        ∂(RepulsiveChaos.markLaw f a) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z' => by positivity)
      ((integrable_const _).add ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _))
      (ae_of_all _ fun z' => ?_)
    exact iq_sq_ineq (norm_nonneg _) (iq_UI_le hχ hζ hε hd hK1 hq hce' hAm hAM hA0 z')
  have hsplit : ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
      ∂(RepulsiveChaos.markLaw f a) =
      2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := by
    rw [integral_add (integrable_const _)
      ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _), integral_const,
      integral_const_mul]
    simp
  have key := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 hq
    (S := ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a))
    (hYsq.trans hS)
  calc ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ _ := hUI
    _ = 2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := hsplit
    _ ≤ 2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := key
