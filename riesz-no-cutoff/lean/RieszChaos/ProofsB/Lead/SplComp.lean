module

public import RieszChaos.ProofsB.Lead.SplRow

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Pointwise `x² ≤ λ x + R` for `x ≤ C₁(1 + |u|^{-1})`, `λ = 1/δ`, with `R` the
radial majorant `4 C₁² |u|^{-2} 1_{|u| < 2 C₁ δ}`. -/
lemma spl_sq_pointwise {δ C1 : ℝ} (hδ : 0 < δ) (hC1 : 0 < C1) (hCδ : C1 * δ ≤ 1 / 2)
    (u : Pos) {x : ℝ≥0∞} (hx : x ≤ ENNReal.ofReal (C1 * (1 + ‖u‖ ^ (-(1 : ℝ))))) :
    x ^ 2 ≤ ENNReal.ofReal (1 / δ) * x +
      ENNReal.ofReal (4 * C1 ^ 2 * (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
        (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) u) := by
  by_cases h1 : x ≤ ENNReal.ofReal (1 / δ)
  · calc x ^ 2 = x * x := by ring
      _ ≤ ENNReal.ofReal (1 / δ) * x := by gcongr
      _ ≤ _ := le_self_add
  · push_neg at h1
    have hlt : ENNReal.ofReal (1 / δ) < ENNReal.ofReal (C1 * (1 + ‖u‖ ^ (-(1 : ℝ)))) :=
      lt_of_lt_of_le h1 hx
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt)
    have hG : 1 / δ < C1 * (1 + ‖u‖ ^ (-(1 : ℝ))) := hlt'.1
    have hr0 : 0 ≤ ‖u‖ := norm_nonneg u
    have hs : ‖u‖ ^ (-(1 : ℝ)) = ‖u‖⁻¹ := by rw [Real.rpow_neg_one]
    rw [hs] at hG hx
    have key1 : 1 < C1 * (1 + ‖u‖⁻¹) * δ := (div_lt_iff₀ hδ).1 hG
    have hr_pos : 0 < ‖u‖ := by
      rcases hr0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, inv_zero] at key1
        nlinarith
    have hrlt : ‖u‖ < 2 * (C1 * δ) := by
      by_contra hcon
      push_neg at hcon
      have hsr : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hr_pos.ne'
      have hs0 : 0 ≤ ‖u‖⁻¹ := inv_nonneg.mpr hr0
      have : ‖u‖⁻¹ * (2 * (C1 * δ)) ≤ ‖u‖⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hcon hs0
      nlinarith
    have hr1 : ‖u‖ ≤ 1 := by nlinarith
    have hsr : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hr_pos.ne'
    have hs1 : 1 ≤ ‖u‖⁻¹ := by nlinarith [inv_nonneg.mpr hr0]
    have hind : (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
        (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) u = ‖u‖⁻¹ ^ 2 := by
      rw [indicator_of_mem (by simpa [mem_ball_zero_iff] using hrlt)]
      rw [Real.rpow_neg hr0, Real.rpow_two, inv_pow]
    have hGle : C1 * (1 + ‖u‖⁻¹) ≤ 2 * C1 * ‖u‖⁻¹ := by nlinarith
    have hG0 : 0 ≤ C1 * (1 + ‖u‖⁻¹) := by positivity
    have hsq : (C1 * (1 + ‖u‖⁻¹)) ^ 2 ≤ 4 * C1 ^ 2 * ‖u‖⁻¹ ^ 2 := by
      have h2 : (C1 * (1 + ‖u‖⁻¹)) ^ 2 ≤ (2 * C1 * ‖u‖⁻¹) ^ 2 :=
        pow_le_pow_left₀ hG0 hGle 2
      nlinarith [h2]
    calc x ^ 2 ≤ (ENNReal.ofReal (C1 * (1 + ‖u‖⁻¹))) ^ 2 := by gcongr
      _ = ENNReal.ofReal ((C1 * (1 + ‖u‖⁻¹)) ^ 2) := (ENNReal.ofReal_pow hG0 2).symm
      _ ≤ ENNReal.ofReal (4 * C1 ^ 2 * (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
          (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) u) := by
          rw [hind]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hsq])
      _ ≤ _ := le_add_self

/-- Tonelli: `∫∫ (∫ a(w,p) a(w,p') dw) dp dp' ≤ M²` when `∫ a(w,p) dp ≤ M` for all `w`. -/
lemma spl_tonelli_sq {ν : Measure Phase} [IsProbabilityMeasure ν] {a : Phase → Phase → ℝ≥0∞}
    (hm : Measurable (fun q : Phase × Phase => a q.1 q.2)) {M : ℝ≥0∞}
    (hM : ∀ w : Phase, ∫⁻ p, a w p ∂ν ≤ M) :
    ∫⁻ z : Phase × Phase, ∫⁻ w, a w z.1 * a w z.2 ∂ν ∂(ν.prod ν) ≤ M * M := by
  have hmk : ∀ {β : Type} [MeasurableSpace β] (g h : β → Phase), Measurable g →
      Measurable h → Measurable (fun x => a (g x) (h x)) :=
    fun g h hg hh => hm.comp (hg.prodMk hh)
  have hKm : Measurable (fun w : Phase => ∫⁻ p, a w p ∂ν) := hm.lintegral_prod_right'
  have hpm : ∀ w : Phase, Measurable (fun p : Phase => a w p) := fun w =>
    hmk (fun _ : Phase => w) id measurable_const measurable_id
  have hfm : Measurable (fun q : (Phase × Phase) × Phase => a q.2 q.1.1 * a q.2 q.1.2) :=
    (hmk (fun q : (Phase × Phase) × Phase => q.2) (fun q => q.1.1) measurable_snd
      measurable_fst.fst).mul
      (hmk (fun q : (Phase × Phase) × Phase => q.2) (fun q => q.1.2) measurable_snd
      measurable_fst.snd)
  have hmG : Measurable (fun z : Phase × Phase => ∫⁻ w, a w z.1 * a w z.2 ∂ν) :=
    Measurable.lintegral_prod_right' (f := fun q : (Phase × Phase) × Phase =>
      a q.2 q.1.1 * a q.2 q.1.2) hfm
  have hz1 : ∫⁻ z : Phase × Phase, ∫⁻ w, a w z.1 * a w z.2 ∂ν ∂(ν.prod ν) =
      ∫⁻ p : Phase, ∫⁻ p' : Phase, ∫⁻ w, a w p * a w p' ∂ν ∂ν ∂ν :=
    lintegral_prod _ hmG.aemeasurable
  have hinner : ∀ p : Phase, ∫⁻ p', ∫⁻ w, a w p * a w p' ∂ν ∂ν =
      ∫⁻ w, a w p * (∫⁻ p', a w p' ∂ν) ∂ν := by
    intro p
    rw [lintegral_lintegral_swap (f := fun p' w => a w p * a w p') ?_]
    · refine lintegral_congr fun w => ?_
      exact lintegral_const_mul _ (hpm w)
    · exact ((hmk (fun q : Phase × Phase => q.2) (fun _ => p) measurable_snd
        measurable_const).mul (hmk (fun q : Phase × Phase => q.2) (fun q => q.1) measurable_snd
        measurable_fst)).aemeasurable
  have hAE : AEMeasurable (Function.uncurry (fun (p : Phase) (w : Phase) =>
      a w p * ∫⁻ p', a w p' ∂ν)) (ν.prod ν) :=
    ((hmk (fun q : Phase × Phase => q.2) (fun q => q.1) measurable_snd measurable_fst).mul
      (hKm.comp measurable_snd)).aemeasurable
  calc ∫⁻ z : Phase × Phase, ∫⁻ w, a w z.1 * a w z.2 ∂ν ∂(ν.prod ν)
      = ∫⁻ p : Phase, ∫⁻ p' : Phase, ∫⁻ w, a w p * a w p' ∂ν ∂ν ∂ν := hz1
    _ = ∫⁻ p : Phase, ∫⁻ w, a w p * (∫⁻ p', a w p' ∂ν) ∂ν ∂ν :=
        lintegral_congr fun p => hinner p
    _ = ∫⁻ w : Phase, ∫⁻ p : Phase, a w p * (∫⁻ p', a w p' ∂ν) ∂ν ∂ν :=
        lintegral_lintegral_swap hAE
    _ = ∫⁻ w : Phase, (∫⁻ p : Phase, a w p ∂ν) * (∫⁻ p', a w p' ∂ν) ∂ν :=
        lintegral_congr fun w => lintegral_mul_const _ (hpm w)
    _ ≤ ∫⁻ _w : Phase, M * M ∂ν :=
        lintegral_mono fun w => mul_le_mul' (hM w) (hM w)
    _ = M * M := by rw [lintegral_const, measure_univ, mul_one]

/-- Hilbert--Schmidt-type majorant: `A z = (∫ |L w z.1| |L w z.2| dν).toReal` with
`∫∫ A² ≤ (cr² + 32 π F C₁³) δ`. -/
lemma spl_L2 {T0 t : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (ht : t ∈ softTimeInterval T0) {F : ℝ} (hF : ∀ x : Pos, |spatialDensity f t x| ≤ F)
    [IsProbabilityMeasure (vlasovMeasure f t)] {δ C1 cr : ℝ} (hδ : 0 < δ) (hC1 : 0 < C1)
    (hCδ : C1 * δ ≤ 1 / 2) (hcr : 0 ≤ cr) (Lk : Phase → Phase → ℝ)
    (hLm : Measurable (fun q : Phase × Phase => ‖Lk q.1 q.2‖ₑ))
    (hcol : ∀ w : Phase, ∫⁻ p : Phase, ‖Lk w p‖ₑ ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal (cr * δ))
    (hcomp : ∀ᵐ z ∂((vlasovMeasure f t).prod (vlasovMeasure f t)),
      (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) ≤
        ENNReal.ofReal (C1 * (1 + ‖z.1.1 - z.2.1‖ ^ (-(1 : ℝ))))) :
    ∃ A : Phase × Phase → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ᵐ z ∂((vlasovMeasure f t).prod (vlasovMeasure f t)),
        (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) ≤
          ENNReal.ofReal (A z)) ∧
      ∫⁻ z : Phase × Phase, ENNReal.ofReal ((A z) ^ 2)
          ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤
        ENNReal.ofReal ((cr ^ 2 + 32 * Real.pi * F * C1 ^ 3) * δ) := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hfm : Measurable (fun q : (Phase × Phase) × Phase =>
      ‖Lk q.2 q.1.1‖ₑ * ‖Lk q.2 q.1.2‖ₑ) :=
    (hLm.comp (measurable_snd.prodMk measurable_fst.fst)).mul
      (hLm.comp (measurable_snd.prodMk measurable_fst.snd))
  have hGm : Measurable (fun z : Phase × Phase =>
      ∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) :=
    Measurable.lintegral_prod_right' (f := fun q : (Phase × Phase) × Phase =>
      ‖Lk q.2 q.1.1‖ₑ * ‖Lk q.2 q.1.2‖ₑ) hfm
  have hRm : Measurable (fun z : Phase × Phase => ENNReal.ofReal (4 * C1 ^ 2 *
      (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
        (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((spl_ind_measurable (C1 * δ)).comp (measurable_fst.fst.sub measurable_snd.fst)))
  have hpt := hcomp.mono fun z hz => spl_sq_pointwise hδ hC1 hCδ (z.1.1 - z.2.1) hz
  have hcrδ : 0 ≤ cr * δ := mul_nonneg hcr hδ.le
  have hT := spl_tonelli_sq (a := fun w p => ‖Lk w p‖ₑ) hLm hcol
  -- marginal bound for the radial majorant
  have hRint : ∫⁻ z : Phase × Phase, ENNReal.ofReal (4 * C1 ^ 2 *
      (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
        (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤
      ENNReal.ofReal (32 * Real.pi * F * C1 ^ 3 * δ) := by
    rw [lintegral_prod _ hRm.aemeasurable]
    have hC1δ : 0 < C1 * δ := mul_pos hC1 hδ
    have hint1 : ∀ p : Phase, ∫⁻ p', ENNReal.ofReal (4 * C1 ^ 2 *
        (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
          (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - p'.1)) ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal (F * (4 * C1 ^ 2 * (8 * Real.pi * (C1 * δ)))) := by
      intro p
      have hm : Measurable (fun x : Pos => 4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - x)) :=
        measurable_const.mul ((spl_ind_measurable (C1 * δ)).comp
          (measurable_const.sub measurable_id))
      have h0 : ∀ x : Pos, 0 ≤ 4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - x) :=
        fun x => mul_nonneg (by positivity) (spl_ind_nonneg _ _)
      have hint : Integrable (fun x : Pos => 4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - x)) :=
        ((spl_ind_integrable hC1δ).comp_sub_left p.1).const_mul _
      have hI : ∫ x : Pos, 4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - x) = 4 * C1 ^ 2 * (8 * Real.pi * (C1 * δ)) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          ((Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ)))) volume p.1, spl_ind_integral hC1δ]
      have := spl_marg_le hf ht hF _ hm h0 hint
      rw [hI] at this
      exact this
    calc ∫⁻ p : Phase, ∫⁻ p', ENNReal.ofReal (4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (p.1 - p'.1)) ∂(vlasovMeasure f t)
          ∂(vlasovMeasure f t)
        ≤ ∫⁻ _p : Phase, ENNReal.ofReal (F * (4 * C1 ^ 2 * (8 * Real.pi * (C1 * δ))))
            ∂(vlasovMeasure f t) := lintegral_mono hint1
      _ = ENNReal.ofReal (32 * Real.pi * F * C1 ^ 3 * δ) := by
          rw [lintegral_const, measure_univ, mul_one]
          congr 1
          ring
  -- main estimate
  have hsplit : ∫⁻ z : Phase × Phase, (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ
      ∂(vlasovMeasure f t)) ^ 2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤
      ∫⁻ z : Phase × Phase, (ENNReal.ofReal (1 / δ) * (∫⁻ w : Phase, ‖Lk w z.1‖ₑ *
        ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) + ENNReal.ofReal (4 * C1 ^ 2 *
        (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
          (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1)))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
    lintegral_mono_ae hpt
  have hMM : ENNReal.ofReal (1 / δ) * (ENNReal.ofReal (cr * δ) * ENNReal.ofReal (cr * δ)) =
      ENNReal.ofReal (cr ^ 2 * δ) := by
    rw [← ENNReal.ofReal_mul hcrδ, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hδ.le)]
    congr 1
    field_simp
  have hfin : ∫⁻ z : Phase × Phase, ENNReal.ofReal (4 * C1 ^ 2 *
      (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
        (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤ _ := hRint
  have hsq_le : ∀ g : ℝ≥0∞, ENNReal.ofReal ((g.toReal) ^ 2) ≤ g ^ 2 := by
    intro g
    rcases eq_or_ne g ⊤ with rfl | hg
    · simp
    · exact (by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ENNReal.ofReal_toReal hg] :
        ENNReal.ofReal ((g.toReal) ^ 2) = g ^ 2).le
  refine ⟨fun z => (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)).toReal,
    ENNReal.measurable_toReal.comp hGm, fun z => ENNReal.toReal_nonneg, ?_, ?_⟩
  · filter_upwards [hcomp] with z hz
    have hlt : (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) < ⊤ :=
      lt_of_le_of_lt hz ENNReal.ofReal_lt_top
    exact (ENNReal.ofReal_toReal hlt.ne).symm ▸ le_rfl
  · calc ∫⁻ z : Phase × Phase, ENNReal.ofReal (((∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ
            ∂(vlasovMeasure f t)).toReal) ^ 2) ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
        ≤ ∫⁻ z : Phase × Phase, (∫⁻ w : Phase, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ
            ∂(vlasovMeasure f t)) ^ 2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
          lintegral_mono fun z => hsq_le _
      _ ≤ ∫⁻ z : Phase × Phase, (ENNReal.ofReal (1 / δ) * (∫⁻ w : Phase, ‖Lk w z.1‖ₑ *
          ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) + ENNReal.ofReal (4 * C1 ^ 2 *
          (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
            (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1)))
          ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) := hsplit
      _ = ENNReal.ofReal (1 / δ) * ∫⁻ z : Phase × Phase, (∫⁻ w : Phase, ‖Lk w z.1‖ₑ *
            ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) ∂((vlasovMeasure f t).prod
            (vlasovMeasure f t)) + ∫⁻ z : Phase × Phase, ENNReal.ofReal (4 * C1 ^ 2 *
            (Metric.ball (0 : Pos) (2 * (C1 * δ))).indicator
              (fun v : Pos => ‖v‖ ^ (-(2 : ℝ))) (z.1.1 - z.2.1))
            ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
          rw [lintegral_add_right _ hRm, lintegral_const_mul _ hGm]
      _ ≤ ENNReal.ofReal (1 / δ) * (ENNReal.ofReal (cr * δ) * ENNReal.ofReal (cr * δ)) +
          ENNReal.ofReal (32 * Real.pi * F * C1 ^ 3 * δ) :=
          add_le_add (mul_le_mul_of_nonneg_left hT (by positivity)) hRint
      _ = ENNReal.ofReal ((cr ^ 2 + 32 * Real.pi * F * C1 ^ 3) * δ) := by
          rw [hMM, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end RieszChaos.ProofsB
