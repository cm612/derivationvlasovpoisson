module

public import ChaosF.Section3.Proofs.SharpGroup

/-! # The kernel of the sharp mean under a change of separation and of slabs (`ld_`)

For `D₀ ≤ D'` the kernel `sg_F D₀` is dominated by `sg_F D'` up to the indicator of the strip
`D₀/2 ≤ |u - u'| < D'/2`, whose area is at most `(b - a) (D' - D₀)` on a rectangle of side lengths `b - a`.
The rectangles of the enlarged test contain those of the original test, and the extra area is controlled
by the mesh. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

/-- The strip of pairs at distance in `[D₀/2, D'/2)`. -/
def ld_strip (D₀ D' : ℝ) : Set (ℝ × ℝ) := {p | D₀ / 2 ≤ |p.1 - p.2| ∧ |p.1 - p.2| < D' / 2}

lemma ld_mem_strip {D₀ D' : ℝ} {p : ℝ × ℝ} :
    p ∈ ld_strip D₀ D' ↔ D₀ / 2 ≤ |p.1 - p.2| ∧ |p.1 - p.2| < D' / 2 := Iff.rfl

lemma ld_strip_meas (D₀ D' : ℝ) : MeasurableSet (ld_strip D₀ D') := by
  unfold ld_strip
  have hm : Measurable fun p : ℝ × ℝ => |p.1 - p.2| := by fun_prop
  exact (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)

/-- Pointwise domination of the kernels: `sg_F D₀ ≤ sg_F D' + 8 D₀^{-3} 1_strip`. -/
lemma ld_kern_le {D₀ D' : ℝ} (hD₀ : 0 < D₀) (hDD : D₀ ≤ D') (p : ℝ × ℝ) :
    sg_F D₀ p ≤ sg_F D' p + (ld_strip D₀ D').indicator (fun _ => ((D₀ / 2) ^ 3)⁻¹) p := by
  unfold sg_F
  by_cases h1 : D' / 2 ≤ |p.1 - p.2|
  · have h0 : D₀ / 2 ≤ |p.1 - p.2| := by linarith
    have hn : p ∉ ld_strip D₀ D' := fun h => absurd (ld_mem_strip.1 h).2 (not_lt.2 h1)
    rw [if_pos h0, if_pos h1, Set.indicator_of_notMem hn]
    simp
  · by_cases h0 : D₀ / 2 ≤ |p.1 - p.2|
    · have hm : p ∈ ld_strip D₀ D' := ld_mem_strip.2 ⟨h0, not_le.1 h1⟩
      rw [if_pos h0, if_neg h1, Set.indicator_of_mem hm]
      have hpos : 0 < (D₀ / 2) ^ 3 := pow_pos (by linarith) 3
      have hle : ((|p.1 - p.2|) ^ 3)⁻¹ ≤ ((D₀ / 2) ^ 3)⁻¹ :=
        inv_anti₀ hpos (pow_le_pow_left₀ (by linarith) h0 3)
      linarith
    · have hn : p ∉ ld_strip D₀ D' := fun h => h0 (ld_mem_strip.1 h).1
      rw [if_neg h0, if_neg h1, Set.indicator_of_notMem hn]
      simp

/-- The slice of the strip over a fixed first coordinate `x` lies in two intervals of length `D' - D₀` in total. -/
lemma ld_slice_sub {D₀ D' x y : ℝ} (h : (x, y) ∈ ld_strip D₀ D') :
    y ∈ Icc (x - D' / 2) (x - D₀ / 2) ∪ Icc (x + D₀ / 2) (x + D' / 2) := by
  have h1 : D₀ / 2 ≤ |x - y| := (ld_mem_strip.1 h).1
  have h2 : |x - y| < D' / 2 := (ld_mem_strip.1 h).2
  rcases le_total 0 (x - y) with hxy | hxy
  · rw [abs_of_nonneg hxy] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hxy] at h1 h2
    exact Or.inr ⟨by linarith, by linarith⟩

lemma ld_slice_vol (x D₀ D' : ℝ) (hDD : D₀ ≤ D') :
    volume (Prod.mk x ⁻¹' ld_strip D₀ D') ≤ ENNReal.ofReal (D' - D₀) := by
  calc volume (Prod.mk x ⁻¹' ld_strip D₀ D')
      ≤ volume (Icc (x - D' / 2) (x - D₀ / 2) ∪ Icc (x + D₀ / 2) (x + D' / 2)) :=
        measure_mono (fun y hy => ld_slice_sub hy)
    _ ≤ volume (Icc (x - D' / 2) (x - D₀ / 2)) + volume (Icc (x + D₀ / 2) (x + D' / 2)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((x - D₀ / 2) - (x - D' / 2)) + ENNReal.ofReal ((x + D' / 2) - (x + D₀ / 2)) := by
        rw [Real.volume_Icc, Real.volume_Icc]
    _ = ENNReal.ofReal (D' - D₀) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring

lemma ld_rect_ne_top (a b c d : ℝ) : volume (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

lemma ld_rect_vol {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume (Ioc a b ×ˢ Ioc c d)).toReal = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

/-- The strip has area at most `(b - a)(D' - D₀)` on a rectangle of width `b - a`. -/
lemma ld_rect_strip_vol (a b c d D₀ D' : ℝ) (hab : a ≤ b) (hDD : D₀ ≤ D') :
    volume (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D') ≤ ENNReal.ofReal ((b - a) * (D' - D₀)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply
    ((measurableSet_Ioc.prod measurableSet_Ioc).inter (ld_strip_meas D₀ D'))]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D')) ∂volume
      ≤ ∫⁻ x, (Ioc a b).indicator (fun _ => ENNReal.ofReal (D' - D₀)) x ∂volume := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Ioc a b
        · rw [Set.indicator_of_mem hx]
          have hsub : Prod.mk x ⁻¹' (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D') ⊆ Prod.mk x ⁻¹' ld_strip D₀ D' :=
            fun y hy => hy.2
          exact (measure_mono hsub).trans (ld_slice_vol x D₀ D' hDD)
        · rw [Set.indicator_of_notMem hx]
          have hempty : Prod.mk x ⁻¹' (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D') = ∅ :=
            Set.eq_empty_iff_forall_notMem.2 fun y hy => hx hy.1.1
          rw [hempty, measure_empty]
    _ = ENNReal.ofReal (D' - D₀) * volume (Ioc a b) :=
        lintegral_indicator_const measurableSet_Ioc _
    _ = ENNReal.ofReal ((b - a) * (D' - D₀)) := by
        rw [Real.volume_Ioc, ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ b - a), mul_comm]

/-- The kernel comparison on one rectangle: `∫ sg_F D₀ ≤ ∫ sg_F D' + 8 D₀^{-3} · area(strip)`. -/
lemma ld_set_strip {D₀ D' a b c d : ℝ} (hD₀ : 0 < D₀) (hDD : D₀ ≤ D') (hab : a ≤ b) :
    (∫ p in Ioc a b ×ˢ Ioc c d, sg_F D₀ p) ≤
      (∫ p in Ioc a b ×ˢ Ioc c d, sg_F D' p) + ((D₀ / 2) ^ 3)⁻¹ * ((b - a) * (D' - D₀)) := by
  have hT : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  have hD' : 0 < D' := lt_of_lt_of_le hD₀ hDD
  have hF' : IntegrableOn (sg_F D') (Ioc a b ×ˢ Ioc c d) :=
    sg_F_integrableOn hD' _ (ld_rect_ne_top a b c d)
  have hG : IntegrableOn ((ld_strip D₀ D').indicator (fun _ => ((D₀ / 2) ^ 3)⁻¹))
      (Ioc a b ×ˢ Ioc c d) := by
    refine IntegrableOn.indicator ?_ (ld_strip_meas D₀ D')
    exact integrableOn_const (ld_rect_ne_top a b c d)
  have hF₀ : IntegrableOn (sg_F D₀) (Ioc a b ×ˢ Ioc c d) :=
    sg_F_integrableOn hD₀ _ (ld_rect_ne_top a b c d)
  calc ∫ p in Ioc a b ×ˢ Ioc c d, sg_F D₀ p
      ≤ ∫ p in Ioc a b ×ˢ Ioc c d, (sg_F D' p + (ld_strip D₀ D').indicator (fun _ => ((D₀ / 2) ^ 3)⁻¹) p) :=
        setIntegral_mono hF₀ (hF'.add hG) (fun p => ld_kern_le hD₀ hDD p)
    _ = (∫ p in Ioc a b ×ˢ Ioc c d, sg_F D' p) +
          ∫ p in Ioc a b ×ˢ Ioc c d, (ld_strip D₀ D').indicator (fun _ => ((D₀ / 2) ^ 3)⁻¹) p :=
        integral_add hF' hG
    _ ≤ _ := by
        rw [setIntegral_indicator (ld_strip_meas D₀ D'), setIntegral_const, smul_eq_mul]
        have hc0 : (0 : ℝ) ≤ ((D₀ / 2) ^ 3)⁻¹ := by positivity
        have hv : (volume.real (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D')) ≤ (b - a) * (D' - D₀) := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by linarith))
            (ld_rect_strip_vol a b c d D₀ D' hab hDD)
        have := mul_le_mul_of_nonneg_left hv hc0
        linarith [this, smul_eq_mul (a := volume.real (Ioc a b ×ˢ Ioc c d ∩ ld_strip D₀ D')) (b := ((D₀ / 2) ^ 3)⁻¹)]

/-- Enlarging a rectangle: `∫_R sg_F D' ≤ ∫_T sg_F D' + 8 D'^{-3} · (area R - area T)`. -/
lemma ld_rect_sub_int {D : ℝ} (hD : 0 < D) {a b c d a' b' c' d' : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d') :
    (∫ p in Ioc a' b' ×ˢ Ioc c' d', sg_F D p) ≤ (∫ p in Ioc a b ×ˢ Ioc c d, sg_F D p) +
      ((D / 2) ^ 3)⁻¹ * ((volume (Ioc a' b' ×ˢ Ioc c' d')).toReal - (volume (Ioc a b ×ˢ Ioc c d)).toReal) := by
  have hTR : Ioc a b ×ˢ Ioc c d ⊆ Ioc a' b' ×ˢ Ioc c' d' :=
    prod_mono (Ioc_subset_Ioc ha hb) (Ioc_subset_Ioc hc hd)
  have hT : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
  have hR : IntegrableOn (sg_F D) (Ioc a' b' ×ˢ Ioc c' d') :=
    sg_F_integrableOn hD _ (ld_rect_ne_top a' b' c' d')
  have hsplit := integral_inter_add_sdiff₀ (f := sg_F D) hT.nullMeasurableSet hR
  rw [Set.inter_eq_right.2 hTR] at hsplit
  have hdiff : (∫ p in Ioc a' b' ×ˢ Ioc c' d' \ Ioc a b ×ˢ Ioc c d, sg_F D p) ≤
      ((D / 2) ^ 3)⁻¹ * ((volume (Ioc a' b' ×ˢ Ioc c' d')).toReal - (volume (Ioc a b ×ˢ Ioc c d)).toReal) := by
    calc ∫ p in Ioc a' b' ×ˢ Ioc c' d' \ Ioc a b ×ˢ Ioc c d, sg_F D p
        ≤ ∫ _ in Ioc a' b' ×ˢ Ioc c' d' \ Ioc a b ×ˢ Ioc c d, ((D / 2) ^ 3)⁻¹ :=
          setIntegral_mono (hR.mono_set sdiff_subset)
            (integrableOn_const (ne_top_of_le_ne_top (ld_rect_ne_top a' b' c' d') (measure_mono sdiff_subset)))
            (fun p => sg_F_bdd hD p)
      _ = ((volume (Ioc a' b' ×ˢ Ioc c' d' \ Ioc a b ×ˢ Ioc c d)).toReal) * ((D / 2) ^ 3)⁻¹ := by
          rw [setIntegral_const, measureReal_def, smul_eq_mul]
      _ = _ := by
          rw [measure_diff hTR hT.nullMeasurableSet (ld_rect_ne_top _ _ _ _),
            ENNReal.toReal_sub_of_le (measure_mono hTR) (ld_rect_ne_top _ _ _ _)]
          ring
  linarith

/-- The main comparison of the integrals of the kernels on a rectangle `R` enlarged to `R'`, at
separations `D₀ ≤ D' ≤ D₀ + ε`: the error is `8 D₀^{-3} · 5ε` when the sides differ by at most `2ε`. -/
lemma ld_main_int {D₀ D' ε a b c d a' b' c' d' : ℝ} (hD₀ : 0 < D₀) (hDD : D₀ ≤ D')
    (hε : D' - D₀ ≤ ε) (hε0 : 0 ≤ ε) (hab : a ≤ b) (hcd : c ≤ d)
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d')
    (hl1 : b' - a' ≤ (b - a) + 2 * ε) (hl2 : d' - c' ≤ (d - c) + 2 * ε)
    (hb1 : b' - a' ≤ 1) (hd1 : d' - c' ≤ 1) (hb0 : b - a ≤ 1) :
    (∫ p in Ioc a' b' ×ˢ Ioc c' d', sg_F D₀ p) ≤
      (∫ p in Ioc a b ×ˢ Ioc c d, sg_F D' p) + ((D₀ / 2) ^ 3)⁻¹ * (5 * ε) := by
  have h1 := ld_set_strip (a := a') (b := b') (c := c') (d := d') hD₀ hDD (by linarith)
  have h2 := ld_rect_sub_int (D := D') (by linarith) hab hcd ha hb hc hd
  rw [ld_rect_vol (a := a') (b := b') (c := c') (d := d') (by linarith) (by linarith),
    ld_rect_vol (a := a) (b := b) (c := c) (d := d) hab hcd] at h2
  have hc0 : 0 ≤ ((D₀ / 2) ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) 3)
  have hM : ((D' / 2) ^ 3)⁻¹ ≤ ((D₀ / 2) ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
  have hM0 : 0 ≤ ((D' / 2) ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) 3)
  have hA : (b' - a') * (d' - c') - (b - a) * (d - c) ≤ 4 * ε := by
    have key : (b' - a') * (d' - c') - (b - a) * (d - c) =
        (b' - a' - (b - a)) * (d' - c') + (b - a) * ((d' - c') - (d - c)) := by ring
    rw [key]
    have e1 : (b' - a' - (b - a)) * (d' - c') ≤ (2 * ε) * (d' - c') :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e2 : (b - a) * ((d' - c') - (d - c)) ≤ (b - a) * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e3 : (2 * ε) * (d' - c') ≤ 2 * ε := mul_le_of_le_one_right (by linarith) hd1
    have e4 : (b - a) * (2 * ε) ≤ 2 * ε := mul_le_of_le_one_left (by linarith) hb0
    linarith
  have hS : (b' - a') * (D' - D₀) ≤ ε := by
    have := mul_le_mul_of_nonneg_right hb1 (by linarith : (0 : ℝ) ≤ D' - D₀)
    linarith
  have h3 : ((D' / 2) ^ 3)⁻¹ * ((b' - a') * (d' - c') - (b - a) * (d - c)) ≤
      ((D₀ / 2) ^ 3)⁻¹ * (4 * ε) := by
    calc ((D' / 2) ^ 3)⁻¹ * ((b' - a') * (d' - c') - (b - a) * (d - c))
        ≤ ((D' / 2) ^ 3)⁻¹ * (4 * ε) := mul_le_mul_of_nonneg_left hA hM0
      _ ≤ ((D₀ / 2) ^ 3)⁻¹ * (4 * ε) := mul_le_mul_of_nonneg_right hM (by linarith)
  have h4 : ((D₀ / 2) ^ 3)⁻¹ * ((b' - a') * (D' - D₀)) ≤ ((D₀ / 2) ^ 3)⁻¹ * ε :=
    mul_le_mul_of_nonneg_left hS hc0
  linarith [h1, h2, h3, h4]

end ChaosF.Proofs
