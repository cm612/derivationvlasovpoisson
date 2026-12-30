module

public import RieszChaos.ProofsB.ZeroSub.ZskRefMajorant
public import RieszChaos.ProofsB.ZeroSub.ZsbRegBound
public import RieszChaos.ProofsB.FlatPulledBackOperator

/-! # Weighted Schur bounds for the regularised physical kernel -/

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs RieszChaos.FlatM4
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

private theorem zsk_conv_add_bound {p E : ℝ} (hp : (1 / 2 : ℝ) ≤ p) (hE : 0 ≤ E)
    (hf : FlatProfile α T f)
    (hconv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ y : Phase, ENNReal.ofReal ‖rieszKernel α (x-y.1)‖ *
        ENNReal.ofReal (f t y ^ p) ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ y : Phase, ENNReal.ofReal (‖rieszKernel α (x-y.1)‖ + E) *
        ENNReal.ofReal (f t y ^ p) ≤ ENNReal.ofReal C := by
  obtain ⟨A, hA, hAc⟩ := hconv
  obtain ⟨B, hB, hBc⟩ := flat_value_rpow_integrable hf hp
  refine ⟨A + E * B, by positivity, fun t ht x => ?_⟩
  have hk : Measurable (fun y : Phase => ENNReal.ofReal ‖rieszKernel α (x-y.1)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
  have hw : Measurable (fun y : Phase => ENNReal.ofReal (f t y ^ p)) :=
    ((hf.schwartz.contDiff t ht).continuous.measurable.pow_const _).ennreal_ofReal
  have hb := ofReal_integral_eq_lintegral_ofReal (hBc t ht).1
    (Eventually.of_forall fun y => Real.rpow_nonneg (hf.nonnegative t ht y) p)
  simp_rw [ENNReal.ofReal_add (norm_nonneg _) hE, add_mul]
  have hm : Measurable (fun y : Phase => ENNReal.ofReal ‖rieszKernel α (x-y.1)‖ *
      ENNReal.ofReal (f t y ^ p)) := hk.mul hw
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← hb, ENNReal.ofReal_add hA (mul_nonneg hE hB), ENNReal.ofReal_mul hE]
  exact add_le_add (hAc t ht x) (by gcongr; exact (hBc t ht).2)

theorem zsk_ref_physical_schur (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hχ : SmoothCutoff χ) :
    ∃ Cr Cc : ℝ≥0, ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T,
      let K := regularisedLinearisedKernel α χ R f t
      (∀ x : Phase,
        ∫⁻ y : Phase, ‖K x y‖ₑ * ENNReal.ofReal (flatWeight f t y) ∂vlasovMeasure f t ≤
          (Cr : ℝ≥0∞) * ENNReal.ofReal (flatWeight f t x)) ∧
      (∀ y : Phase,
        ∫⁻ x : Phase, ‖K x y‖ₑ * ENNReal.ofReal (flatWeight f t x) ∂vlasovMeasure f t ≤
          (Cc : ℝ≥0∞) * ENNReal.ofReal (flatWeight f t y)) := by
  obtain ⟨B, E, hB, hE, hdom⟩ := zsk_ref_reg_majorant hα hf hχ
  obtain ⟨A, hA, hA'⟩ := zsk_conv_add_bound (by norm_num : (1/2 : ℝ) ≤ 3/4) hE hf
    (flat_conv_threeQuarter_bound hf hα)
  obtain ⟨C, hC, hC'⟩ := zsk_conv_add_bound (by norm_num : (1/2 : ℝ) ≤ 1/2) hE hf
    (flat_conv_half_bound hf hα)
  obtain ⟨c, hc, hwc⟩ := flatWeight_lower_bound hf
  let Cr : ℝ≥0 := ⟨B * A, by positivity⟩
  let Cc : ℝ≥0 := ⟨B * C / c, by positivity⟩
  refine ⟨Cr, Cc, fun R hR t ht => ?_⟩
  let K := regularisedLinearisedKernel α χ R f t
  let q := f t
  let w := flatWeight f t
  have hm : Measurable q := (hf.schwartz.contDiff t ht).continuous.measurable
  have hw : Measurable w := flatWeight_measurable t (hf.schwartz.contDiff t ht).continuous
  have hw0 (x : Phase) : 0 ≤ w x := (flatWeight_pos f t x (hf.nonnegative t ht x)).le
  have h34 (x : Phase) : ENNReal.ofReal (q x) * ENNReal.ofReal (w x) =
      ENNReal.ofReal (q x ^ (3/4 : ℝ)) := m2_flat_ofReal_weight_mul (hf.nonnegative t ht x)
  have h12 (x : Phase) :
      (ENNReal.ofReal (q x) * ENNReal.ofReal (w x)) * ENNReal.ofReal (w x) =
        ENNReal.ofReal (q x ^ (1/2 : ℝ)) := by
    rw [h34, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonnegative t ht x) _)]
    by_cases hx : q x = 0
    · have hx' : f t x = 0 := hx
      simp only [hx, hx', Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), zero_mul]
    · dsimp only [w, flatWeight]
      rw [ite_eq_right hx, mul_comm, m2_flat_rpow_neg_quarter_mul_three_quarter (hf.nonnegative t ht x)]
  have hd (x y : Phase) :
      ‖K x y‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal (w x) *
        ENNReal.ofReal (‖rieszKernel α (x.1-y.1)‖ + E) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (mul_nonneg hB (hw0 x))]
    exact ENNReal.ofReal_le_ofReal (hdom R hR t ht x y)
  have hKm : Measurable (Function.uncurry K) := by
    have he : regularisedPulledBackKernel α χ R f (fun _ _ x => x) t = K := rfl
    rw [← he]
    exact zsb_reg_measurable hχ hR (hf.schwartz.contDiff t ht).continuous
      (m2_flat_score_measurable hf ht) measurable_id
  constructor
  · intro x
    have hrow : Measurable (fun y : Phase => ‖K x y‖ₑ * ENNReal.ofReal (w y)) :=
      ((hKm.comp (measurable_const.prodMk measurable_id)).eNorm).mul hw.ennreal_ofReal
    change (∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (w y) ∂vlasovMeasure f t) ≤ _
    rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hrow]
    calc
      _ ≤ ∫⁻ y : Phase, (ENNReal.ofReal B * ENNReal.ofReal (w x)) *
          (ENNReal.ofReal (‖rieszKernel α (x.1-y.1)‖ + E) * ENNReal.ofReal (q y ^ (3/4 : ℝ))) := by
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (q y) * (‖K x y‖ₑ * ENNReal.ofReal (w y)) ≤ _
        dsimp only
        rw [← h34]
        calc
          _ ≤ ENNReal.ofReal (q y) * ((ENNReal.ofReal B * ENNReal.ofReal (w x) *
              ENNReal.ofReal (‖rieszKernel α (x.1-y.1)‖ + E)) * ENNReal.ofReal (w y)) := by
            gcongr
            exact hd x y
          _ = _ := by ring
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        rw [show (Cr : ℝ≥0∞) = ENNReal.ofReal (B * A) by rw [ENNReal.coe_nnreal_eq]; rfl]
        rw [ENNReal.ofReal_mul hB, mul_right_comm (ENNReal.ofReal B)]
        gcongr
        exact hA' t ht x.1
  · intro y
    have hcol : Measurable (fun x : Phase => ‖K x y‖ₑ * ENNReal.ofReal (w x)) :=
      ((hKm.comp (measurable_id.prodMk measurable_const)).eNorm).mul hw.ennreal_ofReal
    change (∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (w x) ∂vlasovMeasure f t) ≤ _
    rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hcol]
    calc
      _ ≤ ∫⁻ x : Phase, ENNReal.ofReal B *
          (ENNReal.ofReal (‖rieszKernel α (y.1-x.1)‖ + E) * ENNReal.ofReal (q x ^ (1/2 : ℝ))) := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (q x) * (‖K x y‖ₑ * ENNReal.ofReal (w x)) ≤ _
        dsimp only
        rw [← h12, be_K_norm_comm α y.1]
        calc
          _ ≤ ENNReal.ofReal (q x) * ((ENNReal.ofReal B * ENNReal.ofReal (w x) *
              ENNReal.ofReal (‖rieszKernel α (x.1-y.1)‖ + E)) * ENNReal.ofReal (w x)) := by
            gcongr
            exact hd x y
          _ = _ := by ring
      _ ≤ ENNReal.ofReal (B * C) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hB]
        gcongr
        exact hC' t ht y.1
      _ ≤ _ := by
        rw [show (Cc : ℝ≥0∞) = ENNReal.ofReal (B * C / c) by rw [ENNReal.coe_nnreal_eq]; rfl]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (B * C / c) * c := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hwc t ht y) (by positivity)

#print axioms zsk_ref_physical_schur

end RieszChaos.ProofsB
