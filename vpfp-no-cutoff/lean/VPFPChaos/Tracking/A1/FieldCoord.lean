module

public import VPFPChaos.Tracking.A1.RadialTools
public import VPFPChaos.Tracking.A1.FieldTools

/-!
# Block A1: coordinate integral of the radial averaged Coulomb field

We compute the first coordinate of `K * ρ` at `r e₁` for a radial density `ρ` via the
spherical reduction, using the angular Coulomb-field integral. The result is
`(4π / r²) ∫₀ʳ s² ρ(s) ds`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- The angular integrand for the first component of the Coulomb field at `r e₁`. -/
noncomputable def trkA1_F0 (r s t : ℝ) : ℝ :=
  (r - s * t) * ((Real.sqrt (trkA1_u r s t)) ^ 3)⁻¹

/-- Measurability of `F0`. -/
lemma trkA1_F0_real_measurable (r : ℝ) :
    Measurable fun p : ℝ × ℝ => trkA1_F0 r p.1 p.2 := by
  have hu : Continuous fun p : ℝ × ℝ => trkA1_u r p.1 p.2 := by
    unfold trkA1_u
    fun_prop
  have hsqrt : Measurable fun p : ℝ × ℝ => Real.sqrt (trkA1_u r p.1 p.2) :=
    (Real.continuous_sqrt.comp hu).measurable
  have hnum : Continuous fun p : ℝ × ℝ => r - p.1 * p.2 := by fun_prop
  exact hnum.measurable.mul (hsqrt.pow_const 3).inv

/-- Measurability of `ofReal ∘ F0`. -/
lemma trkA1_F0_measurable (r : ℝ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (trkA1_F0 r p.1 p.2) :=
  ENNReal.measurable_ofReal.comp (trkA1_F0_real_measurable r)

/-- Measurability of `ofReal ∘ (-F0)`. -/
lemma trkA1_F0_neg_measurable (r : ℝ) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (-trkA1_F0 r p.1 p.2) :=
  ENNReal.measurable_ofReal.comp (trkA1_F0_real_measurable r).neg

/-- Strict positivity of `u` on `[-1, 1]` when `r ≠ s`. -/
lemma trkA1_u_pos_Icc {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    ∀ t ∈ Icc (-1 : ℝ) 1, 0 < trkA1_u r s t := by
  intro t ht
  unfold trkA1_u
  have hsq : 0 < (r - s) ^ 2 := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith [sub_pos.mpr h]
  have hprod : 0 < 2 * r * s := by positivity
  have hle : 2 * r * s * t ≤ 2 * r * s * 1 := by nlinarith [ht.2]
  nlinarith

/-- For an integrable function on `(-1, 1)`, the lintegral of `ofReal` is the `ofReal`
of the interval integral of its positive part. -/
lemma trkA1_lintegral_Ioo_ofReal_posPart {g : ℝ → ℝ}
    (hint : IntegrableOn g (Ioo (-1 : ℝ) 1)) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (g t) =
      ENNReal.ofReal (∫ t in (-1 : ℝ)..1, max (g t) 0) := by
  have hEq : (fun t : ℝ => ENNReal.ofReal (g t)) =
      fun t : ℝ => ENNReal.ofReal (max (g t) 0) := by
    funext t
    by_cases ht : 0 ≤ g t
    · rw [max_eq_left ht]
    · have hneg : g t ≤ 0 := le_of_not_ge ht
      rw [max_eq_right hneg, ENNReal.ofReal_of_nonpos hneg, ENNReal.ofReal_zero]
  rw [hEq]
  have hpos : IntegrableOn (fun t : ℝ => max (g t) 0) (Ioo (-1 : ℝ) 1) := by
    change Integrable (fun t : ℝ => max (g t) 0) (volume.restrict (Ioo (-1 : ℝ) 1))
    exact (show Integrable g (volume.restrict (Ioo (-1 : ℝ) 1)) from hint).pos_part
  exact trkA1_lintegral_Ioo_ofReal_eq hpos (fun t _ => le_max_right _ _)

/-- Inner angular integral for `0 < s < r`: positive part gives `2 / r²`, negative part `0`. -/
lemma trkA1_F0_inner_lt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s < r) :
    (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (trkA1_F0 r s t)) =
        ENNReal.ofReal (2 / r ^ 2) ∧
      (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-trkA1_F0 r s t)) = 0 := by
  have hne : r ≠ s := ne_of_gt hsr
  have hInt : IntegrableOn (trkA1_F0 r s) (Ioo (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (trkA1_angular_field_integrable hr hs hne)
  refine ⟨?_, ?_⟩
  · rw [trkA1_lintegral_Ioo_ofReal_posPart hInt]
    have hmax : (∫ t in (-1 : ℝ)..1, max (trkA1_F0 r s t) 0) =
        ∫ t in (-1 : ℝ)..1, trkA1_F0 r s t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hu := trkA1_u_pos_Icc hr hs hne t ht
      have hnum : 0 < r - s * t := by
        have : s * t ≤ s * 1 := by
          exact mul_le_mul_of_nonneg_left ht.2 hs.le
        nlinarith
      have hpos : 0 < trkA1_F0 r s t := by
        unfold trkA1_F0
        apply mul_pos hnum
        exact inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr hu) 3)
      rw [max_eq_left hpos.le]
    rw [hmax]
    change ENNReal.ofReal (∫ t in (-1 : ℝ)..1,
      (r - s * t) * ((Real.sqrt (trkA1_u r s t)) ^ 3)⁻¹) = ENNReal.ofReal (2 / r ^ 2)
    rw [trkA1_angular_field hr hs hne, if_pos hsr]
  · refine setLIntegral_eq_zero measurableSet_Ioo fun t ht => ?_
    have htIcc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hu := trkA1_u_pos_Icc hr hs hne t htIcc
    have hnum : 0 < r - s * t := by
      have hle : s * t ≤ s * 1 := mul_le_mul_of_nonneg_left htIcc.2 hs.le
      nlinarith
    have hpos : 0 < trkA1_F0 r s t := by
      unfold trkA1_F0
      exact mul_pos hnum (inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr hu) 3))
    simp [ENNReal.ofReal_of_nonpos (by linarith : -trkA1_F0 r s t ≤ 0)]

/-- Inner angular integral for `r < s`: the positive and negative lintegrals coincide. -/
lemma trkA1_F0_inner_gt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r < s) :
    (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (trkA1_F0 r s t)) =
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-trkA1_F0 r s t) := by
  have hne : r ≠ s := ne_of_lt hrs
  have hInt : IntegrableOn (trkA1_F0 r s) (Ioo (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (trkA1_angular_field_integrable hr hs hne)
  have hIntNeg : IntegrableOn (fun t => -trkA1_F0 r s t) (Ioo (-1 : ℝ) 1) :=
    hInt.neg
  rw [trkA1_lintegral_Ioo_ofReal_posPart hInt,
    trkA1_lintegral_Ioo_ofReal_posPart hIntNeg]
  congr 1
  have hzeroIoc : (∫ t in Ioc (-1 : ℝ) 1, trkA1_F0 r s t) = 0 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hval := trkA1_angular_field (r := r) (R := s) hr hs hne
    rw [if_neg (not_lt.mpr hrs.le)] at hval
    exact hval
  have hzero : (∫ t, trkA1_F0 r s t ∂(volume.restrict (Ioo (-1 : ℝ) 1))) = 0 := by
    change (∫ t in Ioo (-1 : ℝ) 1, trkA1_F0 r s t) = 0
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hzeroIoc
  have hIntRestr : Integrable (trkA1_F0 r s) (volume.restrict (Ioo (-1 : ℝ) 1)) := hInt
  have hdec := integral_eq_integral_pos_part_sub_integral_neg_part hIntRestr
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hd := hdec
  simp only [Real.coe_toNNReal'] at hd
  rw [hzero] at hd
  linarith

/-- At `s = r`, the negative-part angular lintegral vanishes. -/
lemma trkA1_F0_inner_self_neg {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (-trkA1_F0 r r t)) = 0 := by
  refine setLIntegral_eq_zero measurableSet_Ioo fun t ht => ?_
  have htIcc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hnum : 0 ≤ r - r * t := by
    have : r * t ≤ r * 1 := mul_le_mul_of_nonneg_left htIcc.2 hr.le
    nlinarith
  have hu : 0 ≤ trkA1_u r r t := by
    unfold trkA1_u
    have : 2 * r * r * t ≤ 2 * r * r * 1 := by
      have hpos : 0 < 2 * r * r := by positivity
      nlinarith [htIcc.2]
    nlinarith [sq_nonneg r]
  have hF : 0 ≤ trkA1_F0 r r t := by
    unfold trkA1_F0
    exact mul_nonneg hnum (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3))
  simp [ENNReal.ofReal_of_nonpos (by linarith : -trkA1_F0 r r t ≤ 0)]

/-- **First-coordinate field integral.** For a radial probability density `ρ` and `r > 0`,
`∫ ρ(y) F0(y) dy = (4π / r²) ∫₀ʳ s² ρ(s) ds`, where `F0(y) = (r - y₀) |r e₁ - y|⁻³`. -/
theorem trkA1_field0_integral {ρ : Pos → ℝ} {R : ℝ}
    (hρ : trkA1_RadialDensity ρ R) {r : ℝ} (hr : 0 < r)
    (hfint : Integrable fun y : Pos => ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖)) :
    (∫ y : Pos, ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖)) =
      (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s := by
  let hfun : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (trkA1_prof ρ s)
  let Fpos : ℝ → ℝ → ℝ≥0∞ := fun s t => ENNReal.ofReal (trkA1_F0 r s t)
  let Fneg : ℝ → ℝ → ℝ≥0∞ := fun s t => ENNReal.ofReal (-trkA1_F0 r s t)
  let f : Pos → ℝ := fun y => ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖)
  let Ppos : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (s ^ 2) * hfun s * (∫⁻ t in Ioo (-1 : ℝ) 1, Fpos s t)
  let Pneg : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (s ^ 2) * hfun s * (∫⁻ t in Ioo (-1 : ℝ) 1, Fneg s t)
  have hh_meas : Measurable hfun :=
    ENNReal.measurable_ofReal.comp hρ.prof_continuous.measurable
  have hFpos_meas : Measurable fun p : ℝ × ℝ => Fpos p.1 p.2 := trkA1_F0_measurable r
  have hFneg_meas : Measurable fun p : ℝ × ℝ => Fneg p.1 p.2 := trkA1_F0_neg_measurable r
  have hsp_pos := trkA1_lintegral_sphere (h := hfun) (F := Fpos) hh_meas hFpos_meas
  have hsp_neg := trkA1_lintegral_sphere (h := hfun) (F := Fneg) hh_meas hFneg_meas
  have hlhs_pos : (∫⁻ y : Pos, hfun ‖y‖ * Fpos ‖y‖ (y 0 / ‖y‖)) =
      ∫⁻ y : Pos, ENNReal.ofReal (f y) := by
    refine lintegral_congr fun y => ?_
    dsimp only [hfun, Fpos, f]
    rw [← hρ.prof_eq y, ← ENNReal.ofReal_mul (hρ.nonneg y)]
  have hlhs_neg : (∫⁻ y : Pos, hfun ‖y‖ * Fneg ‖y‖ (y 0 / ‖y‖)) =
      ∫⁻ y : Pos, ENNReal.ofReal (-f y) := by
    refine lintegral_congr fun y => ?_
    dsimp only [hfun, Fneg, f]
    rw [show -(ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖)) =
        ρ y * (-trkA1_F0 r ‖y‖ (y 0 / ‖y‖)) by ring]
    rw [← hρ.prof_eq y, ← ENNReal.ofReal_mul (hρ.nonneg y)]
  have hLhsPos : (∫⁻ y : Pos, ENNReal.ofReal (f y)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), Ppos s := by
    rw [← hlhs_pos, hsp_pos]
  have hLhsNeg : (∫⁻ y : Pos, ENNReal.ofReal (-f y)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), Pneg s := by
    rw [← hlhs_neg, hsp_neg]
  have hinner_pos_meas : Measurable fun s : ℝ =>
      ∫⁻ t in Ioo (-1 : ℝ) 1, Fpos s t := by
    exact (show Measurable (Function.uncurry fun s t : ℝ => Fpos s t) from hFpos_meas).lintegral_prod_right
      (ν := volume.restrict (Ioo (-1 : ℝ) 1))
  have hinner_neg_meas : Measurable fun s : ℝ =>
      ∫⁻ t in Ioo (-1 : ℝ) 1, Fneg s t := by
    exact (show Measurable (Function.uncurry fun s t : ℝ => Fneg s t) from hFneg_meas).lintegral_prod_right
      (ν := volume.restrict (Ioo (-1 : ℝ) 1))
  have hPpos_meas : Measurable Ppos :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hh_meas).mul hinner_pos_meas
  have hPneg_meas : Measurable Pneg :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul hh_meas).mul hinner_neg_meas
  have hle_inner : ∀ s : ℝ, 0 < s → Pneg s ≤ Ppos s := by
    intro s hs
    rcases lt_trichotomy s r with hlt | heq | hgt
    · have h := (trkA1_F0_inner_lt hr hs hlt).2
      have h0 : Pneg s = 0 := by
        dsimp only [Pneg, Fneg]
        rw [h, mul_zero]
      rw [h0]
      exact bot_le
    · subst heq
      have h := trkA1_F0_inner_self_neg hr
      have h0 : Pneg s = 0 := by
        dsimp only [Pneg, Fneg]
        rw [h, mul_zero]
      rw [h0]
      exact bot_le
    · have h := trkA1_F0_inner_gt hr hs hgt
      have hPeq : Pneg s = Ppos s := by
        dsimp only [Ppos, Pneg, Fpos, Fneg]
        rw [h]
      exact le_of_eq hPeq
  have hPle : Pneg ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] Ppos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hle_inner s hs
  have hf_int : Integrable f := hfint
  have hlf_fin : (∫⁻ y : Pos, ENNReal.ofReal (f y)) ≠ ⊤ :=
    (Integrable.lintegral_lt_top hf_int).ne
  have hlf_neg_fin : (∫⁻ y : Pos, ENNReal.ofReal (-f y)) ≠ ⊤ :=
    (Integrable.lintegral_lt_top hf_int.neg).ne
  have hcoeff_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by positivity
  have hLpos_fin : (∫⁻ s in Ioi (0 : ℝ), Ppos s) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _ hcoeff_ne
    rw [← hLhsPos]
    exact hlf_fin
  have hLneg_fin : (∫⁻ s in Ioi (0 : ℝ), Pneg s) ≠ ⊤ := by
    intro htop
    have htop' : ENNReal.ofReal (2 * Real.pi) * (∫⁻ s in Ioi (0 : ℝ), Pneg s) = ⊤ := by
      rw [htop, ENNReal.mul_top hcoeff_ne]
    rw [← hLhsNeg] at htop'
    exact hlf_neg_fin htop' 
  have hLle : (∫⁻ s in Ioi (0 : ℝ), Pneg s) ≤ ∫⁻ s in Ioi (0 : ℝ), Ppos s :=
    lintegral_mono_ae hPle
  have hsubL : (∫⁻ s in Ioi (0 : ℝ), Ppos s - Pneg s) =
      (∫⁻ s in Ioi (0 : ℝ), Ppos s) - ∫⁻ s in Ioi (0 : ℝ), Pneg s :=
    lintegral_sub hPneg_meas hLneg_fin hPle
  have hae_eq : (fun s : ℝ => Ppos s - Pneg s) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioo (0 : ℝ) r).indicator
        (fun s : ℝ => ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2))) := by
    have hnot_vol : ∀ᵐ s : ℝ ∂volume, s ≠ r := by
      rw [ae_iff]
      simp
    have hnot : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0 : ℝ)), s ≠ r :=
      hnot_vol.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [hnot, ae_restrict_mem measurableSet_Ioi] with s hsne hs
    rcases lt_trichotomy s r with hlt | heq | hgt
    · have hneg0 := (trkA1_F0_inner_lt hr hs hlt).2
      have hposval := (trkA1_F0_inner_lt hr hs hlt).1
      have hmem : s ∈ Ioo (0 : ℝ) r := ⟨hs, hlt⟩
      rw [Set.indicator_of_mem hmem]
      have hPneg0 : Pneg s = 0 := by
        dsimp only [Pneg, Fneg]
        rw [hneg0, mul_zero]
      rw [hPneg0, tsub_zero]
      calc Ppos s = ENNReal.ofReal (s ^ 2) * hfun s * ENNReal.ofReal (2 / r ^ 2) := by
            dsimp only [Ppos, Fpos]
            rw [hposval]
        _ = ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s) * ENNReal.ofReal (2 / r ^ 2) := by
            rw [show hfun s = ENNReal.ofReal (trkA1_prof ρ s) from rfl,
              ← ENNReal.ofReal_mul (sq_nonneg s)]
        _ = ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s))]
    · exact (hsne heq).elim
    · have hnotmem : s ∉ Ioo (0 : ℝ) r := fun hmem => not_lt.mpr hgt.le hmem.2
      rw [Set.indicator_of_notMem hnotmem]
      have heqinner := trkA1_F0_inner_gt hr hs hgt
      have hPeq : Pneg s = Ppos s := by
        dsimp only [Ppos, Pneg, Fpos, Fneg]
        rw [heqinner]
      rw [hPeq, tsub_self]
  have hLsub_eq : (∫⁻ s in Ioi (0 : ℝ), Ppos s) - ∫⁻ s in Ioi (0 : ℝ), Pneg s =
      ∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2)) := by
    rw [← hsubL]
    rw [lintegral_congr_ae hae_eq]
    change (∫⁻ s in Ioi (0 : ℝ),
      (Ioo (0 : ℝ) r).indicator
        (fun s : ℝ => ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2))) s) = _
    rw [setLIntegral_indicator measurableSet_Ioo]
    have hinter : Ioo (0 : ℝ) r ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) r := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; tauto
    rw [hinter]
  have hIntSet : (∫⁻ s in Ioo (0 : ℝ) r,
      ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2))) =
      ENNReal.ofReal ((2 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) := by
    let G : ℝ → ℝ := fun s => s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2)
    have hGcont : Continuous G := by
      refine Continuous.mul (Continuous.mul (continuous_pow 2) hρ.prof_continuous) continuous_const
    have hprof_abs_zero : ∀ s : ℝ, R < |s| → trkA1_prof ρ s = 0 := by
      intro s hs
      have hprof : trkA1_prof ρ s = ρ (s • trkA1_e1) := rfl
      rw [hprof]
      by_contra hne
      have hle := hρ.support (s • trkA1_e1) hne
      rw [norm_smul, trkA1_e1_norm, mul_one, Real.norm_eq_abs] at hle
      linarith
    have hGcs : HasCompactSupport G := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      have hR0 : 0 ≤ R := hρ.nonneg_R
      have habs : R < |s| := by
        rcases hs with h | h
        · rw [abs_of_neg (by linarith : s < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < s)]; exact h
      have hp := hprof_abs_zero s habs
      simp [G, hp]
    have hGint : Integrable G := hGcont.integrable_of_hasCompactSupport hGcs
    have hGon : IntegrableOn G (Ioo (0 : ℝ) r) := hGint.integrableOn
    have hGnn : ∀ s ∈ Ioo (0 : ℝ) r, 0 ≤ G s := by
      intro s hs
      have h2 : 0 ≤ 2 / r ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s)) h2
    rw [← ofReal_integral_eq_lintegral_ofReal hGon
      (ae_restrict_of_forall_mem measurableSet_Ioo hGnn)]
    congr 1
    change (∫ s in Ioo (0 : ℝ) r, G s) = _
    rw [← integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le hr.le]
    have hG_eq : (fun s : ℝ => G s) = fun s : ℝ => (2 / r ^ 2) * (s ^ 2 * trkA1_prof ρ s) := by
      funext s; dsimp only [G]; ring
    rw [hG_eq, intervalIntegral.integral_const_mul]
  have hdecomp := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int
  have hfin_first : (∫⁻ y : Pos, ENNReal.ofReal (f y)) ≠ ⊤ := hlf_fin
  have hfin_second : (∫⁻ y : Pos, ENNReal.ofReal (-f y)) ≠ ⊤ := hlf_neg_fin
  have hLpos_ne : (∫⁻ s in Ioi (0 : ℝ), Ppos s) ≠ ⊤ := hLpos_fin.ne
  have hLneg_ne : (∫⁻ s in Ioi (0 : ℝ), Pneg s) ≠ ⊤ := hLneg_fin
  have hLtoReal : (∫⁻ s in Ioi (0 : ℝ), Ppos s).toReal -
        (∫⁻ s in Ioi (0 : ℝ), Pneg s).toReal =
      (∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2))).toReal := by
    rw [← hLsub_eq]
    exact (ENNReal.toReal_sub_of_le hLle hLpos_ne).symm
  have hGint_nonneg : 0 ≤ (2 / r ^ 2) *
      ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hr.le fun s hs =>
      mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s)
  have htoReal_G : (∫⁻ s in Ioo (0 : ℝ) r,
        ENNReal.ofReal (s ^ 2 * trkA1_prof ρ s * (2 / r ^ 2))).toReal =
      (2 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s := by
    rw [hIntSet, ENNReal.toReal_ofReal hGint_nonneg]
  calc
    (∫ y : Pos, ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖))
        = (∫⁻ y : Pos, ENNReal.ofReal (f y)).toReal -
            (∫⁻ y : Pos, ENNReal.ofReal (-f y)).toReal := hdecomp
    _ = (ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), Ppos s).toReal -
          (ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), Pneg s).toReal := by
        rw [hLhsPos, hLhsNeg]
    _ = 2 * Real.pi * (∫⁻ s in Ioi (0 : ℝ), Ppos s).toReal -
          2 * Real.pi * (∫⁻ s in Ioi (0 : ℝ), Pneg s).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ = 2 * Real.pi * ((∫⁻ s in Ioi (0 : ℝ), Ppos s).toReal -
          (∫⁻ s in Ioi (0 : ℝ), Pneg s).toReal) := by ring
    _ = 2 * Real.pi * ((2 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) := by
        rw [hLtoReal, htoReal_G]
    _ = (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s := by ring

end VPFPChaos.Tracking.A1
