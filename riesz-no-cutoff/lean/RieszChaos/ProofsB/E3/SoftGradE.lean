module

public import RieszChaos.ProofsB.E3.SoftGradD
public import RieszChaos.ProofsB.SoftCrossBound
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.BeApplyKer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
/-- Fixed-basepoint cross-time pairing bound for the full regularised
pulled-back kernel, in all four phase orientations. -/
lemma regPulled_cross_fixed_z_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hBscore : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    (Cb Cc Cr : ℝ) (hCb0 : 0 ≤ Cb) (hCc0 : 0 ≤ Cc) (hCr0 : 0 ≤ Cr)
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
      (vlasovMeasure f 0) {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
        ENNReal.ofReal (Cb * a ^ 3))
    (hCc : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)))
    (hCr : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → R < 1 →
      ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r - r'| ^ 2 ≤ 1 →
      ∀ (b1 b2 : Bool) (z : Phase),
        ∫ z' : Phase,
            |(if b1 then regularisedPulledBackKernel 2 χ R f Φ r z' z
              else regularisedPulledBackKernel 2 χ R f Φ r z z') *
             (if b2 then regularisedPulledBackKernel 2 χ R f Φ r' z' z
              else regularisedPulledBackKernel 2 χ R f Φ r' z z')|
          ∂(vlasovMeasure f 0) ≤
          C / (R + |r - r'|) := by
  classical
  set μ0 := vlasovMeasure f 0 with hμ0def
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound (T0 := T0) (f := f) hbase hT0 hχ
  set C0 : ℝ := max Cb (max Cc Cr)
  have hC00 : 0 ≤ C0 := le_trans hCb0 (le_max_left _ _)
  set Cfull : ℝ :=
    (1 + T0) * (B ^ 2 * (1 + 2576 * C0) +
      2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2)
  refine ⟨Cfull, ?_, ?_⟩
  · have hT0nn : 0 ≤ T0 := le_of_lt hT0
    have h1 : 0 ≤ B ^ 2 * (1 + 2576 * C0) := by positivity
    have h2 : 0 ≤ 2 * (B * CE) * (B * (1 + 8 * Cb)) := by positivity
    have h3 : 0 ≤ (B * CE) ^ 2 := sq_nonneg _
    have hsum : 0 ≤ B ^ 2 * (1 + 2576 * C0) +
        2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2 := by linarith
    exact mul_nonneg (by linarith) hsum
  intro R hR0 hR1 r hr r' hr' hne hshort b1 b2 z
  have hraw_ff_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r z z') := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z z') =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw_bf_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r z' z) := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z' z) =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw'_ff_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r' z z') := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r' z z') =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw'_bf_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r' z' z) := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r' z' z) =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hfull_ff_meas : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ R f Φ r z z') := by
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r) (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ r z z') =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hfull_bf_meas : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ R f Φ r z' z) := by
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r) (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ r z' z) =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r) (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hfull'_ff_meas : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ R f Φ r' z z') := by
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r') (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ r' z z') =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r') (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hfull'_bf_meas : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ R f Φ r' z' z) := by
    have hm := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r') (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ r' z' z) =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ R f Φ r') (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  -- define the chosen orientations
  let Kr : Phase → ℝ := fun z' =>
    if b1 then regularisedPulledBackKernel 2 χ R f Φ r z' z
      else regularisedPulledBackKernel 2 χ R f Φ r z z'
  let Kr' : Phase → ℝ := fun z' =>
    if b2 then regularisedPulledBackKernel 2 χ R f Φ r' z' z
      else regularisedPulledBackKernel 2 χ R f Φ r' z z'
  let rawr : Phase → ℝ := fun z' =>
    if b1 then regRawPulledBackKernel χ R f Φ r z' z
      else regRawPulledBackKernel χ R f Φ r z z'
  let rawr' : Phase → ℝ := fun z' =>
    if b2 then regRawPulledBackKernel χ R f Φ r' z' z
      else regRawPulledBackKernel χ R f Φ r' z z'
  have hK_split : ∀ z', Kr z' = rawr z' +
      (if b1 then regCentringPulledBackKernel χ R f Φ r z' z
        else regCentringPulledBackKernel χ R f Φ r z z') := by
    intro z'
    unfold Kr rawr
    cases b1 with
    | false => exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) R r z z'
    | true => exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) R r z' z
  have hK'_split : ∀ z', Kr' z' = rawr' z' +
      (if b2 then regCentringPulledBackKernel χ R f Φ r' z' z
        else regCentringPulledBackKernel χ R f Φ r' z z') := by
    intro z'
    unfold Kr' rawr'
    cases b2 with
    | false => exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) R r' z z'
    | true => exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) R r' z' z
  have hcen_bound_r : ∀ z', |(if b1 then regCentringPulledBackKernel χ R f Φ r z' z
        else regCentringPulledBackKernel χ R f Φ r z z')| ≤ B * CE := by
    intro z'
    cases b1 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r hr (Φ r 0 z0)) (fun x => hCE R r hr x) z z'
    | true =>
        simp only [↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r hr (Φ r 0 z0)) (fun x => hCE R r hr x) z' z
  have hcen_bound_r' : ∀ z', |(if b2 then regCentringPulledBackKernel χ R f Φ r' z' z
        else regCentringPulledBackKernel χ R f Φ r' z z')| ≤ B * CE := by
    intro z'
    cases b2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r' hr' (Φ r' 0 z0)) (fun x => hCE R r' hr' x) z z'
    | true =>
        simp only [↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r' hr' (Φ r' 0 z0)) (fun x => hCE R r' hr' x) z' z
  have hraw_cross := regRaw_cross_fixed_z_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hR0 hR1 B hB0 hBscore L hL0 hTaylor
    Cb Cc Cr hCb0 hCc0 hCr0 hCb hCc hCr r hr r' hr' hne hshort b1 b2 z
  have hrawL1_r := regRaw_rowL1_orient_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hR0 hR1 B hB0 hBscore Cb hCb0 hCb r hr b1 z
  have hrawL1_r' := regRaw_rowL1_orient_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hR0 hR1 B hB0 hBscore Cb hCb0 hCb r' hr' b2 z
  -- integrability of pieces
  have hrawr_meas : Measurable rawr := by
    unfold rawr
    cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hraw_ff_meas
    · exact hraw_bf_meas
  have hrawr'_meas : Measurable rawr' := by
    unfold rawr'
    cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hraw'_ff_meas
    · exact hraw'_bf_meas
  have hKr_meas : Measurable Kr := by
    unfold Kr
    cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hfull_ff_meas
    · exact hfull_bf_meas
  have hKr'_meas : Measurable Kr' := by
    unfold Kr'
    cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hfull'_ff_meas
    · exact hfull'_bf_meas
  -- pointwise bounds and integrability
  let cr : Phase → ℝ := fun z' =>
    if b1 then regCentringPulledBackKernel χ R f Φ r z' z
      else regCentringPulledBackKernel χ R f Φ r z z'
  let cr' : Phase → ℝ := fun z' =>
    if b2 then regCentringPulledBackKernel χ R f Φ r' z' z
      else regCentringPulledBackKernel χ R f Φ r' z z'
  have hrawr_bound : ∀ z', |rawr z'| ≤ B / R ^ 2 := by
    intro z'
    unfold rawr
    cases b1 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hinner := abs_real_inner_le_norm (velocityScore f r (Φ r 0 z))
          (regularisedKernel 2 χ R (position (Φ r 0 z) - position (Φ r 0 z')))
        have h1 : |regRawPulledBackKernel χ R f Φ r z z'| ≤
            B * ‖regularisedKernel 2 χ R (position (Φ r 0 z) - position (Φ r 0 z'))‖ := by
          have hraw_eq : regRawPulledBackKernel χ R f Φ r z z' =
              ⟪velocityScore f r (Φ r 0 z),
                regularisedKernel 2 χ R (position (Φ r 0 z) - position (Φ r 0 z'))⟫_ℝ := rfl
          rw [hraw_eq]
          exact hinner.trans (mul_le_mul (hBscore r hr (Φ r 0 z)) le_rfl (norm_nonneg _) hB0)
        have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hR0
          (position (Φ r 0 z) - position (Φ r 0 z'))
        have hK2 : ‖regularisedKernel 2 χ R (position (Φ r 0 z) - position (Φ r 0 z'))‖ ≤
            (R ^ 2)⁻¹ := by
          simpa [Real.rpow_neg hR0.le, Real.rpow_natCast] using hK
        calc |regRawPulledBackKernel χ R f Φ r z z'| ≤ B * (R ^ 2)⁻¹ :=
              h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
          _ = B / R ^ 2 := by rw [div_eq_mul_inv]
    | true =>
        simp only [↓reduceIte]
        have hinner := abs_real_inner_le_norm (velocityScore f r (Φ r 0 z'))
          (regularisedKernel 2 χ R (position (Φ r 0 z') - position (Φ r 0 z)))
        have h1 : |regRawPulledBackKernel χ R f Φ r z' z| ≤
            B * ‖regularisedKernel 2 χ R (position (Φ r 0 z') - position (Φ r 0 z))‖ := by
          have hraw_eq : regRawPulledBackKernel χ R f Φ r z' z =
              ⟪velocityScore f r (Φ r 0 z'),
                regularisedKernel 2 χ R (position (Φ r 0 z') - position (Φ r 0 z))⟫_ℝ := rfl
          rw [hraw_eq]
          exact hinner.trans (mul_le_mul (hBscore r hr (Φ r 0 z')) le_rfl (norm_nonneg _) hB0)
        have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hR0
          (position (Φ r 0 z') - position (Φ r 0 z))
        have hK2 : ‖regularisedKernel 2 χ R (position (Φ r 0 z') - position (Φ r 0 z))‖ ≤
            (R ^ 2)⁻¹ := by
          simpa [Real.rpow_neg hR0.le, Real.rpow_natCast] using hK
        calc |regRawPulledBackKernel χ R f Φ r z' z| ≤ B * (R ^ 2)⁻¹ :=
              h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
          _ = B / R ^ 2 := by rw [div_eq_mul_inv]
  have hrawr'_bound : ∀ z', |rawr' z'| ≤ B / R ^ 2 := by
    intro z'
    unfold rawr'
    cases b2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hinner := abs_real_inner_le_norm (velocityScore f r' (Φ r' 0 z))
          (regularisedKernel 2 χ R (position (Φ r' 0 z) - position (Φ r' 0 z')))
        have h1 : |regRawPulledBackKernel χ R f Φ r' z z'| ≤
            B * ‖regularisedKernel 2 χ R (position (Φ r' 0 z) - position (Φ r' 0 z'))‖ := by
          have hraw_eq : regRawPulledBackKernel χ R f Φ r' z z' =
              ⟪velocityScore f r' (Φ r' 0 z),
                regularisedKernel 2 χ R (position (Φ r' 0 z) - position (Φ r' 0 z'))⟫_ℝ := rfl
          rw [hraw_eq]
          exact hinner.trans (mul_le_mul (hBscore r' hr' (Φ r' 0 z)) le_rfl (norm_nonneg _) hB0)
        have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hR0
          (position (Φ r' 0 z) - position (Φ r' 0 z'))
        have hK2 : ‖regularisedKernel 2 χ R (position (Φ r' 0 z) - position (Φ r' 0 z'))‖ ≤
            (R ^ 2)⁻¹ := by
          simpa [Real.rpow_neg hR0.le, Real.rpow_natCast] using hK
        calc |regRawPulledBackKernel χ R f Φ r' z z'| ≤ B * (R ^ 2)⁻¹ :=
              h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
          _ = B / R ^ 2 := by rw [div_eq_mul_inv]
    | true =>
        simp only [↓reduceIte]
        have hinner := abs_real_inner_le_norm (velocityScore f r' (Φ r' 0 z'))
          (regularisedKernel 2 χ R (position (Φ r' 0 z') - position (Φ r' 0 z)))
        have h1 : |regRawPulledBackKernel χ R f Φ r' z' z| ≤
            B * ‖regularisedKernel 2 χ R (position (Φ r' 0 z') - position (Φ r' 0 z))‖ := by
          have hraw_eq : regRawPulledBackKernel χ R f Φ r' z' z =
              ⟪velocityScore f r' (Φ r' 0 z'),
                regularisedKernel 2 χ R (position (Φ r' 0 z') - position (Φ r' 0 z))⟫_ℝ := rfl
          rw [hraw_eq]
          exact hinner.trans (mul_le_mul (hBscore r' hr' (Φ r' 0 z')) le_rfl (norm_nonneg _) hB0)
        have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hR0
          (position (Φ r' 0 z') - position (Φ r' 0 z))
        have hK2 : ‖regularisedKernel 2 χ R (position (Φ r' 0 z') - position (Φ r' 0 z))‖ ≤
            (R ^ 2)⁻¹ := by
          simpa [Real.rpow_neg hR0.le, Real.rpow_natCast] using hK
        calc |regRawPulledBackKernel χ R f Φ r' z' z| ≤ B * (R ^ 2)⁻¹ :=
              h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
          _ = B / R ^ 2 := by rw [div_eq_mul_inv]
  have hcr_bound : ∀ z', |cr z'| ≤ B * CE := by
    intro z'
    unfold cr
    cases b1 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r hr (Φ r 0 z0)) (fun x => hCE R r hr x) z z'
    | true =>
        simp only [↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r hr (Φ r 0 z0)) (fun x => hCE R r hr x) z' z
  have hcr'_bound : ∀ z', |cr' z'| ≤ B * CE := by
    intro z'
    unfold cr'
    cases b2 with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r' hr' (Φ r' 0 z0)) (fun x => hCE R r' hr' x) z z'
    | true =>
        simp only [↓reduceIte]
        exact abs_regCentring_le (χ := χ) (R := R) hB0 hCE0
          (fun z0 => hBscore r' hr' (Φ r' 0 z0)) (fun x => hCE R r' hr' x) z' z
  -- rewrite the chosen orientations via raw + centring
  have hKr_eq : Kr = fun z' => rawr z' + cr z' := by
    funext z'
    exact hK_split z'
  have hKr'_eq : Kr' = fun z' => rawr' z' + cr' z' := by
    funext z'
    exact hK'_split z'
  have hcr_meas : Measurable cr := by
    unfold cr
    cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
      have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
      have hcomp := hm.comp hzmap
      have hfun : (fun z' : Phase => regCentringPulledBackKernel χ R f Φ r z z') =
          fun z' => Function.uncurry (regCentringPulledBackKernel χ R f Φ r) (z, z') := by
        funext z'; rfl
      rw [hfun]; exact hcomp
    · have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
      have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
      have hcomp := hm.comp hzmap
      have hfun : (fun z' : Phase => regCentringPulledBackKernel χ R f Φ r z' z) =
          fun z' => Function.uncurry (regCentringPulledBackKernel χ R f Φ r) (z', z) := by
        funext z'; rfl
      rw [hfun]; exact hcomp
  have hcr'_meas : Measurable cr' := by
    unfold cr'
    cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
      have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
      have hcomp := hm.comp hzmap
      have hfun : (fun z' : Phase => regCentringPulledBackKernel χ R f Φ r' z z') =
          fun z' => Function.uncurry (regCentringPulledBackKernel χ R f Φ r') (z, z') := by
        funext z'; rfl
      rw [hfun]; exact hcomp
    · have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
      have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
      have hcomp := hm.comp hzmap
      have hfun : (fun z' : Phase => regCentringPulledBackKernel χ R f Φ r' z' z) =
          fun z' => Function.uncurry (regCentringPulledBackKernel χ R f Φ r') (z', z) := by
        funext z'; rfl
      rw [hfun]; exact hcomp
  -- integrability from uniform bounds
  have hBR0 : 0 ≤ B / R ^ 2 := by positivity
  have hBCE0 : 0 ≤ B * CE := mul_nonneg hB0 hCE0
  have int_bdd : ∀ (C : ℝ) {f : Phase → ℝ} (hm : Measurable f) (hC0 : 0 ≤ C)
      (hb : ∀ z', |f z'| ≤ C), Integrable f μ0 := by
    intro C f hm hC0 hb
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hb z')
  have hint_rawr : Integrable (fun z' : Phase => |rawr z'|) μ0 :=
    int_bdd (B / R ^ 2) hrawr_meas.abs hBR0 (fun z' => by
      rw [abs_abs]; exact hrawr_bound z')
  have hint_rawr' : Integrable (fun z' : Phase => |rawr' z'|) μ0 :=
    int_bdd (B / R ^ 2) hrawr'_meas.abs hBR0 (fun z' => by
      rw [abs_abs]; exact hrawr'_bound z')
  have hint_rawprod : Integrable (fun z' : Phase => |rawr z' * rawr' z'|) μ0 :=
    int_bdd ((B / R ^ 2) * (B / R ^ 2)) (hrawr_meas.mul hrawr'_meas).abs (by positivity)
      (fun z' => by
        rw [abs_abs, abs_mul]
        exact mul_le_mul (hrawr_bound z') (hrawr'_bound z') (abs_nonneg _) hBR0)
  have hint_rawr_ce : Integrable (fun z' : Phase => (B * CE) * |rawr z'|) μ0 :=
    hint_rawr.const_mul (B * CE)
  have hint_rawr'_ce : Integrable (fun z' : Phase => (B * CE) * |rawr' z'|) μ0 :=
    hint_rawr'.const_mul (B * CE)
  have hint_const : Integrable (fun _ : Phase => (B * CE) ^ 2) μ0 := integrable_const _
  have hint_major : Integrable (fun z' : Phase =>
      |rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
        (B * CE) * |rawr' z'| + (B * CE) ^ 2) μ0 :=
    ((hint_rawprod.add hint_rawr_ce).add hint_rawr'_ce).add hint_const
  have hint_LHS : Integrable (fun z' : Phase => |Kr z' * Kr' z'|) μ0 := by
    refine int_bdd ((B / R ^ 2 + B * CE) * (B / R ^ 2 + B * CE)) ((hKr_meas.mul hKr'_meas).abs) (by positivity) fun z' => ?_
    rw [abs_abs, abs_mul]
    have hrb := hrawr_bound z'
    have hcb := hcr_bound z'
    have hrb' := hrawr'_bound z'
    have hcb' := hcr'_bound z'
    have hKr_bound : |Kr z'| ≤ B / R ^ 2 + B * CE := by
      rw [hKr_eq]; simp only
      calc |rawr z' + cr z'| ≤ |rawr z'| + |cr z'| := abs_add_le _ _
        _ ≤ B / R ^ 2 + B * CE := add_le_add hrb hcb
    have hKr'_bound : |Kr' z'| ≤ B / R ^ 2 + B * CE := by
      rw [hKr'_eq]; simp only
      calc |rawr' z' + cr' z'| ≤ |rawr' z'| + |cr' z'| := abs_add_le _ _
        _ ≤ B / R ^ 2 + B * CE := add_le_add hrb' hcb'
    exact mul_le_mul hKr_bound hKr'_bound (abs_nonneg _) (add_nonneg hBR0 hBCE0)
  have hprod_point : ∀ z',
      |Kr z' * Kr' z'| ≤ |rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
        (B * CE) * |rawr' z'| + (B * CE) ^ 2 := by
    intro z'
    rw [hKr_eq, hKr'_eq]; simp only
    have hcrz := hcr_bound z'
    have hcrz' := hcr'_bound z'
    calc |(rawr z' + cr z') * (rawr' z' + cr' z')|
        = |rawr z' * rawr' z' + rawr z' * cr' z' + cr z' * rawr' z' + cr z' * cr' z'| := by ring_nf
      _ ≤ |rawr z' * rawr' z'| + |rawr z' * cr' z'| +
            |cr z' * rawr' z'| + |cr z' * cr' z'| := by
          have h1 := abs_add_le (rawr z' * rawr' z' + rawr z' * cr' z')
            (cr z' * rawr' z' + cr z' * cr' z')
          have h2 := abs_add_le (rawr z' * rawr' z') (rawr z' * cr' z')
          have h3 := abs_add_le (cr z' * rawr' z') (cr z' * cr' z')
          calc |rawr z' * rawr' z' + rawr z' * cr' z' + cr z' * rawr' z' + cr z' * cr' z'|
              = |(rawr z' * rawr' z' + rawr z' * cr' z') +
                  (cr z' * rawr' z' + cr z' * cr' z')| := by ring_nf
            _ ≤ |rawr z' * rawr' z' + rawr z' * cr' z'| +
                  |cr z' * rawr' z' + cr z' * cr' z'| := h1
            _ ≤ (|rawr z' * rawr' z'| + |rawr z' * cr' z'|) +
                  (|cr z' * rawr' z'| + |cr z' * cr' z'|) := add_le_add h2 h3
            _ = |rawr z' * rawr' z'| + |rawr z' * cr' z'| +
                  |cr z' * rawr' z'| + |cr z' * cr' z'| := by ring
      _ ≤ |rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
            (B * CE) * |rawr' z'| + (B * CE) ^ 2 := by
          have h1 : |rawr z' * cr' z'| ≤ (B * CE) * |rawr z'| := by
            rw [abs_mul]
            simpa [mul_comm] using mul_le_mul_of_nonneg_left hcrz' (abs_nonneg (rawr z'))
          have h2 : |cr z' * rawr' z'| ≤ (B * CE) * |rawr' z'| := by
            rw [abs_mul]
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              mul_le_mul_of_nonneg_left hcrz (abs_nonneg (rawr' z'))
          have h3 : |cr z' * cr' z'| ≤ (B * CE) ^ 2 := by
            rw [abs_mul]
            have := mul_le_mul hcrz hcrz' (abs_nonneg _) hBCE0
            simpa [sq, mul_assoc] using this
          have hraw_nn : 0 ≤ |rawr z'| := abs_nonneg _
          have hraw'_nn : 0 ≤ |rawr' z'| := abs_nonneg _
          nlinarith [h1, h2, h3, hraw_nn, hraw'_nn, abs_nonneg (rawr z' * rawr' z')]
  have hmono : ∫ z' : Phase, |Kr z' * Kr' z'| ∂μ0 ≤
      ∫ z' : Phase, (|rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
        (B * CE) * |rawr' z'| + (B * CE) ^ 2) ∂μ0 :=
    integral_mono_ae hint_LHS hint_major (Filter.Eventually.of_forall hprod_point)
  -- evaluate the majorant integral
  have hmaj_eq : ∫ z' : Phase,
        (|rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
          (B * CE) * |rawr' z'| + (B * CE) ^ 2) ∂μ0 =
      (∫ z' : Phase, |rawr z' * rawr' z'| ∂μ0) +
        (B * CE) * (∫ z' : Phase, |rawr z'| ∂μ0) +
        (B * CE) * (∫ z' : Phase, |rawr' z'| ∂μ0) + (B * CE) ^ 2 := by
    let f1 : Phase → ℝ := fun z' => |rawr z' * rawr' z'|
    let f2 : Phase → ℝ := fun z' => (B * CE) * |rawr z'|
    let f3 : Phase → ℝ := fun z' => (B * CE) * |rawr' z'|
    let f4 : Phase → ℝ := fun _ => (B * CE) ^ 2
    have hI1 : Integrable f1 μ0 := hint_rawprod
    have hI2 : Integrable f2 μ0 := hint_rawr_ce
    have hI3 : Integrable f3 μ0 := hint_rawr'_ce
    have hI4 : Integrable f4 μ0 := hint_const
    have e1 : ∫ z' : Phase, (f1 z' + f2 z' + f3 z' + f4 z') ∂μ0 =
        ∫ z' : Phase, ((f1 z' + f2 z') + (f3 z' + f4 z')) ∂μ0 := by
      apply integral_congr_ae; filter_upwards with z'; ring
    rw [e1]
    calc ∫ z' : Phase, ((f1 z' + f2 z') + (f3 z' + f4 z')) ∂μ0
        = ∫ z' : Phase, (f1 z' + f2 z') ∂μ0 + ∫ z' : Phase, (f3 z' + f4 z') ∂μ0 :=
          integral_add (hI1.add hI2) (hI3.add hI4)
      _ = (∫ z' : Phase, f1 z' ∂μ0 + ∫ z' : Phase, f2 z' ∂μ0) +
            (∫ z' : Phase, f3 z' ∂μ0 + ∫ z' : Phase, f4 z' ∂μ0) := by
          rw [integral_add hI1 hI2, integral_add hI3 hI4]
      _ = (∫ z' : Phase, |rawr z' * rawr' z'| ∂μ0) +
            (B * CE) * (∫ z' : Phase, |rawr z'| ∂μ0) +
            (B * CE) * (∫ z' : Phase, |rawr' z'| ∂μ0) + (B * CE) ^ 2 := by
          have hA : (∫ z' : Phase, f1 z' ∂μ0) = ∫ z' : Phase, |rawr z' * rawr' z'| ∂μ0 := rfl
          have hB' : (∫ z' : Phase, f2 z' ∂μ0) =
              (B * CE) * (∫ z' : Phase, |rawr z'| ∂μ0) := integral_const_mul _ _
          have hC : (∫ z' : Phase, f3 z' ∂μ0) =
              (B * CE) * (∫ z' : Phase, |rawr' z'| ∂μ0) := integral_const_mul _ _
          have hD : (∫ z' : Phase, f4 z' ∂μ0) = (B * CE) ^ 2 := by
            simp [f4, μ0]
          rw [hA, hB', hC, hD]
          ring
  have hbound_int : ∫ z' : Phase,
        (|rawr z' * rawr' z'| + (B * CE) * |rawr z'| +
          (B * CE) * |rawr' z'| + (B * CE) ^ 2) ∂μ0 ≤
      B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) +
        2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2 := by
    rw [hmaj_eq]
    have h1 := hraw_cross
    have h2 := hrawL1_r
    have h3 := hrawL1_r'
    have heq1 : (B * CE) * (∫ z' : Phase, |rawr z'| ∂μ0) =
        (B * CE) * (∫ z' : Phase, |rawr z'| ∂μ0) := rfl
    nlinarith [h1, h2, h3, hBCE0]
  -- convert to `Cfull / (R + |r - r'|)`
  refine hmono.trans ?_
  have hrelT : |r - r'| ≤ T0 := by
    rw [abs_le]
    constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
  have hRh : 0 < R + |r - r'| := by linarith [hR0, abs_nonneg (r - r')]
  have hfac : 1 ≤ (1 + T0) / (R + |r - r'|) := by
    rw [le_div_iff₀ hRh]
    linarith [hR1.le]
  have hCfull_ge : B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) +
        2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2 ≤
      Cfull / (R + |r - r'|) := by
    let first : ℝ := B ^ 2 * (1 + 2576 * C0)
    let other : ℝ := 2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2
    have hother0 : 0 ≤ other := by
      dsimp [other]
      positivity
    have hfac0 : 0 ≤ (1 + T0) / (R + |r - r'|) := by
      have hT0nn : 0 ≤ T0 := le_of_lt hT0
      positivity
    have hraw_eq : B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) =
        ((1 + T0) / (R + |r - r'|)) * first := by
      dsimp [first]
      field_simp [hRh.ne']
    have htail : other ≤ ((1 + T0) / (R + |r - r'|)) * other := by
      calc other = 1 * other := (one_mul _).symm
        _ ≤ ((1 + T0) / (R + |r - r'|)) * other :=
            mul_le_mul_of_nonneg_right hfac hother0
    calc B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) +
          2 * (B * CE) * (B * (1 + 8 * Cb)) + (B * CE) ^ 2
        = ((1 + T0) / (R + |r - r'|)) * first + other := by
            rw [hraw_eq]; dsimp [other]; ring
      _ ≤ ((1 + T0) / (R + |r - r'|)) * first +
            ((1 + T0) / (R + |r - r'|)) * other := add_le_add le_rfl htail
      _ = ((1 + T0) / (R + |r - r'|)) * (first + other) := by ring
      _ = Cfull / (R + |r - r'|) := by
            dsimp [Cfull, first, other]
            field_simp [hRh.ne']
            ring
  exact hbound_int.trans hCfull_ge

/-- Column `L²` bound of the regularised attraction kernel (first variable
integrated, second variable fixed). -/
lemma colL2_regRaw_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (r : ℝ) (hr : r ∈ softTimeInterval T0) (z : Phase),
        Real.sqrt (∫ w : Phase,
            (regRawPulledBackKernel χ d f Φ r w z) ^ 2 ∂(vlasovMeasure f 0)) ≤
          C / Real.sqrt d := by
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Cvis, hCvis0, hCvis⟩ := svb_visit_bound_one_time hbase hframe
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  refine ⟨B * Real.sqrt (1 + 32 * Cvis), mul_nonneg hB0 (Real.sqrt_nonneg _), ?_⟩
  intro d hd hd1 r hr z
  set μ0 := vlasovMeasure f 0 with hμ0def
  set J : ℕ := dyadCutoffIndex d hd with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd hd1
  have hpoint := regRaw_sq_pointwise_le (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1.le
    hB0 hBscore hr hJle hJge
  have hfar_sec_meas : MeasurableSet {w : Phase | 1 < relDistance Φ r (w, z)} := by
    have hcont : Continuous (fun w : Phase => relDistance Φ r (w, z)) := by
      have hbase_cont := relDistance_continuous_soft hframe hr
      exact hbase_cont.comp (continuous_id.prodMk continuous_const)
    exact hcont.measurable measurableSet_Ioi
  have hshell_sec_meas : ∀ j : ℕ, MeasurableSet
      {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) r} := by
    intro j
    exact (measurable_id.prodMk measurable_const) (measurableSet_shellSet_soft hframe hr _)
  let farI : Phase → ℝ := fun w =>
    Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p} (fun _ => (1 : ℝ)) (w, z)
  let shI : ℕ → Phase → ℝ := fun j w =>
    Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (w, z)
  let c : ℕ → ℝ := fun j => (4 : ℝ) ^ (2 * (j + 1))
  let RHS : Phase → ℝ := fun w => B ^ 2 * (farI w + ∑ j ∈ Finset.range J, c j * shI j w)
  have hfarI_meas : Measurable farI :=
    measurable_const.indicator hfar_sec_meas
  have hshI_meas : ∀ j, Measurable (shI j) :=
    fun j => measurable_const.indicator (hshell_sec_meas j)
  have hRHS_meas : AEStronglyMeasurable RHS μ0 := by
    refine (measurable_const.mul ?_).aestronglyMeasurable
    refine hfarI_meas.add (Finset.measurable_sum _ fun j _ => ?_)
    exact measurable_const.mul (hshI_meas j)
  have hRHS_nn : ∀ w, 0 ≤ RHS w := by
    intro w
    have h1 : 0 ≤ farI w := indicator_nonneg_real _
    have h2 : 0 ≤ ∑ j ∈ Finset.range J, c j * shI j w :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indicator_nonneg_real _)
    exact mul_nonneg (sq_nonneg B) (add_nonneg h1 h2)
  let Mbig : ℝ := B ^ 2 * (1 + ∑ j ∈ Finset.range J, c j)
  have hMbig0 : 0 ≤ Mbig := by
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, c j :=
      Finset.sum_nonneg fun j _ => by positivity
    exact mul_nonneg (sq_nonneg B) (by linarith)
  have hfarI_le1 : ∀ w, |farI w| ≤ 1 := by
    intro w
    have h1 : 0 ≤ farI w := indicator_nonneg_real _
    have h2 : farI w ≤ 1 := by
      by_cases hw : (w, z) ∈ {p : Phase × Phase | 1 < relDistance Φ r p}
      · simp [farI, Set.indicator_of_mem hw]
      · simp [farI, Set.indicator_of_notMem hw]
    rw [abs_of_nonneg h1]; exact h2
  have hshI_le1 : ∀ j w, |shI j w| ≤ 1 := by
    intro j w
    have h1 : 0 ≤ shI j w := indicator_nonneg_real _
    have h2 : shI j w ≤ 1 := by
      by_cases hw : (w, z) ∈ shellSet Φ (dyadRadius j) r
      · simp [shI, Set.indicator_of_mem hw]
      · simp [shI, Set.indicator_of_notMem hw]
    rw [abs_of_nonneg h1]; exact h2
  have hRHS_bound : ∀ w, |RHS w| ≤ Mbig := by
    intro w
    rw [abs_of_nonneg (hRHS_nn w)]
    unfold RHS
    have hsum_le : ∑ j ∈ Finset.range J, c j * shI j w ≤ ∑ j ∈ Finset.range J, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsj0 : 0 ≤ shI j w := indicator_nonneg_real _
      calc c j * shI j w ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left (le_of_abs_le (hshI_le1 j w)) (by positivity)
        _ = c j := mul_one _
    have hfar_le : farI w ≤ 1 := le_of_abs_le (hfarI_le1 w)
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, c j :=
      Finset.sum_nonneg fun j _ => by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg B)
  have hRHS_int : Integrable RHS μ0 :=
    Integrable.of_bound hRHS_meas Mbig (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hRHS_bound w)
  have hraw_meas : AEStronglyMeasurable
      (fun w : Phase => (regRawPulledBackKernel χ d f Φ r w z) ^ 2) μ0 := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hwmap : Measurable (fun w : Phase => (w, z)) :=
      measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun w : Phase =>
        Function.uncurry (regRawPulledBackKernel χ d f Φ r) (w, z)) :=
      hm.comp hwmap
    have hrawf_meas : Measurable (fun w : Phase =>
        regRawPulledBackKernel χ d f Φ r w z) := by
      have hfun : (fun w : Phase => regRawPulledBackKernel χ d f Φ r w z) =
          fun w => Function.uncurry (regRawPulledBackKernel χ d f Φ r) (w, z) := by
        funext w; rfl
      rw [hfun]; exact hcomp
    exact (hrawf_meas.pow_const 2).aestronglyMeasurable
  have hraw_int : Integrable
      (fun w : Phase => (regRawPulledBackKernel χ d f Φ r w z) ^ 2) μ0 := by
    refine Integrable.of_bound hraw_meas Mbig (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hpoint w z).trans (le_of_abs_le (hRHS_bound w))
  have hint_le : ∫ w : Phase, (regRawPulledBackKernel χ d f Φ r w z) ^ 2 ∂μ0 ≤
      ∫ w : Phase, RHS w ∂μ0 :=
    integral_mono_ae hraw_int hRHS_int (Filter.Eventually.of_forall fun w => hpoint w z)
  -- evaluate the majorant integral
  have hfar_int_val : ∫ w : Phase, farI w ∂μ0 =
      μ0.real {w : Phase | (w, z) ∈ {p : Phase × Phase | 1 < relDistance Φ r p}} :=
    integral_indicator_one_eq μ0 hfar_sec_meas
  have hfar_le : ∫ w : Phase, farI w ∂μ0 ≤ 1 := by
    rw [hfar_int_val]
    have hle : μ0 {w : Phase | (w, z) ∈ {p : Phase × Phase | 1 < relDistance Φ r p}} ≤ 1 := by
      rw [← measure_univ (μ := μ0)]
      exact measure_mono (Set.subset_univ _)
    calc μ0.real _ = (μ0 _).toReal := rfl
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
      _ = 1 := by simp
  have hsh_int_val : ∀ j : ℕ, ∫ w : Phase, shI j w ∂μ0 =
      μ0.real {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) r} := by
    intro j
    exact integral_indicator_one_eq μ0 (hshell_sec_meas j)
  have hsh_le : ∀ j : ℕ, ∫ w : Phase, shI j w ∂μ0 ≤ Cvis * (dyadRadius j) ^ 3 := by
    intro j
    rw [hsh_int_val j]
    have ha0 : 0 < dyadRadius j := dyadRadius_pos j
    have hmeas_le : μ0 {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) r} ≤
        ENNReal.ofReal (Cvis * (dyadRadius j) ^ 3) := by
      have hsub : {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) r} ⊆
          {w : Phase | ‖position (Φ r 0 w) - position (Φ r 0 z)‖ ≤ dyadRadius j} := by
        intro w hw
        simpa [relDistance, relPosition] using hw.2
      exact (measure_mono hsub).trans (hCvis r hr (dyadRadius j) ha0 z)
    exact measureReal_le_of_le_ofReal (by positivity) hmeas_le
  have hRHS_int_val : ∫ w : Phase, RHS w ∂μ0 =
      B ^ 2 * (∫ w : Phase, farI w ∂μ0 +
        ∑ j ∈ Finset.range J, c j * ∫ w : Phase, shI j w ∂μ0) := by
    have hfun : RHS = fun w => B ^ 2 * (farI w + ∑ j ∈ Finset.range J, c j * shI j w) := rfl
    rw [hfun, integral_const_mul]
    congr 1
    have hfarI_int : Integrable farI μ0 :=
      Integrable.of_bound hfarI_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hfarI_le1 w)
    have hsh_intble : ∀ j, Integrable (fun w : Phase => c j * shI j w) μ0 := by
      intro j
      refine Integrable.of_bound (measurable_const.mul (hshI_meas j)).aestronglyMeasurable (c j)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c j)]
      calc c j * |shI j w| ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left (hshI_le1 j w) (by positivity)
        _ = c j := mul_one _
    have hsum_int : Integrable (fun w : Phase => ∑ j ∈ Finset.range J, c j * shI j w) μ0 :=
      integrable_finsetSum (Finset.range J) (fun j _ => hsh_intble j)
    rw [integral_add hfarI_int hsum_int]
    congr 1
    rw [integral_finsetSum (Finset.range J) (fun j _ => hsh_intble j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  rw [hRHS_int_val] at hint_le
  have hsum_bound :
      ∑ j ∈ Finset.range J, c j * ∫ w : Phase, shI j w ∂μ0 ≤ 32 * Cvis / d := by
    have hterm' : ∀ j ∈ Finset.range J,
        c j * ∫ w : Phase, shI j w ∂μ0 ≤ 16 * Cvis * (dyadRadius j)⁻¹ := by
      intro j hj
      have hcj0 : 0 ≤ c j := by positivity
      calc c j * ∫ w : Phase, shI j w ∂μ0
          ≤ c j * (Cvis * (dyadRadius j) ^ 3) :=
            mul_le_mul_of_nonneg_left (hsh_le j) hcj0
        _ = Cvis * ((4 : ℝ) ^ (2 * (j + 1)) * (dyadRadius j) ^ 3) := by ring
        _ = Cvis * (16 * (dyadRadius j)⁻¹) := by rw [dyad_coef_cube j]
        _ = 16 * Cvis * (dyadRadius j)⁻¹ := by ring
    calc ∑ j ∈ Finset.range J, c j * ∫ w : Phase, shI j w ∂μ0
        ≤ ∑ j ∈ Finset.range J, 16 * Cvis * (dyadRadius j)⁻¹ :=
          Finset.sum_le_sum hterm'
      _ = 16 * Cvis * ∑ j ∈ Finset.range J, (dyadRadius j)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 16 * Cvis * (2 / d) := by
          refine mul_le_mul_of_nonneg_left (dyad_sum_inv_le hd J hJle hJge) (by positivity)
      _ = 32 * Cvis / d := by ring
  have hint_le2 : ∫ w : Phase, (regRawPulledBackKernel χ d f Φ r w z) ^ 2 ∂μ0 ≤
      B ^ 2 * (1 + 32 * Cvis / d) := by
    refine hint_le.trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add hfar_le hsum_bound) (sq_nonneg B)
    exact this
  refine (Real.sqrt_le_sqrt hint_le2).trans ?_
  have hroot : Real.sqrt (B ^ 2 * (1 + 32 * Cvis / d)) ≤
      B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := by
    have hdpos : 0 < d := hd
    have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have hnonneg : 0 ≤ B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := by positivity
    have hsq : (B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d) ^ 2 =
        B ^ 2 * ((1 + 32 * Cvis) / d) := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hdpos.ne']
    have hle : B ^ 2 * (1 + 32 * Cvis / d) ≤ B ^ 2 * ((1 + 32 * Cvis) / d) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
      have h1 : 1 ≤ 1 / d := by
        rw [le_div_iff₀ hdpos]; linarith
      calc 1 + 32 * Cvis / d ≤ 1 / d + 32 * Cvis / d := by linarith
        _ = (1 + 32 * Cvis) / d := by ring
    calc Real.sqrt (B ^ 2 * (1 + 32 * Cvis / d))
        ≤ Real.sqrt (B ^ 2 * ((1 + 32 * Cvis) / d)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d) ^ 2) := by rw [hsq]
      _ = B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := Real.sqrt_sq hnonneg
  exact hroot


end RieszChaos.ProofsB.SoftGrad
