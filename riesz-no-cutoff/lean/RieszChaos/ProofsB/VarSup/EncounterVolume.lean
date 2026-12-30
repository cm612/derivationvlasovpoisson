module

public import RieszChaos.Setting.Linearised

/-! # Volume and density bounds for the encounter box -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The Lebesgue volume of the unit closed ball in position space. -/
noncomputable def varSupW : ℝ := (volume (closedBall (0 : Pos) 1)).toReal

lemma varSupW_pos : 0 < varSupW := by
  unfold varSupW
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Pos) one_pos).ne'
    measure_closedBall_lt_top.ne

lemma varSup_volume_closedBall (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (closedBall x ρ) = ENNReal.ofReal (ρ ^ 3 * varSupW) := by
  rw [Measure.addHaar_closedBall' _ _ hρ, finrank_euclideanSpace_fin, ENNReal.ofReal_mul
    (pow_nonneg hρ 3), varSupW, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

lemma varSup_volume_prod_closedBall (x y : Pos) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    volume (closedBall x ρ ×ˢ closedBall y σ : Set Phase) =
      ENNReal.ofReal (ρ ^ 3 * varSupW) * ENNReal.ofReal (σ ^ 3 * varSupW) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, varSup_volume_closedBall x hρ,
    varSup_volume_closedBall y hσ]

/-- The sheared box of encounter pairs at the crossing time. -/
def varSupBoxPair (v v' e : Pos) (δ r : ℝ) : Set (Phase × Phase) :=
  {p | ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2 - v‖ ≤ δ ∧
    ‖p.2.1 - (p.1.1 - r • e)‖ ≤ δ * r ∧ ‖p.2.2 - v'‖ ≤ δ}

lemma varSup_box_measurable (v v' e : Pos) (δ r : ℝ) :
    MeasurableSet (varSupBoxPair v v' e δ r) := by
  have hx : MeasurableSet {p : Phase × Phase | ‖p.1.1‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have hv : MeasurableSet {p : Phase × Phase | ‖p.1.2 - v‖ ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  have hx' : MeasurableSet {p : Phase × Phase | ‖p.2.1 - (p.1.1 - r • e)‖ ≤ δ * r} :=
    measurableSet_le (by fun_prop) measurable_const
  have hv' : MeasurableSet {p : Phase × Phase | ‖p.2.2 - v'‖ ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  exact hx.inter (hv.inter (hx'.inter hv'))

lemma varSup_box_volume (v v' e : Pos) {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    volume (varSupBoxPair v v' e δ r) = ENNReal.ofReal (δ ^ 9 * varSupW ^ 4 * r ^ 3) := by
  let B : Set Phase := closedBall (0 : Pos) 1 ×ˢ closedBall v δ
  have hB : MeasurableSet B :=
    isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
  have hδr : 0 ≤ δ * r := mul_nonneg hδ hr
  let sliceVolume : ℝ≥0∞ := ENNReal.ofReal ((δ * r) ^ 3 * varSupW) *
    ENNReal.ofReal (δ ^ 3 * varSupW)
  have hslices : (fun a : Phase => volume (Prod.mk a ⁻¹' varSupBoxPair v v' e δ r)) =
      B.indicator (fun _ => sliceVolume) := by
    funext a
    classical
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha]
      have hslice : Prod.mk a ⁻¹' varSupBoxPair v v' e δ r =
          closedBall (a.1 - r • e) (δ * r) ×ˢ closedBall v' δ := by
        have ha' : ‖a.1‖ ≤ 1 ∧ ‖a.2 - v‖ ≤ δ := by
          simpa [B, mem_prod, mem_closedBall, dist_eq_norm] using ha
        ext b
        simp [varSupBoxPair, ha'.1, ha'.2, mem_prod, mem_closedBall, dist_eq_norm]
      rw [hslice, varSup_volume_prod_closedBall _ _ hδr hδ]
    · rw [indicator_of_notMem ha]
      have hslice : Prod.mk a ⁻¹' varSupBoxPair v v' e δ r = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact ha (by simpa [B, mem_prod, mem_closedBall, dist_eq_norm] using And.intro hb.1 hb.2.1)
      rw [hslice, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply (varSup_box_measurable v v' e δ r),
    hslices, lintegral_indicator_const hB]
  change sliceVolume * volume B = _
  rw [show B = _ from rfl, varSup_volume_prod_closedBall _ _ zero_le_one hδ]
  dsimp only [sliceVolume]
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hδr 3) varSupW_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg zero_le_one 3) varSupW_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hδr 3) varSupW_pos.le)
      (mul_nonneg (pow_nonneg hδ 3) varSupW_pos.le))]
  congr 1
  ring

/-- Lower bound for the product of two `f_σ dz`-measures: on `A`, where both factors
of the density are at least `m`, the product measure is at least `m²` times the volume. -/
lemma varSup_pair_lower {g : Phase → ℝ} (hg : Measurable g) {m : ℝ} (_hm : 0 ≤ m)
    {A : Set (Phase × Phase)} (hA : MeasurableSet A)
    (hgA : ∀ p ∈ A, m ≤ g p.1 ∧ m ≤ g p.2) :
    ENNReal.ofReal m * (ENNReal.ofReal m * volume A) ≤
      ((volume.withDensity (fun z => ENNReal.ofReal (g z))).prod
        (volume.withDensity (fun z => ENNReal.ofReal (g z)))) A := by
  have hG : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg
  rw [prod_withDensity_left hG, withDensity_apply _ hA]
  have h1 : ∫⁻ z in A, ENNReal.ofReal m ∂((volume : Measure Phase).prod
      (volume.withDensity (fun z => ENNReal.ofReal (g z)))) ≤
      ∫⁻ z in A, ENNReal.ofReal (g z.1) ∂((volume : Measure Phase).prod
      (volume.withDensity (fun z => ENNReal.ofReal (g z)))) :=
    setLIntegral_mono' hA (fun p hp => ENNReal.ofReal_le_ofReal (hgA p hp).1)
  rw [setLIntegral_const] at h1
  refine le_trans ?_ h1
  rw [prod_withDensity_right hG, withDensity_apply _ hA]
  have h2 : ENNReal.ofReal m * volume A ≤
      ∫⁻ z in A, ENNReal.ofReal (g z.2) ∂((volume : Measure Phase).prod volume) := by
    have h3 : ∫⁻ z in A, ENNReal.ofReal m ∂((volume : Measure Phase).prod volume) ≤
        ∫⁻ z in A, ENNReal.ofReal (g z.2) ∂((volume : Measure Phase).prod volume) :=
      setLIntegral_mono' hA (fun p hp => ENNReal.ofReal_le_ofReal (hgA p hp).2)
    rwa [setLIntegral_const] at h3
  gcongr

end RieszChaos.ProofsB
