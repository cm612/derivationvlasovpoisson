module

public import RieszChaos.ProofsB.N2Force.N2ForceMajorant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# N2: force-weighted time-integrated and uniform bounds

This file contains the time-integration step for force-weighted interval
integrals, the fixed-scale force-weighted bounds for `A`, `LU` and `∂_v A`
in both directions, and their assembly over a compact shell family.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Force-weighted `L¹` bound in both directions, with genuine integrability. -/
def ForceWeightedL1Bound (α : ℝ) {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Phase) (F : Phase → Phase → E) (b : ℝ) : Prop :=
  (∀ z : Phase, Integrable (fun w : Phase => forceWeight α z w * ‖F z w‖) μ) ∧
    (∀ w : Phase, Integrable (fun z : Phase => forceWeight α z w * ‖F z w‖) μ) ∧
      (∀ z : Phase, (∫ w : Phase, forceWeight α z w * ‖F z w‖ ∂μ) ≤ b) ∧
        (∀ w : Phase, (∫ z : Phase, forceWeight α z w * ‖F z w‖ ∂μ) ≤ b)

/-- Integrate a pointwise integral majorant against a weight, by Tonelli and a
uniform bound on the weighted phase integral. -/
lemma weighted_integral_majorant_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {L : ℝ} (hL0 : 0 < L)
    {W : Phase → ℝ} (hW0 : ∀ x : Phase, 0 ≤ W x) (hWint : Integrable W μ)
    {F : Phase → ℝ} (hFint : Integrable (fun x : Phase => W x * F x) μ)
    {M : ℝ → Phase → ℝ} (hM0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ x : Phase, 0 ≤ M u x)
    (hMprod_int : Integrable (fun q : ℝ × Phase => W q.2 * M q.1 q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) L)).prod μ))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, φ u ≤ 1)
    (hF_le : ∀ x : Phase, W x * F x ≤
      ∫ u : ℝ, φ u * (W x * M u x) ∂(volume.restrict (Set.Ioc (0 : ℝ) L)))
    {R : ℝ → ℝ} (hRint : Integrable R (volume.restrict (Set.Ioc (0 : ℝ) L)))
    (hpt : ∀ u ∈ Set.Ioc (0 : ℝ) L,
      (∫ x : Phase, W x * M u x ∂μ) ≤ R u) :
    (∫ x : Phase, W x * F x ∂μ) ≤
      ∫ u : ℝ, φ u * R u ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  let Tv : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) L)
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl, isFiniteMeasure_restrict,
      Real.volume_Ioc]
    simp
  have hmem : ∀ᵐ q ∂(Tv.prod μ), q.1 ∈ Set.Ioc (0 : ℝ) L := by
    have hEq : Tv.prod μ = (volume.prod μ).restrict (Set.Ioc (0 : ℝ) L ×ˢ (Set.univ : Set Phase)) := by
      dsimp only [Tv]
      rw [← Measure.prod_restrict (μ := volume) (ν := μ) (s := Set.Ioc (0 : ℝ) L)
        (t := Set.univ)]
      simp
    rw [hEq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
    exact hq.1
  have hφ_prod_meas : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.1) (Tv.prod μ) :=
    (hφ_cont.measurable.comp measurable_fst).aestronglyMeasurable
  have hφ_prod_bound : ∀ᵐ q ∂(Tv.prod μ), ‖φ q.1‖ ≤ 1 := by
    filter_upwards [hmem] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 q.1 hq)]
    exact hφ1 q.1 hq
  have hφWM_int : Integrable (fun q : ℝ × Phase => φ q.1 * (W q.2 * M q.1 q.2))
      (Tv.prod μ) := by
    simpa [Tv] using hMprod_int.bdd_mul hφ_prod_meas hφ_prod_bound
  have hF_le' : ∀ x : Phase, W x * F x ≤
      ∫ u : ℝ, φ u * (W x * M u x) ∂Tv := by
    simpa [Tv] using hF_le
  have hInt_rhs : Integrable
      (fun x : Phase => ∫ u : ℝ, φ u * (W x * M u x) ∂Tv) μ := by
    simpa only [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      hφWM_int.integral_prod_right
  have hmono := integral_mono hFint hInt_rhs hF_le'
  refine hmono.trans ?_
  have hswap : (∫ x : Phase, ∫ u : ℝ, φ u * (W x * M u x) ∂Tv ∂μ) =
      ∫ u : ℝ, ∫ x : Phase, φ u * (W x * M u x) ∂μ ∂Tv := by
    let f : ℝ × Phase → ℝ := fun q => φ q.1 * (W q.2 * M q.1 q.2)
    have h1 := MeasureTheory.integral_prod_symm f hφWM_int
    have h2 := MeasureTheory.integral_prod f hφWM_int
    exact h1.symm.trans h2
  rw [hswap]
  have hφR_int : Integrable (fun u : ℝ => φ u * R u) Tv := by
    have hb : ∀ᵐ u ∂Tv, ‖φ u‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
      exact hφ1 u hu
    have hmeasφ : AEStronglyMeasurable (fun u : ℝ => φ u) Tv := hφ_cont.aestronglyMeasurable
    have hmul := hRint.bdd_mul hmeasφ hb
    refine hmul.congr ?_
    filter_upwards with u
    ring
  have hleft_int : Integrable (fun u : ℝ => ∫ x : Phase, φ u * (W x * M u x) ∂μ) Tv := by
    simpa only [Function.comp_def] using hφWM_int.integral_prod_left
  refine integral_mono_ae hleft_int hφR_int ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L)),
    hMprod_int.prod_right_ae] with u hu hMi
  have hphi_int : Integrable (fun x : Phase => W x * M u x) μ := by simpa [Tv] using hMi
  calc (∫ x : Phase, φ u * (W x * M u x) ∂μ)
      = φ u * (∫ x : Phase, W x * M u x ∂μ) := by rw [integral_const_mul]
    _ ≤ φ u * R u := mul_le_mul_of_nonneg_left (hpt u hu) (hφ0 u hu)

/-- Bound the time integral of `(1 - u/L) u (a + u)^{-2+d}` by
`a^d + log(1/a)`. -/
lemma integral_one_sub_div_mul_rpow_le
    {a d L : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hL0 : 0 < L) (haL : a ≤ L) (hL1 : L ≤ 1) :
    (∫ u : ℝ in (0 : ℝ)..L, (1 - u / L) * u * (a + u) ^ (-2 + d)) ≤
      a ^ d + Real.log (1 / a) := by
  have hrneg : -2 + d < 0 := by linarith
  let f : ℝ → ℝ := fun u => (1 - u / L) * u * (a + u) ^ (-2 + d)
  have hcont_a : ContinuousOn (fun u : ℝ => (a + u) ^ (-2 + d)) (Set.Icc (0 : ℝ) a) := by
    refine ((continuous_const.add continuous_id).continuousOn).rpow_const ?_
    intro u hu
    left
    change a + u ≠ 0
    exact ne_of_gt (by linarith [ha, show 0 ≤ u from hu.1])
  have hcont_L : ContinuousOn (fun u : ℝ => (a + u) ^ (-2 + d)) (Set.Icc (a : ℝ) L) := by
    refine ((continuous_const.add continuous_id).continuousOn).rpow_const ?_
    intro u hu
    left
    change a + u ≠ 0
    exact ne_of_gt (by linarith [ha, show a ≤ u from hu.1])
  have hcont_fa : ContinuousOn f (Set.Icc (0 : ℝ) a) := by
    dsimp only [f]
    exact ((continuous_const.sub (continuous_id.div_const L)).continuousOn.mul continuousOn_id).mul
      hcont_a
  have hcont_fL : ContinuousOn f (Set.Icc (a : ℝ) L) := by
    dsimp only [f]
    exact ((continuous_const.sub (continuous_id.div_const L)).continuousOn.mul continuousOn_id).mul
      hcont_L
  have hint_a : IntervalIntegrable f volume (0 : ℝ) a :=
    hcont_fa.intervalIntegrable_of_Icc ha.le
  have hint_L : IntervalIntegrable f volume a L :=
    hcont_fL.intervalIntegrable_of_Icc haL
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_a hint_L
  have hbound_a : (∫ u : ℝ in (0 : ℝ)..a, f u) ≤ a ^ d := by
    let g : ℝ → ℝ := fun u => u * a ^ (-2 + d)
    have hg_cont : Continuous g := continuous_id.mul continuous_const
    have hg_int : IntervalIntegrable g volume (0 : ℝ) a := hg_cont.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on ha.le hint_a hg_int (fun u hu => ?_)
    · refine hmono.trans ?_
      have hval : (∫ u : ℝ in (0 : ℝ)..a, g u) = a ^ 2 / 2 * a ^ (-2 + d) := by
        dsimp only [g]
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      rw [hval]
      have hadd : a ^ (2 : ℝ) * a ^ (-2 + d) = a ^ d := by
        rw [← Real.rpow_add ha]
        congr 1
        ring
      have ha2 : a ^ 2 = a ^ (2 : ℝ) := (Real.rpow_natCast a 2).symm
      calc a ^ 2 / 2 * a ^ (-2 + d) = (a ^ (2 : ℝ) * a ^ (-2 + d)) / 2 := by
            rw [ha2]; ring
        _ = a ^ d / 2 := by rw [hadd]
        _ ≤ a ^ d := by
            have hnn : 0 ≤ a ^ d := Real.rpow_nonneg ha.le d
            linarith
    · dsimp only [f, g]
      have hu0 : 0 ≤ u := hu.1
      have h1 : 1 - u / L ≤ 1 := by
        have : 0 ≤ u / L := div_nonneg hu0 hL0.le
        linarith
      have h2 : (a + u) ^ (-2 + d) ≤ a ^ (-2 + d) := by
        have hle : a ≤ a + u := by linarith
        exact Real.rpow_le_rpow_of_nonpos ha hle hrneg.le
      have hleft : (1 - u / L) * u ≤ u := by
        nlinarith [hu0, h1]
      calc (1 - u / L) * u * (a + u) ^ (-2 + d)
          ≤ u * (a + u) ^ (-2 + d) :=
            mul_le_mul_of_nonneg_right hleft (Real.rpow_nonneg (by linarith) _)
        _ ≤ u * a ^ (-2 + d) :=
            mul_le_mul_of_nonneg_left h2 hu0
  have hbound_L : (∫ u : ℝ in a..L, f u) ≤ Real.log (1 / a) := by
    have hinv_cont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc (a : ℝ) L) := by
      refine ContinuousOn.inv₀ continuousOn_id ?_
      intro u hu
      have : a ≤ u := hu.1
      linarith
    have hinv_int : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a L :=
      hinv_cont.intervalIntegrable_of_Icc haL
    have hmono := intervalIntegral.integral_mono_on haL hint_L hinv_int (fun u hu => ?_)
    · refine hmono.trans ?_
      rw [integral_inv_of_pos ha hL0]
      refine Real.log_le_log (by positivity) ?_
      gcongr
    · dsimp only [f]
      have hau : 0 < a + u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith [hu.1]
      have h1 : 1 - u / L ≤ 1 := by
        have : 0 ≤ u / L := div_nonneg hu0.le hL0.le
        linarith
      have hle : u ≤ a + u := by linarith
      have h2 : (a + u) ^ (-2 + d) ≤ u ^ (-2 + d) :=
        Real.rpow_le_rpow_of_nonpos hu0 hle hrneg.le
      have h4 : u * u ^ (-2 + d) = u ^ (-1 + d) := by
        calc u * u ^ (-2 + d) = u ^ (1 : ℝ) * u ^ (-2 + d) := by rw [Real.rpow_one]
          _ = u ^ ((1 : ℝ) + (-2 + d)) := (Real.rpow_add hu0 (1 : ℝ) (-2 + d)).symm
          _ = u ^ (-1 + d) := by congr 1; ring
      calc (1 - u / L) * u * (a + u) ^ (-2 + d)
          ≤ (1 * u) * u ^ (-2 + d) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hu0.le) h2
              (Real.rpow_nonneg hau.le (-2 + d)) (by positivity)
        _ = u ^ (-1 + d) := by rw [one_mul, h4]
        _ ≤ u ^ (-1 : ℝ) := by
            have hu1 : u ≤ 1 := le_trans hu.2 hL1
            have hexp : (-1 : ℝ) ≤ -1 + d := by linarith [hd0]
            exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hexp
        _ = u⁻¹ := by rw [Real.rpow_neg_one]
  calc (∫ u : ℝ in (0 : ℝ)..L, f u)
      = (∫ u : ℝ in (0 : ℝ)..a, f u) + ∫ u : ℝ in a..L, f u := hsplit.symm
    _ ≤ a ^ d + Real.log (1 / a) := add_le_add hbound_a hbound_L

/-- Sharp time integral of `(a + u)^{-2+d}` on `[0, L]`. -/
lemma integral_shifted_rpow_le {a d L : ℝ} (ha : 0 < a) (hd : d < 1) (hL : 0 < L) :
    (∫ u : ℝ in (0 : ℝ)..L, (a + u) ^ (-2 + d)) ≤ a ^ (-1 + d) / (1 - d) := by
  let r : ℝ := -2 + d
  have hrne : r ≠ -1 := by dsimp only [r]; linarith
  have hnotmem : (0 : ℝ) ∉ [[a, a + L]] := by
    rw [uIcc_of_le (by linarith)]
    intro h
    have h0 : a ≤ 0 := h.1
    linarith
  have hr1 : r + 1 = -1 + d := by dsimp only [r]; ring
  have hr1neg : r + 1 < 0 := by rw [hr1]; linarith
  have hshift : (∫ u : ℝ in (0 : ℝ)..L, (a + u) ^ (-2 + d)) =
      ∫ x : ℝ in a..a + L, x ^ r := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := L)
      (f := fun x : ℝ => x ^ r) a
    simpa [r, zero_add, add_comm] using h
  have hval : (∫ x : ℝ in a..a + L, x ^ r) =
      ((a + L) ^ (r + 1) - a ^ (r + 1)) / (r + 1) :=
    integral_rpow (Or.inr ⟨hrne, hnotmem⟩)
  have hmono : (a + L) ^ (r + 1) ≤ a ^ (r + 1) :=
    Real.rpow_le_rpow_of_nonpos ha (by linarith) hr1neg.le
  have hpos_den : 0 < 1 - d := by linarith
  have hrewrite : ((a + L) ^ (r + 1) - a ^ (r + 1)) / (r + 1) =
      (a ^ (r + 1) - (a + L) ^ (r + 1)) / (1 - d) := by
    have hden : r + 1 = -(1 - d) := by rw [hr1]; ring
    rw [hden]
    field_simp [hpos_den.ne']
    ring
  have hnum : a ^ (r + 1) - (a + L) ^ (r + 1) ≤ a ^ (r + 1) := by
    have hnn : 0 ≤ (a + L) ^ (r + 1) := Real.rpow_nonneg (by linarith) _
    linarith
  calc (∫ u : ℝ in (0 : ℝ)..L, (a + u) ^ (-2 + d))
      = ∫ x : ℝ in a..a + L, x ^ r := hshift
    _ = ((a + L) ^ (r + 1) - a ^ (r + 1)) / (r + 1) := hval
    _ = (a ^ (r + 1) - (a + L) ^ (r + 1)) / (1 - d) := hrewrite
    _ ≤ a ^ (r + 1) / (1 - d) := by
        exact div_le_div_of_nonneg_right hnum hpos_den.le
    _ = a ^ (-1 + d) / (1 - d) := by rw [hr1]

lemma shellM_mul_cube_rpow_eq {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    shellM B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ (-1 + d) =
      (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (2 * d) := by
  rw [shellM_eq hB j]
  have hA : 0 < shellA B j := shellA_pos hB j
  have h3 : (shellA B j) ^ (3 : ℕ) = (shellA B j) ^ (3 : ℝ) :=
    (Real.rpow_natCast (shellA B j) 3).symm
  have hEqexp : -(2 - d) + 3 + (-1 + d) = 2 * d := by ring
  have h1 : (shellA B j) ^ (-(2 - d)) * (shellA B j) ^ (3 : ℝ) =
      (shellA B j) ^ (-(2 - d) + 3) :=
    (Real.rpow_add hA (-(2 - d)) (3 : ℝ)).symm
  have h2 : (shellA B j) ^ (-(2 - d) + 3) * (shellA B j) ^ (-1 + d) =
      (shellA B j) ^ (-(2 - d) + 3 + (-1 + d)) :=
    (Real.rpow_add hA (-(2 - d) + 3) (-1 + d)).symm
  rw [h3]
  calc (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (-(2 - d)) *
        (shellA B j) ^ (3 : ℝ) * (shellA B j) ^ (-1 + d)
      = (2 : ℝ) ^ (2 - d) *
          ((shellA B j) ^ (-(2 - d)) * (shellA B j) ^ (3 : ℝ) *
            (shellA B j) ^ (-1 + d)) := by ring
    _ = (2 : ℝ) ^ (2 - d) *
          (((shellA B j) ^ (-(2 - d)) * (shellA B j) ^ (3 : ℝ)) *
            (shellA B j) ^ (-1 + d)) := by ring
    _ = (2 : ℝ) ^ (2 - d) *
          (((shellA B j) ^ (-(2 - d) + 3)) * (shellA B j) ^ (-1 + d)) := by rw [h1]
    _ = (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (2 * d) := by
        rw [h2, hEqexp]

lemma sum_shellM_cube_rpow_le {B d : ℝ} (hB : 0 < B) (hd0 : 0 ≤ d)
    (hdhalf : d < 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ (-1 + d) ≤
      16 * (J : ℝ) * B ^ (2 * d) := by
  have hpow2d : (2 : ℝ) ^ (2 - d) ≤ 4 := by
    have hle : (2 - d : ℝ) ≤ 2 := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    simpa [h4] using h
  have hterm : ∀ j ∈ Finset.range J,
      shellM B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ (-1 + d) ≤
        16 * B ^ (2 * d) := by
    intro j _
    rw [shellM_mul_cube_rpow_eq hB j]
    have hA0 : 0 ≤ shellA B j := (shellA_pos hB j).le
    have hAle : shellA B j ≤ 2 * B := shellA_le_twoB hB j
    have h2d0 : 0 ≤ 2 * d := by linarith
    have h1 : (shellA B j) ^ (2 * d) ≤ (2 * B) ^ (2 * d) :=
      Real.rpow_le_rpow hA0 hAle h2d0
    have h2 : (2 * B) ^ (2 * d) = (2 : ℝ) ^ (2 * d) * B ^ (2 * d) :=
      Real.mul_rpow (by norm_num) hB.le
    have h2le : (2 : ℝ) ^ (2 * d) ≤ 4 := by
      have hle : 2 * d ≤ 2 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      simpa [h4] using h
    have hB2d0 : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
    calc (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (2 * d)
        ≤ 4 * (shellA B j) ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hpow2d (Real.rpow_nonneg hA0 _)
      _ ≤ 4 * (2 * B) ^ (2 * d) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * ((2 : ℝ) ^ (2 * d) * B ^ (2 * d)) := by rw [h2]
      _ ≤ 4 * (4 * B ^ (2 * d)) := by
          have : 4 * ((2 : ℝ) ^ (2 * d) * B ^ (2 * d)) ≤
              4 * (4 * B ^ (2 * d)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2le hB2d0) (by norm_num)
          exact this
      _ = 16 * B ^ (2 * d) := by ring
  calc ∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ (-1 + d)
      ≤ ∑ _j ∈ Finset.range J, (16 * B ^ (2 * d)) := Finset.sum_le_sum hterm
    _ = 16 * (J : ℝ) * B ^ (2 * d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma sum_shellM3_cube_mul_rpow_le {B d : ℝ} (hB : 0 < B) (hd0 : 0 ≤ d)
    (hdhalf : d < 1 / 2) (J : ℕ) :
    ∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ d ≤
      32 * (J : ℝ) * B ^ (2 * d) := by
  have hsum := sum_shellM3_cube_le (B := B) (d := d) hB hd0 hdhalf J
  have hterm : ∀ j ∈ Finset.range J,
      shellM3 B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ d ≤
        (2 * B) ^ d * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) := by
    intro j _
    have hAle : shellA B j ≤ 2 * B := shellA_le_twoB hB j
    have h1 : (shellA B j) ^ d ≤ (2 * B) ^ d :=
      Real.rpow_le_rpow (shellA_pos hB j).le hAle hd0
    have hnn : 0 ≤ shellM3 B d j * (shellA B j) ^ (3 : ℕ) :=
      mul_nonneg (shellM3_nonneg hB d j) (pow_nonneg (shellA_pos hB j).le 3)
    calc shellM3 B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ d
        = (shellA B j) ^ d * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) := by ring
      _ ≤ (2 * B) ^ d * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right h1 hnn
  have h2d_le : (2 * B) ^ d ≤ 2 * B ^ d := by
    rw [Real.mul_rpow (by norm_num) hB.le]
    have h : (2 : ℝ) ^ d ≤ 2 := by
      have hd1 : d ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd1
      simpa using h
    have hBd0 : 0 ≤ B ^ d := Real.rpow_nonneg hB.le d
    nlinarith
  have hBd0 : 0 ≤ B ^ d := Real.rpow_nonneg hB.le d
  calc ∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ (3 : ℕ) * (shellA B j) ^ d
      ≤ ∑ j ∈ Finset.range J,
          (2 * B) ^ d * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) :=
        Finset.sum_le_sum hterm
    _ = (2 * B) ^ d * ∑ j ∈ Finset.range J,
          shellM3 B d j * (shellA B j) ^ (3 : ℕ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * B) ^ d * (16 * (J : ℝ) * B ^ d) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by positivity) d)
    _ ≤ (2 * B ^ d) * (16 * (J : ℝ) * B ^ d) := by
        exact mul_le_mul_of_nonneg_right h2d_le (by positivity)
    _ = 32 * (J : ℝ) * (B ^ d * B ^ d) := by ring
    _ = 32 * (J : ℝ) * B ^ (2 * d) := by
        rw [← Real.rpow_add hB d d]
        congr 2
        ring

lemma sum_shellM3_cube_mul_log_le {B c d : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hc1 : c ≤ 1)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) :
    ∑ j ∈ Finset.range (shellJ B c),
        shellM3 B d j * (shellA B j) ^ (3 : ℕ) * Real.log (1 / shellA B j) ≤
      Real.log (1 / c) * (16 * (shellJ B c : ℝ) * B ^ d) := by
  have hsum := sum_shellM3_cube_le (B := B) (d := d) hB hd0 hdhalf (shellJ B c)
  have hterm : ∀ j ∈ Finset.range (shellJ B c),
      shellM3 B d j * (shellA B j) ^ (3 : ℕ) * Real.log (1 / shellA B j) ≤
        Real.log (1 / c) * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) := by
    intro j hj
    have hmem : j < shellJ B c := Finset.mem_range.mp hj
    have hgt : c < shellA B j := shellJ_min hB hc hmem
    have hlog : Real.log (1 / shellA B j) ≤ Real.log (1 / c) := by
      have hle : (1 / shellA B j) ≤ (1 / c) :=
        one_div_le_one_div_of_le hc hgt.le
      exact Real.log_le_log (one_div_pos.mpr (shellA_pos hB j)) hle
    have hnn : 0 ≤ shellM3 B d j * (shellA B j) ^ (3 : ℕ) :=
      mul_nonneg (shellM3_nonneg hB d j) (pow_nonneg (shellA_pos hB j).le 3)
    calc shellM3 B d j * (shellA B j) ^ (3 : ℕ) * Real.log (1 / shellA B j)
        = Real.log (1 / shellA B j) * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) := by ring
      _ ≤ Real.log (1 / c) * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right hlog hnn
  calc ∑ j ∈ Finset.range (shellJ B c),
        shellM3 B d j * (shellA B j) ^ (3 : ℕ) * Real.log (1 / shellA B j)
      ≤ ∑ j ∈ Finset.range (shellJ B c),
          Real.log (1 / c) * (shellM3 B d j * (shellA B j) ^ (3 : ℕ)) :=
        Finset.sum_le_sum hterm
    _ = Real.log (1 / c) * ∑ j ∈ Finset.range (shellJ B c),
          shellM3 B d j * (shellA B j) ^ (3 : ℕ) := by rw [← Finset.mul_sum]
    _ ≤ Real.log (1 / c) * (16 * (shellJ B c : ℝ) * B ^ d) :=
        mul_le_mul_of_nonneg_left hsum
          (Real.log_nonneg (by rw [le_div_iff₀ hc]; nlinarith))
