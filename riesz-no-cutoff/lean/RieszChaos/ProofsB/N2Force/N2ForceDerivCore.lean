module

public import RieszChaos.ProofsB.N2Force.N2ForceMain
public import RieszChaos.ProofsB.N2Force.N2ForceTime

/-!
# N2: force-weighted bound for `∂_v A` at fixed scales
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

noncomputable def forceScaleD (B c nu d Cv Cv3 Cconv Bv Cbox P Q : ℝ) : ℝ :=
  (shellJ B c : ℝ) *
    (128 * P * Cv * (1 + Real.log (1 / c)) * B ^ d +
      64 * P * Cv3 * Cconv * B ^ d +
      32 * Q * Bv * Cv * nu⁻¹ * B ^ (2 * d) +
      1024 * Q * Bv * Cbox * Cconv * nu⁻¹ * B ^ (2 * d))

lemma integrable_id_Tv {L : ℝ} (hL0 : 0 < L) :
    Integrable (fun u : ℝ => u) (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  refine Integrable.of_bound (continuous_id.aestronglyMeasurable) L ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
    with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg hu.1.le]
  exact hu.2

lemma integrable_u_mul_shifted_rpow_Tv {a d L : ℝ} (ha : 0 < a) (hL0 : 0 < L)
    (hdneg : -2 + d < 0) :
    Integrable (fun u : ℝ => u * (a + u) ^ (-2 + d))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  have hbase := integrable_shifted_rpow_Tv (a := a) (d := d) ha hL0 hdneg
  have hid := integrable_id_Tv hL0
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) L)), ‖u‖ ≤ L := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
      with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu.1.le]
    exact hu.2
  have hprod := hbase.mul_bdd (g := fun u : ℝ => u)
    continuous_id.aestronglyMeasurable hbound
  refine hprod.congr ?_
  filter_upwards with u
  rw [mul_comm]

lemma norm_partialVA_le_phaseC
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu d L Ccen : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    (hCcen0 : 0 ≤ Ccen)
    (hCcen : ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z w : Phase,
      ‖fderiv ℝ (fun z' : Phase => centredKernel α f χ B c nu Φ r s z' w) z‖ ≤ Ccen)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (z w : Phase) :
    ‖partialVA α f χ B c nu L s Φ z w‖ ≤ Ccen := by
  have hpartial := partialVA_eq_interval (f := f) (Φ := Φ) hbase hframe hχ
    hB hc hnu hcB hα hd0 hdα h2B hs hL0 hL1 z w
  rw [hpartial]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
    (C := Ccen)
    (f := fun u : ℝ => (1 - u / L) •
      fderiv ℝ (fun v : Pos => centredKernel α f χ B c nu Φ (s + u) s (position z, v) w)
        (velocity z)) ?_
  · refine h.trans ?_
    calc Ccen * |L - 0| = Ccen * L := by rw [sub_zero, abs_of_pos hL0]
      _ ≤ Ccen * 1 := mul_le_mul_of_nonneg_left hL1 hCcen0
      _ = Ccen := mul_one _
  · intro u hu
    rw [uIoc_of_le hL0.le] at hu
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    have hrI : s + u ∈ profileTimeInterval T := by
      refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
      linarith [hs.2, hu.2, hL1]
    have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hslice : ‖fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c nu Φ (s + u) s (position z, v) w) (velocity z)‖ ≤ Ccen := by
      have hfull := hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ
        hB hc hnu hcB hα hd0 hdα h2B hrI hs z w
      have hpos : position z = z.1 := rfl
      have hvel : velocity z = z.2 := rfl
      have hEq : fderiv ℝ (fun v : Pos =>
          centredKernel α f χ B c nu Φ (s + u) s (position z, v) w) (velocity z) =
          (fderiv ℝ (fun z' : Phase =>
            centredKernel α f χ B c nu Φ (s + u) s z' w) z).comp
              (ContinuousLinearMap.inr ℝ Pos Pos) := by
        have := fderiv_pos_slice_eq hfull.differentiableAt
        simpa [hpos, hvel] using this
      rw [hEq]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        simp [ContinuousLinearMap.inr]
      calc ‖fderiv ℝ (fun z' : Phase =>
            centredKernel α f χ B c nu Φ (s + u) s z' w) z‖ *
            ‖ContinuousLinearMap.inr ℝ Pos Pos‖
          ≤ Ccen * 1 := mul_le_mul (hCcen (s + u) hrI s hs z w) hinr
              (norm_nonneg _) hCcen0
        _ = Ccen := mul_one _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc (1 - u / L) * ‖fderiv ℝ (fun v : Pos =>
          centredKernel α f χ B c nu Φ (s + u) s (position z, v) w) (velocity z)‖
        ≤ 1 * Ccen := mul_le_mul hle1 hslice (norm_nonneg _) zero_le_one
      _ = Ccen := one_mul _

lemma integral_phiA_u_S3_le
    {B c d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1 / 2) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L) :
    (∫ u : ℝ, (1 - u / L) * (u * (∑ j ∈ Finset.range (shellJ B c),
        shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)))
      ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) ≤
      64 * (shellJ B c : ℝ) * (1 + Real.log (1 / c)) * B ^ d := by
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  let J := shellJ B c
  have hdneg : -2 + d < 0 := by linarith
  have hBle1 : B ≤ 1 := by linarith [h2B]
  have hc1 : c ≤ 1 := by linarith [hcB, hBle1]
  have hlog0 : 0 ≤ Real.log (1 / c) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hc]
    nlinarith
  have hBd0 : 0 ≤ B ^ d := Real.rpow_nonneg hB.le d
  have hB2d_le : B ^ (2 * d) ≤ B ^ d :=
    Real.rpow_le_rpow_of_exponent_ge hB hBle1 (by linarith [hd0])
  let term : ℕ → ℝ → ℝ := fun j u =>
    shellM3 B d j * (shellA B j) ^ 3 *
      ((1 - u / L) * u * (shellA B j + u) ^ (-2 + d))
  have hphi_bound : ∀ᵐ u ∂Tv, ‖(1 - u / L : ℝ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
      with u hu
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle1
  have hterm_int : ∀ j ∈ Finset.range J, Integrable (term j) Tv := by
    intro j _
    have hbase := integrable_u_mul_shifted_rpow_Tv (a := shellA B j) (d := d)
      (shellA_pos hB j) hL0 hdneg
    have hmeasφ : AEStronglyMeasurable (fun u : ℝ => (1 - u / L : ℝ)) Tv :=
      (by fun_prop : Continuous fun u : ℝ => (1 - u / L : ℝ)).aestronglyMeasurable
    have hbdd := hbase.mul_bdd hmeasφ hphi_bound
    have hcomm : Integrable (fun u : ℝ => (1 - u / L) *
        (u * (shellA B j + u) ^ (-2 + d))) Tv := by
      refine hbdd.congr ?_
      filter_upwards with u
      ring
    have := hcomm.const_mul (shellM3 B d j * (shellA B j) ^ (3 : ℕ))
    simpa [term, mul_assoc] using this
  have hsum_int : Integrable (fun u : ℝ => (1 - u / L) * (u * (∑ j ∈ Finset.range J,
      shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)))) Tv := by
    have hEq : (fun u : ℝ => (1 - u / L) * (u * (∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)))) =
        fun u => ∑ j ∈ Finset.range J, term j u := by
      funext u
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      ring
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum _ hterm_int
  have hEq_int : (∫ u : ℝ, (1 - u / L) * (u * (∑ j ∈ Finset.range J,
      shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))) ∂Tv) =
      ∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv := by
    have hEq : (fun u : ℝ => (1 - u / L) * (u * (∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)))) =
        fun u => ∑ j ∈ Finset.range J, term j u := by
      funext u
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      ring
    rw [hEq]
    exact MeasureTheory.integral_finsetSum _ hterm_int
  have hterm_bound : ∀ j ∈ Finset.range J,
      (∫ u : ℝ, term j u ∂Tv) ≤
        shellM3 B d j * (shellA B j) ^ 3 *
          ((shellA B j) ^ d + Real.log (1 / shellA B j)) := by
    intro j _
    dsimp only [term]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (shellM3_nonneg hB d j)
      (pow_nonneg (shellA_pos hB j).le 3))
    have hval : (∫ u : ℝ, (1 - u / L) * u * (shellA B j + u) ^ (-2 + d) ∂Tv) =
        ∫ u : ℝ in (0 : ℝ)..L, (1 - u / L) * u * (shellA B j + u) ^ (-2 + d) :=
      (intervalIntegral.integral_of_le hL0.le).symm
    rw [hval]
    have haL : shellA B j ≤ L := (shellA_le_twoB hB j).trans h2BL
    exact integral_one_sub_div_mul_rpow_le (shellA_pos hB j) hd0 hdhalf hL0 haL hL1
  have hsum_bound : (∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv) ≤
      ∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ 3 *
        ((shellA B j) ^ d + Real.log (1 / shellA B j)) := Finset.sum_le_sum hterm_bound
  have hsplit : (∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ 3 *
        ((shellA B j) ^ d + Real.log (1 / shellA B j))) =
      (∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ 3 * (shellA B j) ^ d) +
        ∑ j ∈ Finset.range J,
          shellM3 B d j * (shellA B j) ^ 3 * Real.log (1 / shellA B j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hpow_bound := sum_shellM3_cube_mul_rpow_le (B := B) (d := d) hB hd0 hdhalf J
  have hlog_bound := sum_shellM3_cube_mul_log_le (B := B) (c := c) (d := d)
    hB hc hc1 hd0 hdhalf
  have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hpow_to : 32 * (J : ℝ) * B ^ (2 * d) ≤ 32 * (J : ℝ) * B ^ d :=
    mul_le_mul_of_nonneg_left hB2d_le (by positivity)
  have hlog_to : Real.log (1 / c) * (16 * (J : ℝ) * B ^ d) =
      16 * Real.log (1 / c) * ((J : ℝ) * B ^ d) := by ring
  have hJB0 : 0 ≤ (J : ℝ) * B ^ d := mul_nonneg hJ0 hBd0
  have hfinal : 32 * (J : ℝ) * B ^ d + Real.log (1 / c) * (16 * (J : ℝ) * B ^ d) ≤
      64 * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d := by
    rw [hlog_to]
    nlinarith [hJB0, hlog0]
  calc (∫ u : ℝ, (1 - u / L) * (u * (∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))) ∂Tv)
      = ∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv := hEq_int
    _ ≤ ∑ j ∈ Finset.range J, shellM3 B d j * (shellA B j) ^ 3 *
        ((shellA B j) ^ d + Real.log (1 / shellA B j)) := hsum_bound
    _ = _ := hsplit
    _ ≤ 32 * (J : ℝ) * B ^ (2 * d) +
        Real.log (1 / c) * (16 * (J : ℝ) * B ^ d) := add_le_add hpow_bound hlog_bound
    _ ≤ 32 * (J : ℝ) * B ^ d +
        Real.log (1 / c) * (16 * (J : ℝ) * B ^ d) := by
        linarith [hpow_to, hlog_bound]
    _ ≤ 64 * (shellJ B c : ℝ) * (1 + Real.log (1 / c)) * B ^ d := hfinal


end RieszChaos.N2
