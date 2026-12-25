module

public import RieszChaos.ProofsB.N2.N2RowL2Raw

/-!
# N2: row `L²` bounds for `A` and `LU`

Assembly of the raw-kernel `L²` estimate with the centring bound.  With
either mark fixed, the `L²` row norms of `A` and `LU` are bounded by
`C₂ = √L B^d`, up to the allowed `N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma sqrt_L_B2d {L B d : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) :
    Real.sqrt (L * B ^ (2 * d)) = Real.sqrt L * B ^ d := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [Real.mul_rpow hL (Real.rpow_nonneg hB _)]
  congr 1
  rw [← Real.rpow_mul hB]
  congr 1
  ring

/-- Fixed-scale `L²` row bounds of `A` and `LU`. -/
theorem RowL2Bound_n2A_LU_of_scales
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu d L : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (h2B : 2 * B ≤ 1)
    (hdα : α ≤ 2 - d) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hLpos : 0 < L) (hL1 : L ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    {Cv Cd : ℝ} (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd)
    (hvisit : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3)
    (hdbl : ∀ p : Phase, ∀ j : ℕ, 0 < shellA B j → shellA B j ≤ 1 →
      ∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ (s + u) s x p‖ ≤ shellA B j ∧
          ‖relPos Φ (s + u') s x p‖ ≤ shellA B j} ∂volume ∂volume
        ≤ 3 * Cd * L * (shellA B j) ^ 4) :
    let J : ℕ := shellJ B c
    let Bnd : ℝ := Real.sqrt (2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) +
      (Cv * 16 * (J : ℝ) * B ^ (1 + d) * L) ^ 2))
    RowL2Bound (vlasovMeasure f s) (n2A α f χ B c nu L s Φ) Bnd ∧
      RowL2Bound (vlasovMeasure f s) (n2LU α f χ B c nu L s Φ) Bnd := by
  intro J Bnd
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let μ := vlasovMeasure f s
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hvol : volume (Set.Ioc (0:ℝ) L) ≠ ⊤ := by rw [Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  have hνreal : ν.real Set.univ = L := by
    rw [measureReal_def]
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hLpos.le]
  let Ccent : ℝ := Cv * 16 * (J : ℝ) * B ^ (1 + d)
  have hCcent0 : 0 ≤ Ccent := by
    have hBpow0 : 0 ≤ B ^ (1 + d) := Real.rpow_nonneg hB.le _
    dsimp only [Ccent]; positivity
  have hprof : ∀ u ∈ Set.Ioc (0:ℝ) L, s + u ∈ profileTimeInterval T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hcent_le : ∀ r ∈ profileTimeInterval T, ∀ p : Phase,
      ‖centring α f χ B c nu Φ r s p‖ ≤ Ccent := by
    intro r hr p
    have h := norm_centring_le hα hbase hframe hχ hB hc hnu hcB hdα hd0 hdhalf h2B
      hr hsprof hCv (hvisit r hr) p
    simpa [Ccent, J] using h
  have hcentred_le : ∀ r ∈ profileTimeInterval T, ∀ p x : Phase,
      ‖centredKernel α f χ B c nu Φ r s p x‖ ≤ 2 * c ^ (-α) := by
    intro r hr p x
    have hraw := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ r s p x
    have hcen := norm_centring_le_cpow hα hbase hframe hχ hB hc hnu hcB hr hsprof p
    calc ‖centredKernel α f χ B c nu Φ r s p x‖
        ≤ ‖rawKernel α χ B c nu Φ r s p x‖ + ‖centring α f χ B c nu Φ r s p‖ := by
          unfold centredKernel; exact norm_sub_le _ _
      _ ≤ c ^ (-α) + c ^ (-α) := add_le_add hraw hcen
      _ = 2 * c ^ (-α) := by ring
  -- generic raw-square bound for a weight φ
  have hRawSq : ∀ (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      ∀ p : Phase,
        Integrable (fun x : Phase =>
          (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2) μ ∧
        (∫ x : Phase, (∫ u : ℝ, φ u *
            ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 ∂μ
          ≤ 3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d)) := by
    intro φ hφ_cont hφ0 hφ1 p
    have hraw_meas_norm : AEStronglyMeasurable (fun q : ℝ × Phase =>
        ‖rawKernel α χ B c nu Φ (s + q.1) s q.2 p‖) (ν.prod μ) :=
      (aeStronglyMeasurable_raw_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p).norm
    have hF_meas : AEStronglyMeasurable (fun x : Phase =>
        ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) μ := by
      have hprod : AEStronglyMeasurable (fun q : ℝ × Phase =>
          φ q.1 * ‖rawKernel α χ B c nu Φ (s + q.1) s q.2 p‖) (ν.prod μ) :=
        ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).mul hraw_meas_norm
      exact aeStronglyMeasurable_restrictIntegral (μ := μ) (L := L) hprod
    have hF_bound : ∀ᵐ x ∂μ, ‖∫ u : ℝ, φ u *
          ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν‖ ≤ L * c ^ (-α) := by
      have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ =>
          φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖) ν := by
        have hprod : AEStronglyMeasurable (fun q : ℝ × Phase =>
            φ q.1 * ‖rawKernel α χ B c nu Φ (s + q.1) s q.2 p‖) (ν.prod μ) :=
          ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).mul hraw_meas_norm
        exact hprod.prodMk_right
      filter_upwards [hsec] with x hx
      have hint : Integrable (fun u : ℝ =>
          φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖) ν := by
        refine Integrable.of_bound hx (c ^ (-α)) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
          with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
          abs_of_nonneg (norm_nonneg _)]
        have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
        calc φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤ 1 * c ^ (-α) :=
              mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
          _ = c ^ (-α) := one_mul _
      calc ‖∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν‖
          ≤ ∫ u : ℝ, ‖φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖‖ ∂ν :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _u : ℝ, c ^ (-α) ∂ν := by
            refine integral_mono_ae hint.norm (integrable_const _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
              with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
              abs_of_nonneg (norm_nonneg _)]
            have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
            calc φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤ 1 * c ^ (-α) :=
                  mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
              _ = c ^ (-α) := one_mul _
        _ = L * c ^ (-α) := by rw [integral_const, hνreal, smul_eq_mul]
    have hF_sq_int : Integrable (fun x : Phase =>
        (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2) μ := by
      have hae : AEStronglyMeasurable (fun x : Phase =>
          (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2) μ := by
        have h := hF_meas.mul hF_meas
        convert h using 1
        funext x
        simp [Pi.mul_apply, sq]
      refine Integrable.of_bound hae ((L * c ^ (-α)) ^ 2) ?_
      filter_upwards [hF_bound] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hx' : |∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν| ≤
          L * c ^ (-α) := by simpa [Real.norm_eq_abs] using hx
      calc (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2
          = |∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (L * c ^ (-α)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    have hraw_sq := raw_timeIntegral_sq_le hα hbase hframe hχ hB hc hnu hcB h2B
      hdα hd0 hdhalf hLpos hL1 hs p hCd (hdbl p) φ hφ_cont hφ0 hφ1
    have hconv : ∫ x : Phase, (∫ u in (0:ℝ)..L,
          φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂volume) ^ 2 ∂μ =
        ∫ x : Phase, (∫ u : ℝ,
          φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 ∂μ := by
      congr 1
      funext x
      congr 1
      rw [intervalIntegral.integral_of_le hLpos.le]
    rw [hconv] at hraw_sq
    exact ⟨hF_sq_int, by simpa [J] using hraw_sq⟩
  -- pointwise bound of a weighted `n2A` integral against `F + Ccent * L`
  have hPtRow : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      ∀ᵐ x ∂μ, ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
          ∂volume‖ ≤ (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν)
            + Ccent * L := by
    intro p φ hφ_cont hφ0 hφ1
    have hmeas_ck : AEStronglyMeasurable (fun q : ℝ × Phase =>
        centredKernel α f χ B c nu Φ (s + q.1) s p q.2) (ν.prod μ) :=
      aeStronglyMeasurable_centred_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hmeas_raw_row : AEStronglyMeasurable (fun q : ℝ × Phase =>
        ‖rawKernel α χ B c nu Φ (s + q.1) s p q.2‖) (ν.prod μ) :=
      (aeStronglyMeasurable_raw_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p).norm
    have hmeas_raw_col : AEStronglyMeasurable (fun q : ℝ × Phase =>
        ‖rawKernel α χ B c nu Φ (s + q.1) s q.2 p‖) (ν.prod μ) :=
      (aeStronglyMeasurable_raw_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p).norm
    filter_upwards [hmeas_ck.prodMk_right, hmeas_raw_row.prodMk_right,
      hmeas_raw_col.prodMk_right] with x hxck hxrawrow hxrawcol
    rw [intervalIntegral.integral_of_le hLpos.le]
    have hφ_ae : AEStronglyMeasurable (fun u : ℝ => φ u) ν :=
      (hφ_cont.measurable.comp measurable_id).aestronglyMeasurable
    have hint_ck : Integrable (fun u : ℝ =>
        φ u • centredKernel α f χ B c nu Φ (s + u) s p x) ν := by
      refine Integrable.of_bound (hφ_ae.smul hxck) (2 * c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
      have hck := hcentred_le (s + u) (hprof u hu) p x
      calc φ u * ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ≤ 1 * (2 * c ^ (-α)) :=
            mul_le_mul (hφ1 u hu) hck (norm_nonneg _) (by positivity)
        _ = 2 * c ^ (-α) := one_mul _
    have hint_raw1 : Integrable (fun u : ℝ =>
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖) ν := by
      refine Integrable.of_bound (hφ_ae.mul hxrawrow) (c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg (norm_nonneg _)]
      have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s p x
      calc φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ≤ 1 * c ^ (-α) :=
            mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
        _ = c ^ (-α) := one_mul _
    have hint_raw2 : Integrable (fun u : ℝ =>
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖) ν := by
      refine Integrable.of_bound (hφ_ae.mul hxrawcol) (c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg (norm_nonneg _)]
      have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
      calc φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤ 1 * c ^ (-α) :=
            mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
        _ = c ^ (-α) := one_mul _
    have hint_phi : Integrable (fun u : ℝ => φ u * Ccent) ν := by
      refine Integrable.of_bound (hφ_ae.mul_const Ccent) Ccent ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg hCcent0]
      calc φ u * Ccent ≤ 1 * Ccent := mul_le_mul_of_nonneg_right (hφ1 u hu) hCcent0
        _ = Ccent := one_mul _
    have hbound_int :
        ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂ν ≤
          ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν +
            Ccent * L := by
      calc ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂ν
          ≤ ∫ u : ℝ, (φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
              φ u * Ccent) ∂ν := by
            refine integral_mono_ae hint_ck.norm (hint_raw1.add hint_phi) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
              with u hu
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
            have hsub : ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ≤
                ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
                  ‖centring α f χ B c nu Φ (s + u) s p‖ := by
              unfold centredKernel; exact norm_sub_le _ _
            have hcen := hcent_le (s + u) (hprof u hu) p
            have h1 : ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ≤
                ‖rawKernel α χ B c nu Φ (s + u) s p x‖ + Ccent :=
              hsub.trans (add_le_add_right hcen _)
            calc φ u * ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
                ≤ φ u * (‖rawKernel α χ B c nu Φ (s + u) s p x‖ + Ccent) :=
                  mul_le_mul_of_nonneg_left h1 (hφ0 u hu)
              _ = φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ + φ u * Ccent := by ring
        _ = ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ∂ν +
              Ccent * ∫ u : ℝ, φ u ∂ν := by
            rw [integral_add hint_raw1 hint_phi, integral_mul_const Ccent (fun u => φ u)]
            ring
        _ = ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν +
              Ccent * ∫ u : ℝ, φ u ∂ν := by
            have hswap_int : ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ∂ν =
                ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν := by
              refine integral_congr_ae (Eventually.of_forall fun u => ?_)
              dsimp only
              rw [norm_rawKernel_swap α χ B c nu Φ (s + u) s p x]
            rw [hswap_int]
        _ ≤ ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν + Ccent * L := by
            have hφint_le : ∫ u : ℝ, φ u ∂ν ≤ L := by
              have hφint : Integrable (fun u : ℝ => φ u) ν := by
                refine Integrable.of_bound hφ_ae 1 ?_
                filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
                  with u hu
                rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
                exact hφ1 u hu
              calc ∫ u : ℝ, φ u ∂ν ≤ ∫ _u : ℝ, (1 : ℝ) ∂ν := by
                    refine integral_mono_ae hφint (integrable_const 1) ?_
                    filter_upwards [ae_restrict_mem
                      (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))] with u hu
                    exact hφ1 u hu
                _ = L := by rw [integral_const, hνreal, smul_eq_mul, mul_one]
            have := mul_le_mul_of_nonneg_left hφint_le hCcent0
            linarith
    calc ‖∫ u : ℝ, φ u • centredKernel α f χ B c nu Φ (s + u) s p x ∂ν‖
        ≤ ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν + Ccent * L := hbound_int
  -- the same pointwise bound in the column orientation
  have hPtCol : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      ∀ᵐ x ∂μ, ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
          ∂volume‖ ≤ (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν)
            + Ccent * L := by
    intro p φ hφ_cont hφ0 hφ1
    have hmeas_ck : AEStronglyMeasurable (fun q : ℝ × Phase =>
        centredKernel α f χ B c nu Φ (s + q.1) s q.2 p) (ν.prod μ) :=
      aeStronglyMeasurable_centred_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hmeas_raw_col : AEStronglyMeasurable (fun q : ℝ × Phase =>
        ‖rawKernel α χ B c nu Φ (s + q.1) s q.2 p‖) (ν.prod μ) :=
      (aeStronglyMeasurable_raw_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p).norm
    have hmeas_ck_joint : AEStronglyMeasurable (fun q : ℝ × Phase =>
        ‖centring α f χ B c nu Φ (s + q.1) s q.2‖) (ν.prod μ) := by
      have hstrong := stronglyMeasurable_centring_time_joint (f := f) hframe hs hLpos.le hL1
        hχ hB hc hnu
      have hae : AEStronglyMeasurable (fun q : ℝ × Phase =>
          centring α f χ B c nu Φ (s + clamp01 L q.1) s q.2) (ν.prod μ) :=
        hstrong.aestronglyMeasurable
      refine (hae.norm).congr ?_
      filter_upwards [ae_Ioc_prod (μ := μ) (L := L)] with q hq
      rw [clamp01_eq_of_mem_Ioc hq]
    filter_upwards [hmeas_ck.prodMk_right, hmeas_raw_col.prodMk_right,
      hmeas_ck_joint.prodMk_right] with x hxck hxraw hxcen
    rw [intervalIntegral.integral_of_le hLpos.le]
    have hφ_ae : AEStronglyMeasurable (fun u : ℝ => φ u) ν :=
      (hφ_cont.measurable.comp measurable_id).aestronglyMeasurable
    have hint_ck : Integrable (fun u : ℝ =>
        φ u • centredKernel α f χ B c nu Φ (s + u) s x p) ν := by
      refine Integrable.of_bound (hφ_ae.smul hxck) (2 * c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
      have hck := hcentred_le (s + u) (hprof u hu) x p
      calc φ u * ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ≤ 1 * (2 * c ^ (-α)) :=
            mul_le_mul (hφ1 u hu) hck (norm_nonneg _) (by positivity)
        _ = 2 * c ^ (-α) := one_mul _
    have hint_raw : Integrable (fun u : ℝ =>
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖) ν := by
      refine Integrable.of_bound (hφ_ae.mul hxraw) (c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg (norm_nonneg _)]
      have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
      calc φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤ 1 * c ^ (-α) :=
            mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
        _ = c ^ (-α) := one_mul _
    have hint_phi : Integrable (fun u : ℝ => φ u * Ccent) ν := by
      refine Integrable.of_bound (hφ_ae.mul_const Ccent) Ccent ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu), abs_of_nonneg hCcent0]
      calc φ u * Ccent ≤ 1 * Ccent := mul_le_mul_of_nonneg_right (hφ1 u hu) hCcent0
        _ = Ccent := one_mul _
    have hbound_int :
        ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s x p‖ ∂ν ≤
          ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν +
            Ccent * L := by
      calc ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s x p‖ ∂ν
          ≤ ∫ u : ℝ, (φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
              φ u * Ccent) ∂ν := by
            refine integral_mono_ae hint_ck.norm (hint_raw.add hint_phi) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
              with u hu
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
            have hsub : ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ≤
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
                  ‖centring α f χ B c nu Φ (s + u) s x‖ := by
              unfold centredKernel; exact norm_sub_le _ _
            have hcen := hcent_le (s + u) (hprof u hu) x
            have h1 : ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ≤
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ + Ccent :=
              hsub.trans (add_le_add_right hcen _)
            calc φ u * ‖centredKernel α f χ B c nu Φ (s + u) s x p‖
                ≤ φ u * (‖rawKernel α χ B c nu Φ (s + u) s x p‖ + Ccent) :=
                  mul_le_mul_of_nonneg_left h1 (hφ0 u hu)
              _ = φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ + φ u * Ccent := by ring
        _ = ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν +
              Ccent * ∫ u : ℝ, φ u ∂ν := by
            rw [integral_add hint_raw hint_phi, integral_mul_const Ccent (fun u => φ u)]
            ring
        _ ≤ ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν + Ccent * L := by
            have hφint_le : ∫ u : ℝ, φ u ∂ν ≤ L := by
              have hφint : Integrable (fun u : ℝ => φ u) ν := by
                refine Integrable.of_bound hφ_ae 1 ?_
                filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
                  with u hu
                rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
                exact hφ1 u hu
              calc ∫ u : ℝ, φ u ∂ν ≤ ∫ _u : ℝ, (1 : ℝ) ∂ν := by
                    refine integral_mono_ae hφint (integrable_const 1) ?_
                    filter_upwards [ae_restrict_mem
                      (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))] with u hu
                    exact hφ1 u hu
                _ = L := by rw [integral_const, hνreal, smul_eq_mul, mul_one]
            have := mul_le_mul_of_nonneg_left hφint_le hCcent0
            linarith
    calc ‖∫ u : ℝ, φ u • centredKernel α f χ B c nu Φ (s + u) s x p ∂ν‖
        ≤ ∫ u : ℝ, ‖φ u • centredKernel α f χ B c nu Φ (s + u) s x p‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν + Ccent * L := hbound_int
  -- square and integrate a weighted `n2A` bound
  have hSqRow : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      Integrable (fun x : Phase =>
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
            ∂volume‖ ^ 2) μ ∧
        Real.sqrt (∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
            ∂volume‖ ^ 2 ∂μ) ≤ Bnd := by
    intro p φ hφ_cont hφ0 hφ1
    obtain ⟨hF_sq_int, hF_sq_le⟩ := hRawSq φ hφ_cont hφ0 hφ1 p
    have hmeas_ck : AEStronglyMeasurable (fun q : ℝ × Phase =>
        centredKernel α f χ B c nu Φ (s + q.1) s p q.2) (ν.prod μ) :=
      aeStronglyMeasurable_centred_time_row (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hLHS_ae : AEStronglyMeasurable (fun x : Phase =>
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
          ∂volume‖ ^ 2) μ := by
      have hvec : AEStronglyMeasurable (fun q : ℝ × Phase =>
          φ q.1 • centredKernel α f χ B c nu Φ (s + q.1) s p q.2) (ν.prod μ) :=
        ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).smul hmeas_ck
      have hint_ae := aeStronglyMeasurable_intervalIntegral (μ := μ) (L := L)
        (f := fun u x => φ u • centredKernel α f χ B c nu Φ (s + u) s p x)
        hLpos.le (by simpa [ν] using hvec)
      have hn := hint_ae.norm
      have h := hn.mul hn
      convert h using 1
      funext x
      simp [Pi.mul_apply, sq]
    have hpt := hPtRow p φ hφ_cont hφ0 hφ1
    have hsq_le : ∀ᵐ x ∂μ,
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x ∂volume‖ ^ 2
          ≤ 2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
            2 * (Ccent * L) ^ 2 := by
      filter_upwards [hpt] with x hx
      calc ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x ∂volume‖ ^ 2
          ≤ ((∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν)
              + Ccent * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ ≤ 2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
              2 * (Ccent * L) ^ 2 := by nlinarith [sq_nonneg ((∫ u : ℝ,
                φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) - Ccent * L)]
    have hRHS_int : Integrable (fun x : Phase =>
        2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
          2 * (Ccent * L) ^ 2) μ :=
      (hF_sq_int.const_mul 2).add (integrable_const _)
    have hsq_int : Integrable (fun x : Phase =>
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
          ∂volume‖ ^ 2) μ := by
      refine hRHS_int.mono' hLHS_ae ?_
      filter_upwards [hsq_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx
    have hint_le : ∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
            ∂volume‖ ^ 2 ∂μ ≤
        2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d)) +
          2 * (Ccent * L) ^ 2 := by
      calc ∫ x : Phase,
            ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
              ∂volume‖ ^ 2 ∂μ
          ≤ ∫ x : Phase, (2 * (∫ u : ℝ, φ u *
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
              2 * (Ccent * L) ^ 2) ∂μ :=
            integral_mono_ae hsq_int hRHS_int hsq_le
        _ = 2 * ∫ x : Phase, (∫ u : ℝ, φ u *
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 ∂μ +
              2 * (Ccent * L) ^ 2 := by
            rw [integral_add (hF_sq_int.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const]
            have hμ1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
            rw [hμ1, smul_eq_mul, one_mul]
        _ ≤ 2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d)) +
              2 * (Ccent * L) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hF_sq_le (by norm_num : (0:ℝ) ≤ 2)
            linarith
    refine ⟨hsq_int, ?_⟩
    have hBnd_sq : Bnd ^ 2 =
        2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) +
          (Ccent * L) ^ 2) := by
      dsimp only [Bnd]
      exact Real.sq_sqrt (by
        have hBp : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
        have h1 : 0 ≤ 3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) := by positivity
        have h2 : 0 ≤ (Ccent * L) ^ 2 := sq_nonneg _
        positivity)
    have hprod : 0 ≤ 3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) + (Ccent * L) ^ 2 := by
      have hBp : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
      have h1 : 0 ≤ 3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) := by positivity
      have h2 : 0 ≤ (Ccent * L) ^ 2 := sq_nonneg _
      positivity
    calc Real.sqrt (∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s p x
            ∂volume‖ ^ 2 ∂μ)
        ≤ Real.sqrt (2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) +
            (Ccent * L) ^ 2)) :=
          Real.sqrt_le_sqrt (by linarith [hint_le])
      _ = Real.sqrt (Bnd ^ 2) := by rw [hBnd_sq]
      _ = Bnd := Real.sqrt_sq (Real.sqrt_nonneg _)
  -- column version of the squared bound
  have hSqCol : ∀ (p : Phase) (φ : ℝ → ℝ), Continuous φ →
      (∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u) → (∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) →
      Integrable (fun x : Phase =>
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
            ∂volume‖ ^ 2) μ ∧
        Real.sqrt (∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
            ∂volume‖ ^ 2 ∂μ) ≤ Bnd := by
    intro p φ hφ_cont hφ0 hφ1
    obtain ⟨hF_sq_int, hF_sq_le⟩ := hRawSq φ hφ_cont hφ0 hφ1 p
    have hmeas_ck : AEStronglyMeasurable (fun q : ℝ × Phase =>
        centredKernel α f χ B c nu Φ (s + q.1) s q.2 p) (ν.prod μ) :=
      aeStronglyMeasurable_centred_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p
    have hLHS_ae : AEStronglyMeasurable (fun x : Phase =>
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
          ∂volume‖ ^ 2) μ := by
      have hvec : AEStronglyMeasurable (fun q : ℝ × Phase =>
          φ q.1 • centredKernel α f χ B c nu Φ (s + q.1) s q.2 p) (ν.prod μ) :=
        ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).smul hmeas_ck
      have hint_ae := aeStronglyMeasurable_intervalIntegral (μ := μ) (L := L)
        (f := fun u x => φ u • centredKernel α f χ B c nu Φ (s + u) s x p)
        hLpos.le (by simpa [ν] using hvec)
      have hn := hint_ae.norm
      have h := hn.mul hn
      convert h using 1
      funext x
      simp [Pi.mul_apply, sq]
    have hpt := hPtCol p φ hφ_cont hφ0 hφ1
    have hsq_le : ∀ᵐ x ∂μ,
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p ∂volume‖ ^ 2
          ≤ 2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
            2 * (Ccent * L) ^ 2 := by
      filter_upwards [hpt] with x hx
      calc ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p ∂volume‖ ^ 2
          ≤ ((∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν)
              + Ccent * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ ≤ 2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
              2 * (Ccent * L) ^ 2 := by nlinarith [sq_nonneg ((∫ u : ℝ,
                φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) - Ccent * L)]
    have hRHS_int : Integrable (fun x : Phase =>
        2 * (∫ u : ℝ, φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
          2 * (Ccent * L) ^ 2) μ :=
      (hF_sq_int.const_mul 2).add (integrable_const _)
    have hsq_int : Integrable (fun x : Phase =>
        ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
          ∂volume‖ ^ 2) μ := by
      refine hRHS_int.mono' hLHS_ae ?_
      filter_upwards [hsq_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx
    have hint_le : ∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
            ∂volume‖ ^ 2 ∂μ ≤
        2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d)) +
          2 * (Ccent * L) ^ 2 := by
      calc ∫ x : Phase,
            ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
              ∂volume‖ ^ 2 ∂μ
          ≤ ∫ x : Phase, (2 * (∫ u : ℝ, φ u *
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 +
              2 * (Ccent * L) ^ 2) ∂μ :=
            integral_mono_ae hsq_int hRHS_int hsq_le
        _ = 2 * ∫ x : Phase, (∫ u : ℝ, φ u *
                ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂ν) ^ 2 ∂μ +
              2 * (Ccent * L) ^ 2 := by
            rw [integral_add (hF_sq_int.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const]
            have hμ1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
            rw [hμ1, smul_eq_mul, one_mul]
        _ ≤ 2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d)) +
              2 * (Ccent * L) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hF_sq_le (by norm_num : (0:ℝ) ≤ 2)
            linarith
    refine ⟨hsq_int, ?_⟩
    have hBnd_sq : Bnd ^ 2 =
        2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) +
          (Ccent * L) ^ 2) := by
      dsimp only [Bnd]
      exact Real.sq_sqrt (by
        have hBp : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
        have h1 : 0 ≤ 3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) := by positivity
        have h2 : 0 ≤ (Ccent * L) ^ 2 := sq_nonneg _
        positivity)
    calc Real.sqrt (∫ x : Phase,
          ‖∫ u in (0:ℝ)..L, φ u • centredKernel α f χ B c nu Φ (s + u) s x p
            ∂volume‖ ^ 2 ∂μ)
        ≤ Real.sqrt (2 * (3 * Cd * L * 32 * (J : ℝ) ^ 2 * B ^ (2 * d) +
            (Ccent * L) ^ 2)) :=
          Real.sqrt_le_sqrt (by linarith [hint_le])
      _ = Real.sqrt (Bnd ^ 2) := by rw [hBnd_sq]
      _ = Bnd := Real.sqrt_sq (Real.sqrt_nonneg _)
  -- instantiate the two weights
  have hφA_cont : Continuous (fun u : ℝ => 1 - u / L) :=
    continuous_const.sub (continuous_id.div_const L)
  have hφA0 : ∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ 1 - u / L := by
    intro u hu
    rw [sub_nonneg, div_le_one hLpos]
    exact hu.2
  have hφA1 : ∀ u ∈ Set.Ioc (0:ℝ) L, 1 - u / L ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hLpos.le
    linarith
  have hφLU_cont : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hφLU0 : ∀ u ∈ Set.Ioc (0:ℝ) L, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hφLU1 : ∀ u ∈ Set.Ioc (0:ℝ) L, (1 : ℝ) ≤ 1 := fun _ _ => le_rfl
  have hArow := fun p => hSqRow p (fun u => 1 - u / L) hφA_cont hφA0 hφA1
  have hAcol := fun p => hSqCol p (fun u => 1 - u / L) hφA_cont hφA0 hφA1
  have hLUrow := fun p => hSqRow p (fun _ => (1 : ℝ)) hφLU_cont hφLU0 hφLU1
  have hLUcol := fun p => hSqCol p (fun _ => (1 : ℝ)) hφLU_cont hφLU0 hφLU1
  have hBnd_nonneg : 0 ≤ Bnd := Real.sqrt_nonneg _
  constructor
  · refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simpa [n2A] using (hArow p).1
    · simpa [n2A] using (hAcol p).1
    · simpa [n2A] using (hArow p).2
    · simpa [n2A] using (hAcol p).2
  · refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
    · simpa [n2LU] using (hLUrow p).1
    · simpa [n2LU] using (hLUcol p).1
    · simpa [n2LU] using (hLUrow p).2
    · simpa [n2LU] using (hLUcol p).2

end RieszChaos.N2
