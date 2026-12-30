module

public import RieszChaos.ProofsB.N2Force.N2ForceDerivCore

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

lemma integral_phiA_R_le
    {B c nu d L Cv Cv3 Cconv Bv Cbox P Q : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1 / 2) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hnu1 : nu ≤ 1)
    (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hCv0 : 0 ≤ Cv) (hCv30 : 0 ≤ Cv3)
    (hCconv0 : 0 ≤ Cconv) (hBv0 : 0 ≤ Bv) (hCbox0 : 0 ≤ Cbox) :
    (∫ u : ℝ, (1 - u / L) *
      (P * (2 * u) * Cv * (∑ j ∈ Finset.range (shellJ B c),
          shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) +
        Q * Bv * nu⁻¹ * Cv * (∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) +
        Cconv * (P * (2 * u) * derivRowA3 B c d Cv3 +
          Q * Bv * nu⁻¹ * derivRowA2 B c d nu Cbox))
      ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) ≤
      forceScaleD B c nu d Cv Cv3 Cconv Bv Cbox P Q := by
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  let J := shellJ B c
  let S3 : ℝ → ℝ := fun u => ∑ j ∈ Finset.range J,
    shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range J,
    shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)
  let A3 : ℝ := derivRowA3 B c d Cv3
  let A2 : ℝ := derivRowA2 B c d nu Cbox
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv30
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hnu.le hCbox0
  have hphi_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) := by fun_prop
  have hphi0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ (1 - u / L : ℝ) := by
    intro u hu
    rw [sub_nonneg, div_le_one hL0]
    exact hu.2
  have hphi1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, (1 - u / L : ℝ) ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
    linarith
  have hdneg : -2 + d < 0 := by linarith
  have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hS_int : Integrable S Tv := by
    have hterm_int : ∀ j ∈ Finset.range J,
        Integrable (fun u : ℝ => shellM B d j * (shellA B j) ^ 3 *
          (shellA B j + u) ^ (-2 + d)) Tv := by
      intro j _
      exact (integrable_shifted_rpow_Tv (a := shellA B j) (d := d)
        (shellA_pos hB j) hL0 hdneg).const_mul _
    dsimp only [S]
    exact MeasureTheory.integrable_finsetSum _ hterm_int
  have hS3u_int : Integrable (fun u : ℝ => u * S3 u) Tv := by
    have hterm_int : ∀ j ∈ Finset.range J,
        Integrable (fun u : ℝ => shellM3 B d j * (shellA B j) ^ 3 *
          (u * (shellA B j + u) ^ (-2 + d))) Tv := by
      intro j _
      exact (integrable_u_mul_shifted_rpow_Tv (a := shellA B j) (d := d)
        (shellA_pos hB j) hL0 hdneg).const_mul _
    have hEq : (fun u : ℝ => u * S3 u) = fun u => ∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ 3 * (u * (shellA B j + u) ^ (-2 + d)) := by
      funext u
      dsimp only [S3]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum _ hterm_int
  have hid_int : Integrable (fun u : ℝ => u) Tv := integrable_id_Tv hL0
  have hφbdd : ∀ᵐ u ∂Tv, ‖(1 - u / L : ℝ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
      with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hphi0 u hu)]
    exact hphi1 u hu
  have hterm1_int : Integrable (fun u : ℝ =>
      (1 - u / L) * (P * (2 * u) * Cv * S3 u)) Tv := by
    have hbase : Integrable (fun u : ℝ => P * (2 * u) * Cv * S3 u) Tv := by
      have h := hS3u_int.const_mul (2 * P * Cv)
      refine h.congr ?_
      filter_upwards with u
      dsimp only [S3]
      ring
    have h := hbase.mul_bdd (g := fun u : ℝ => (1 - u / L : ℝ))
      hphi_cont.aestronglyMeasurable hφbdd
    refine h.congr ?_
    filter_upwards with u
    ring
  have hterm2_int : Integrable (fun u : ℝ =>
      (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u)) Tv := by
    have hbase : Integrable (fun u : ℝ => Q * Bv * nu⁻¹ * Cv * S u) Tv :=
      hS_int.const_mul (Q * Bv * nu⁻¹ * Cv)
    have h := hbase.mul_bdd (g := fun u : ℝ => (1 - u / L : ℝ))
      hphi_cont.aestronglyMeasurable hφbdd
    refine h.congr ?_
    filter_upwards with u
    ring
  have hterm3_int : Integrable (fun u : ℝ =>
      (1 - u / L) * (Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2))) Tv := by
    have hlin : Integrable (fun u : ℝ => P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) Tv := by
      have h1 : Integrable (fun u : ℝ => (2 * P * A3) * u) Tv :=
        hid_int.const_mul (2 * P * A3)
      have h2 : Integrable (fun _ : ℝ => Q * Bv * nu⁻¹ * A2) Tv := integrable_const _
      have h := h1.add h2
      refine h.congr ?_
      filter_upwards with u
      simp only [Pi.add_apply]
      ring
    have hbase := hlin.const_mul Cconv
    have h := hbase.mul_bdd (g := fun u : ℝ => (1 - u / L : ℝ))
      hphi_cont.aestronglyMeasurable hφbdd
    refine h.congr ?_
    filter_upwards with u
    ring
  have hsplit : (∫ u : ℝ, (1 - u / L) *
      (P * (2 * u) * Cv * S3 u + Q * Bv * nu⁻¹ * Cv * S u +
        Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) ∂Tv) =
      (∫ u : ℝ, (1 - u / L) * (P * (2 * u) * Cv * S3 u) ∂Tv) +
      (∫ u : ℝ, (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u) ∂Tv) +
      (∫ u : ℝ, (1 - u / L) * (Cconv * (P * (2 * u) * A3 +
        Q * Bv * nu⁻¹ * A2)) ∂Tv) := by
    have h12 : Integrable (fun u : ℝ =>
        (1 - u / L) * (P * (2 * u) * Cv * S3 u) +
          (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u)) Tv :=
      hterm1_int.add hterm2_int
    have h123 : Integrable (fun u : ℝ =>
        ((1 - u / L) * (P * (2 * u) * Cv * S3 u) +
          (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u)) +
          (1 - u / L) * (Cconv * (P * (2 * u) * A3 +
            Q * Bv * nu⁻¹ * A2))) Tv := h12.add hterm3_int
    have heqfun : (fun u : ℝ => (1 - u / L) *
        (P * (2 * u) * Cv * S3 u + Q * Bv * nu⁻¹ * Cv * S u +
          Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2))) =
        fun u : ℝ => ((1 - u / L) * (P * (2 * u) * Cv * S3 u) +
          (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u)) +
          (1 - u / L) * (Cconv * (P * (2 * u) * A3 +
            Q * Bv * nu⁻¹ * A2)) := by
      funext u; ring
    rw [heqfun, integral_add h12 hterm3_int, integral_add hterm1_int hterm2_int]
  have hb1 : (∫ u : ℝ, (1 - u / L) * (P * (2 * u) * Cv * S3 u) ∂Tv) ≤
      128 * P * Cv * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d := by
    have heq : (∫ u : ℝ, (1 - u / L) * (P * (2 * u) * Cv * S3 u) ∂Tv) =
        (2 * P * Cv) * (∫ u : ℝ, (1 - u / L) * (u * S3 u) ∂Tv) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      ring
    rw [heq]
    have h := integral_phiA_u_S3_le (B := B) (c := c) (d := d) (L := L)
      hB hc hcB h2B hd0 hdhalf hL0 hL1 h2BL
    have h2PCv : 0 ≤ 2 * P * Cv := by positivity
    calc (2 * P * Cv) * (∫ u : ℝ, (1 - u / L) * (u * S3 u) ∂Tv)
        ≤ (2 * P * Cv) * (64 * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d) :=
          mul_le_mul_of_nonneg_left (by simpa [S3, J, Tv] using h) h2PCv
      _ = 128 * P * Cv * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d := by ring
  have hb2 : (∫ u : ℝ, (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u) ∂Tv) ≤
      32 * Q * Bv * nu⁻¹ * Cv * (J : ℝ) * B ^ (2 * d) := by
    have heq : (∫ u : ℝ, (1 - u / L) * (Q * Bv * nu⁻¹ * Cv * S u) ∂Tv) =
        (Q * Bv * nu⁻¹ * Cv) * (∫ u : ℝ, (1 - u / L) * S u ∂Tv) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      ring
    rw [heq]
    have h := integral_phi_shellSum_le (B := B) (c := c) (d := d) (L := L)
      hB hc hd0 hdhalf hL0 hphi_cont hphi0 hphi1
    have hcoef0 : 0 ≤ Q * Bv * nu⁻¹ * Cv := by
      have hnuinv : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
      positivity
    calc (Q * Bv * nu⁻¹ * Cv) * (∫ u : ℝ, (1 - u / L) * S u ∂Tv)
        ≤ (Q * Bv * nu⁻¹ * Cv) * (32 * (J : ℝ) * B ^ (2 * d)) :=
          mul_le_mul_of_nonneg_left (by simpa [S, J, Tv] using h) hcoef0
      _ = 32 * Q * Bv * nu⁻¹ * Cv * (J : ℝ) * B ^ (2 * d) := by ring
  have hb3 : (∫ u : ℝ, (1 - u / L) * (Cconv * (P * (2 * u) * A3 +
        Q * Bv * nu⁻¹ * A2)) ∂Tv) ≤
      Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) := by
    have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) L,
        (1 - u / L) * (Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) ≤
          Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) := by
      intro u hu
      have h1 : 1 - u / L ≤ 1 := hphi1 u hu
      have hu1 : u ≤ 1 := by linarith [hu.2, hL1]
      have hlin : P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2 ≤
          P * (2 * A3) + Q * Bv * nu⁻¹ * A2 := by
        have hcoef : 0 ≤ P * A3 := mul_nonneg hP0 hA30
        nlinarith
      have hlin0 : 0 ≤ P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2 := by
        have hu0 : 0 ≤ u := hu.1.le
        have hnuinv : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
        have hq : 0 ≤ Q * Bv * nu⁻¹ * A2 := by positivity
        have hp : 0 ≤ P * (2 * u) * A3 := by positivity
        linarith
      calc (1 - u / L) * (Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2))
          ≤ 1 * (Cconv * (P * (2 * A3) + Q * Bv * nu⁻¹ * A2)) := by
            refine mul_le_mul h1 ?_ ?_ zero_le_one
            · exact mul_le_mul_of_nonneg_left hlin hCconv0
            · exact mul_nonneg hCconv0 hlin0
        _ = Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) := by ring
    have hconst_int : Integrable (fun _ : ℝ => Cconv * (2 * P * A3 +
        Q * Bv * nu⁻¹ * A2)) Tv := integrable_const _
    have hmono := integral_mono_ae hterm3_int hconst_int
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
            with u hu; exact hpt u hu)
    refine hmono.trans ?_
    rw [integral_const, Tv_real_univ hL0, smul_eq_mul]
    have hK0 : 0 ≤ Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) := by
      have hnuinv : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
      have hq : 0 ≤ Q * Bv * nu⁻¹ * A2 := by positivity
      have hp : 0 ≤ 2 * P * A3 := by positivity
      positivity
    calc L * (Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2))
        ≤ 1 * (Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2)) :=
          mul_le_mul_of_nonneg_right hL1 hK0
      _ = Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) := one_mul _
  have hBd0 : 0 ≤ B ^ d := Real.rpow_nonneg hB.le d
  have hB2d0 : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
  have hBle1 : B ≤ 1 := by linarith [h2B]
  have hB1d_le : B ^ (1 + d) ≤ B ^ (2 * d) :=
    Real.rpow_le_rpow_of_exponent_ge hB hBle1 (by linarith [hdhalf])
  have hnuinv0 : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
  have hA3_eq : A3 = Cv3 * 16 * (J : ℝ) * B ^ d := rfl
  have hA2_eq : A2 = Cbox * (3 * nu) ^ (3 : ℕ) * 16 * (J : ℝ) * B ^ (1 + d) := rfl
  have hν2_le : nu ^ (2 : ℕ) ≤ nu⁻¹ := by
    have hnu2 : nu ^ 2 ≤ 1 := by nlinarith [hnu.le, hnu1]
    have h1 : (1 : ℝ) ≤ nu⁻¹ := by
      calc (1 : ℝ) = nu * nu⁻¹ := by field_simp [hnu.ne']
        _ ≤ 1 * nu⁻¹ := mul_le_mul_of_nonneg_right hnu1 hnuinv0
        _ = nu⁻¹ := one_mul _
    nlinarith [hnu2, h1, hnuinv0]
  have hcentQ_le : Cconv * (Q * Bv * nu⁻¹ * A2) ≤
      1024 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := by
    rw [hA2_eq]
    have h3 : (3 * nu) ^ (3 : ℕ) = 27 * nu ^ 3 := by ring
    rw [h3]
    have hstep : nu⁻¹ * (27 * nu ^ 3) = 27 * nu ^ 2 := by
      calc nu⁻¹ * (27 * nu ^ 3) = 27 * (nu⁻¹ * nu) * nu ^ 2 := by ring
        _ = 27 * nu ^ 2 := by rw [inv_mul_cancel₀ hnu.ne']; ring
    have hcoef : 0 ≤ Q * Bv * Cbox * Cconv * (J : ℝ) := by positivity
    have hmain : 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu ^ 2 * B ^ (1 + d) ≤
        432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := by
      have hνB : nu ^ 2 * B ^ (1 + d) ≤ nu⁻¹ * B ^ (2 * d) :=
        mul_le_mul hν2_le hB1d_le (Real.rpow_nonneg hB.le _) hnuinv0
      calc 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu ^ 2 * B ^ (1 + d)
          = (432 * Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu ^ 2 * B ^ (1 + d)) := by ring
        _ ≤ (432 * Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu⁻¹ * B ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hνB (by positivity)
        _ = 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := by ring
    calc Cconv * (Q * Bv * nu⁻¹ * (Cbox * (27 * nu ^ 3) * 16 * (J : ℝ) * B ^ (1 + d)))
        = 16 * Q * Bv * Cbox * Cconv * (J : ℝ) * (nu⁻¹ * (27 * nu ^ 3)) * B ^ (1 + d) := by ring
      _ = 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu ^ 2 * B ^ (1 + d) := by
          rw [hstep]; ring
      _ ≤ 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := hmain
      _ ≤ 1024 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := by
          have hnuB0 : 0 ≤ nu⁻¹ * B ^ (2 * d) := mul_nonneg hnuinv0 hB2d0
          have hcoef': 0 ≤ Q * Bv * Cbox * Cconv * (J : ℝ) := by positivity
          have : 432 * (Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu⁻¹ * B ^ (2 * d)) ≤
              1024 * (Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu⁻¹ * B ^ (2 * d)) := by
            gcongr; norm_num
          calc 432 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d)
              = 432 * (Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu⁻¹ * B ^ (2 * d)) := by ring
            _ ≤ 1024 * (Q * Bv * Cbox * Cconv * (J : ℝ)) * (nu⁻¹ * B ^ (2 * d)) := this
            _ = 1024 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d) := by ring
  have hcentP_le : Cconv * (2 * P * A3) ≤
      64 * P * Cv3 * Cconv * (J : ℝ) * B ^ d := by
    rw [hA3_eq]
    have hx : 0 ≤ P * Cv3 * Cconv * (J : ℝ) * B ^ d := by positivity
    calc Cconv * (2 * P * (Cv3 * 16 * (J : ℝ) * B ^ d))
        = 32 * P * Cv3 * Cconv * (J : ℝ) * B ^ d := by ring
      _ ≤ 64 * P * Cv3 * Cconv * (J : ℝ) * B ^ d := by nlinarith
  have htotal := add_le_add (add_le_add hb1 hb2) hb3
  change (∫ u : ℝ, (1 - u / L) *
      (P * (2 * u) * Cv * S3 u + Q * Bv * nu⁻¹ * Cv * S u +
        Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) ∂Tv) ≤
    forceScaleD B c nu d Cv Cv3 Cconv Bv Cbox P Q
  rw [hsplit]
  refine htotal.trans ?_
  rw [show Cconv * (2 * P * A3 + Q * Bv * nu⁻¹ * A2) =
      Cconv * (2 * P * A3) + Cconv * (Q * Bv * nu⁻¹ * A2) by ring]
  calc (128 * P * Cv * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d +
        32 * Q * Bv * nu⁻¹ * Cv * (J : ℝ) * B ^ (2 * d)) +
        (Cconv * (2 * P * A3) + Cconv * (Q * Bv * nu⁻¹ * A2))
      ≤ (128 * P * Cv * (J : ℝ) * (1 + Real.log (1 / c)) * B ^ d +
        32 * Q * Bv * nu⁻¹ * Cv * (J : ℝ) * B ^ (2 * d)) +
        (64 * P * Cv3 * Cconv * (J : ℝ) * B ^ d +
          1024 * Q * Bv * Cbox * Cconv * (J : ℝ) * nu⁻¹ * B ^ (2 * d)) := by
        linarith [hcentP_le, hcentQ_le]
    _ = forceScaleD B c nu d Cv Cv3 Cconv Bv Cbox P Q := by
        unfold forceScaleD
        ring


end RieszChaos.N2
