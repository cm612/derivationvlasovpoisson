module

public import RieszChaos.ProofsB.N2Force.N2ForceMain
public import RieszChaos.ProofsB.N2.N2RowL1

/-!
# N2: force-weighted bounds for `A` and `LU` at fixed scales
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

noncomputable def forceScaleA (B c d Cv Cv3 Cconv : ℝ) : ℝ :=
  64 * (shellJ B c : ℝ) * (1 + Cv + Cv3 * Cconv) * B ^ (2 * d)

/-- Row force-weighted bounds for `A` and `LU` at fixed scales. -/
lemma weighted_n2A_LU_row_le
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu L h₁ Cv Cv3 Cconv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu)
    (hcB : c ≤ B) (h2B : 2 * B ≤ 1) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L)
    (hCv0 : 0 ≤ Cv) (hCv30 : 0 ≤ Cv3) (hCconv0 : 0 ≤ Cconv) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv3 * a ^ 3)
    (p : Phase)
    (hWint : Integrable (fun x : Phase => forceWeight α p x) (vlasovMeasure f s))
    (hWconv : (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv) :
    Integrable (fun x : Phase => forceWeight α p x *
        ‖n2A α f χ B c nu L s Φ p x‖) (vlasovMeasure f s) ∧
      (∫ x : Phase, forceWeight α p x *
          ‖n2A α f χ B c nu L s Φ p x‖ ∂(vlasovMeasure f s)) ≤
        forceScaleA B c d Cv Cv3 Cconv ∧
      Integrable (fun x : Phase => forceWeight α p x *
        ‖n2LU α f χ B c nu L s Φ p x‖) (vlasovMeasure f s) ∧
        (∫ x : Phase, forceWeight α p x *
          ‖n2LU α f χ B c nu L s Φ p x‖ ∂(vlasovMeasure f s)) ≤
          forceScaleA B c d Cv Cv3 Cconv := by
  have hα0 : 0 < α := by linarith
  have hdα_le : α ≤ 2 - d := by linarith
  let μ := vlasovMeasure f s
  let Tv : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) L)
  let J : ℕ := shellJ B c
  let Ccent : ℝ := Cv3 * 16 * (J : ℝ) * B ^ (1 + d)
  let CA : ℝ := forceScaleA B c d Cv Cv3 Cconv
  have hCA_def : CA = 64 * (J : ℝ) * (1 + Cv + Cv3 * Cconv) * B ^ (2 * d) := rfl
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsI
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl, isFiniteMeasure_restrict,
      Real.volume_Ioc]
    simp
  have hBle1 : B ≤ 1 := by linarith [h2B]
  have hBpow1 : 0 ≤ B ^ (1 + d) := Real.rpow_nonneg hB.le _
  have hBpow2 : 0 ≤ B ^ (2 * d) := Real.rpow_nonneg hB.le _
  have hCcent0 : 0 ≤ Ccent := by
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    positivity
  have hCA0 : 0 ≤ CA := by
    rw [hCA_def]
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    positivity
  have hBpow_le : B ^ (1 + d) ≤ B ^ (2 * d) :=
    Real.rpow_le_rpow_of_exponent_ge hB hBle1 (by linarith [hdhalf])
  -- integrability and uniform bounds for `n2A`, `n2LU`
  have hRowL1 := RowL1Bound_n2A_LU_of_scales (f := f) (Φ := Φ)
    hα0 hbase hframe hχ hB hc hnu hcB h2B hdα_le hd0 hdhalf hL0 hL1 hs hCv30 hvisit3
  have hboundA : ∀ x : Phase, ‖n2A α f χ B c nu L s Φ p x‖ ≤ 2 * c ^ (-α) := by
    intro x
    have hC0 : 0 ≤ 2 * c ^ (-α) := by positivity
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (C := 2 * c ^ (-α))
      (f := fun u : ℝ => (1 - u / L) • centredKernel α f χ B c nu Φ (s + u) s p x) ?_
    · have hsub : n2A α f χ B c nu L s Φ p x =
          ∫ u : ℝ in (0 : ℝ)..L, (1 - u / L) •
            centredKernel α f χ B c nu Φ (s + u) s p x := rfl
      rw [hsub]
      refine h.trans ?_
      calc (2 * c ^ (-α)) * |L - 0| = 2 * c ^ (-α) * L := by
            rw [sub_zero, abs_of_pos hL0]
        _ ≤ 2 * c ^ (-α) * 1 := mul_le_mul_of_nonneg_left hL1 hC0
        _ = 2 * c ^ (-α) := mul_one _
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
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc (1 - u / L) * ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ≤ 1 * (2 * c ^ (-α)) := by
            refine mul_le_mul hle1 ?_ (norm_nonneg _) (by norm_num)
            exact norm_centredKernel_le_two_cpow hα0 hbase hframe hχ hB hc hnu hcB
              hrI hsI p x
        _ = 2 * c ^ (-α) := one_mul _
  have hboundLU : ∀ x : Phase, ‖n2LU α f χ B c nu L s Φ p x‖ ≤ 2 * c ^ (-α) := by
    intro x
    have hC0 : 0 ≤ 2 * c ^ (-α) := by positivity
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (C := 2 * c ^ (-α))
      (f := fun u : ℝ => centredKernel α f χ B c nu Φ (s + u) s p x) ?_
    · have hsub : n2LU α f χ B c nu L s Φ p x =
          ∫ u : ℝ in (0 : ℝ)..L, centredKernel α f χ B c nu Φ (s + u) s p x := rfl
      rw [hsub]
      refine h.trans ?_
      calc (2 * c ^ (-α)) * |L - 0| = 2 * c ^ (-α) * L := by
            rw [sub_zero, abs_of_pos hL0]
        _ ≤ 2 * c ^ (-α) * 1 := mul_le_mul_of_nonneg_left hL1 hC0
        _ = 2 * c ^ (-α) := mul_one _
    · intro u hu
      rw [uIoc_of_le hL0.le] at hu
      have hrI : s + u ∈ profileTimeInterval T := by
        refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
        linarith [hs.2, hu.2, hL1]
      exact norm_centredKernel_le_two_cpow hα0 hbase hframe hχ hB hc hnu hcB hrI hsI p x
  have hFA_int : Integrable (fun x : Phase => forceWeight α p x *
      ‖n2A α f χ B c nu L s Φ p x‖) μ := by
    have hmeas : AEStronglyMeasurable (fun x : Phase => forceWeight α p x *
        ‖n2A α f χ B c nu L s Φ p x‖) μ :=
      hWint.aestronglyMeasurable.mul (hRowL1.1.1 p).aestronglyMeasurable
    refine Integrable.mono' (hWint.const_mul (2 * c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hboundA x) (forceWeight_nonneg α p x)
  have hFLU_int : Integrable (fun x : Phase => forceWeight α p x *
      ‖n2LU α f χ B c nu L s Φ p x‖) μ := by
    have hmeas : AEStronglyMeasurable (fun x : Phase => forceWeight α p x *
        ‖n2LU α f χ B c nu L s Φ p x‖) μ :=
      hWint.aestronglyMeasurable.mul (hRowL1.2.1 p).aestronglyMeasurable
    refine Integrable.mono' (hWint.const_mul (2 * c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hboundLU x) (forceWeight_nonneg α p x)
  -- integrability of the time majorant on the product
  have hMprod_int : Integrable (fun q : ℝ × Phase => forceWeight α p q.2 *
      ‖centredKernel α f χ B c nu Φ (s + q.1) s p q.2‖) (Tv.prod μ) := by
    have hmeasM : AEStronglyMeasurable
        (fun q : ℝ × Phase => ‖centredKernel α f χ B c nu Φ (s + q.1) s p q.2‖)
        (Tv.prod μ) :=
      (aeStronglyMeasurable_centred_time_row (f := f) (Φ := Φ) hframe hs hL0.le hL1
        hχ hB hc hnu p).norm
    have hmeasW : AEStronglyMeasurable
        (fun q : ℝ × Phase => forceWeight α p q.2) (Tv.prod μ) :=
      hWint.aestronglyMeasurable.comp_snd
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × Phase => forceWeight α p q.2 *
          ‖centredKernel α f χ B c nu Φ (s + q.1) s p q.2‖) (Tv.prod μ) :=
      hmeasW.mul hmeasM
    have hmaj : Integrable (fun q : ℝ × Phase => (2 * c ^ (-α)) * forceWeight α p q.2)
        (Tv.prod μ) := (hWint.comp_snd Tv).const_mul (2 * c ^ (-α))
    have hmem_q : ∀ᵐ q ∂(Tv.prod μ), q.1 ∈ Set.Ioc (0 : ℝ) L := by
      have hEq : Tv.prod μ = (volume.prod μ).restrict
          (Set.Ioc (0 : ℝ) L ×ˢ (Set.univ : Set Phase)) := by
        dsimp only [Tv]
        rw [← Measure.prod_restrict (μ := volume) (ν := μ) (s := Set.Ioc (0 : ℝ) L)
          (t := Set.univ)]
        simp
      rw [hEq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
      exact hq.1
    refine Integrable.mono' hmaj hmeas ?_
    filter_upwards [hmem_q] with q hq
    have hu : q.1 ∈ Set.Ioc (0 : ℝ) L := hq
    have hrI : s + q.1 ∈ profileTimeInterval T := by
      refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
      linarith [hs.2, hu.2, hL1]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (forceWeight_nonneg α p q.2) (norm_nonneg _))]
    have hKle := norm_centredKernel_le_two_cpow hα0 hbase hframe hχ hB hc hnu hcB
      hrI hsI p q.2
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p q.2)
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range J,
    shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)
  let R : ℝ → ℝ := fun u => Cv * S u + Ccent * Cconv
  have hRint : Integrable R Tv := by
    have hterm_int : ∀ j ∈ Finset.range J,
        Integrable (fun u : ℝ => shellM B d j * (shellA B j) ^ 3 *
          (shellA B j + u) ^ (-2 + d)) Tv := by
      intro j _
      exact (integrable_shifted_rpow_Tv (a := shellA B j) (d := d)
        (shellA_pos hB j) hL0 (by linarith : -2 + d < 0)).const_mul _
    have hS_int : Integrable S Tv := by
      dsimp only [S]
      exact MeasureTheory.integrable_finsetSum _ hterm_int
    exact (hS_int.const_mul Cv).add (integrable_const (Ccent * Cconv))
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) L,
      (∫ x : Phase, forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂μ) ≤ R u := by
    intro u hu
    have h := weighted_centredKernel_integral_le_row (f := f) (Φ := Φ)
      hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hB hc hnu hcB h2B hL0 hL1 h2BL
      (Cv := Cv) (Cv3 := Cv3) (Cconv := Cconv)
      hCv0 hCv30 hCconv0 hLh hvisit hs hvisit3 hu p hWint hWconv
    simpa [R, S, Ccent, J, μ] using h
  have hphiA_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) := by
    fun_prop
  have hphi0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ (1 - u / L : ℝ) := by
    intro u hu
    rw [sub_nonneg, div_le_one hL0]
    exact hu.2
  have hphi1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, (1 - u / L : ℝ) ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
    linarith
  have hFleA : ∀ x : Phase, forceWeight α p x * ‖n2A α f χ B c nu L s Φ p x‖ ≤
      ∫ u : ℝ, (1 - u / L) * (forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) ∂Tv := by
    intro x
    have h1 := norm_n2A_le_integral_centredKernel (α := α) (f := f) (χ := χ)
      (B := B) (c := c) (nu := nu) (L := L) (s := s) (Φ := Φ) hL0 p x
    have hle : forceWeight α p x * ‖n2A α f χ B c nu L s Φ p x‖ ≤
        forceWeight α p x * ∫ u : ℝ, (1 - u / L) *
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) :=
      mul_le_mul_of_nonneg_left h1 (forceWeight_nonneg α p x)
    have hEq : forceWeight α p x * (∫ u : ℝ, (1 - u / L) *
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
        ∫ u : ℝ, (1 - u / L) * (forceWeight α p x *
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) ∂Tv := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [Tv]
      ring
    exact hle.trans_eq hEq
  have hWA := weighted_integral_majorant_le (μ := μ) (L := L) hL0
    (W := fun x : Phase => forceWeight α p x) (forceWeight_nonneg α p) hWint
    (F := fun x : Phase => ‖n2A α f χ B c nu L s Φ p x‖) hFA_int
    (M := fun (u : ℝ) (x : Phase) => ‖centredKernel α f χ B c nu Φ (s + u) s p x‖)
    (by intro u hu x; exact norm_nonneg _) hMprod_int
    hphiA_cont hphi0 hphi1 hFleA hRint hpt
  have hRnonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ R u := by
    intro u hu
    dsimp only [R]
    have hS0 : 0 ≤ S u := by
      dsimp only [S]
      exact Finset.sum_nonneg fun j _ => mul_nonneg
        (mul_nonneg (shellM_nonneg hB d j) (pow_nonneg (shellA_pos hB j).le 3))
        (Real.rpow_nonneg (by
          have : 0 ≤ u := hu.1.le
          exact add_pos (shellA_pos hB j) (lt_of_lt_of_le hu.1 (le_refl u)) |>.le
          ) _)
    exact add_nonneg (mul_nonneg hCv0 hS0) (mul_nonneg hCcent0 hCconv0)
  have htimeR : (∫ u : ℝ, R u ∂Tv) ≤ CA := by
    have hS_bound : (∫ u : ℝ, S u ∂Tv) ≤ 32 * (J : ℝ) * B ^ (2 * d) := by
      have h := integral_phi_shellSum_le (B := B) (c := c) (d := d) hB hc hd0 hdhalf hL0
        (φ := fun _ => (1 : ℝ)) continuous_const
        (fun u hu => by norm_num) (fun u hu => by norm_num)
      simpa [S, J, Tv] using h
    have hEq : (∫ u : ℝ, R u ∂Tv) =
        Cv * (∫ u : ℝ, S u ∂Tv) + (Ccent * Cconv) * L := by
      dsimp only [R]
      have hS_int : Integrable S Tv := by
        have hterm_int : ∀ j ∈ Finset.range J,
            Integrable (fun u : ℝ => shellM B d j * (shellA B j) ^ 3 *
              (shellA B j + u) ^ (-2 + d)) Tv := by
          intro j _
          exact (integrable_shifted_rpow_Tv (a := shellA B j) (d := d)
            (shellA_pos hB j) hL0 (by linarith : -2 + d < 0)).const_mul _
        dsimp only [S]
        exact MeasureTheory.integrable_finsetSum _ hterm_int
      rw [integral_add (hS_int.const_mul Cv) (integrable_const (Ccent * Cconv)),
        integral_const_mul, integral_const]
      rw [Tv_real_univ hL0]
      ring
    rw [hEq]
    have hcent_le : (Ccent * Cconv) * L ≤ Cv3 * 16 * (J : ℝ) * Cconv * B ^ (2 * d) := by
      dsimp only [Ccent]
      have hcoef : 0 ≤ Cv3 * 16 * (J : ℝ) * Cconv := by positivity
      calc Cv3 * 16 * (J : ℝ) * B ^ (1 + d) * Cconv * L
          = Cv3 * 16 * (J : ℝ) * Cconv * (B ^ (1 + d) * L) := by ring
        _ ≤ Cv3 * 16 * (J : ℝ) * Cconv * (B ^ (2 * d) * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ hcoef
            exact mul_le_mul hBpow_le hL1 hL0.le hBpow2
        _ = Cv3 * 16 * (J : ℝ) * Cconv * B ^ (2 * d) := by ring
    have hraw_le : Cv * (∫ u : ℝ, S u ∂Tv) ≤ 32 * Cv * ((J : ℝ) * B ^ (2 * d)) := by
      calc Cv * (∫ u : ℝ, S u ∂Tv)
          ≤ Cv * (32 * (J : ℝ) * B ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hS_bound hCv0
        _ = 32 * Cv * ((J : ℝ) * B ^ (2 * d)) := by ring
    have hsum_le : 32 * Cv * ((J : ℝ) * B ^ (2 * d)) +
        Cv3 * 16 * (J : ℝ) * Cconv * B ^ (2 * d) ≤ CA := by
      rw [hCA_def]
      have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ 1 + Cv + Cv3 * Cconv := by positivity
      have h2 : 32 * Cv ≤ 32 * (1 + Cv + Cv3 * Cconv) := by nlinarith
      have h3 : Cv3 * 16 * Cconv ≤ 32 * (1 + Cv + Cv3 * Cconv) := by nlinarith
      have h4 : 0 ≤ (J : ℝ) * B ^ (2 * d) := mul_nonneg hJ0 hBpow2
      calc 32 * Cv * ((J : ℝ) * B ^ (2 * d)) +
            Cv3 * 16 * (J : ℝ) * Cconv * B ^ (2 * d)
          = (32 * Cv + Cv3 * 16 * Cconv) * ((J : ℝ) * B ^ (2 * d)) := by ring
        _ ≤ (32 * (1 + Cv + Cv3 * Cconv) + 32 * (1 + Cv + Cv3 * Cconv)) *
              ((J : ℝ) * B ^ (2 * d)) := by
              refine mul_le_mul_of_nonneg_right ?_ h4
              linarith
        _ = 64 * (J : ℝ) * (1 + Cv + Cv3 * Cconv) * B ^ (2 * d) := by ring
    linarith
  have htimeA : (∫ u : ℝ, (1 - u / L) * R u ∂Tv) ≤ CA := by
    have hRmeas : AEStronglyMeasurable R Tv := hRint.aestronglyMeasurable
    have hphi_meas : AEStronglyMeasurable (fun u : ℝ => (1 - u / L : ℝ)) Tv :=
      hphiA_cont.aestronglyMeasurable
    have hbound : ∀ᵐ u ∂Tv, ‖(1 - u / L : ℝ)‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hphi0 u hu)]
      exact hphi1 u hu
    have hprod_int : Integrable (fun u : ℝ => (1 - u / L) * R u) Tv := by
      exact hRint.bdd_mul hphi_meas hbound
    have hle : ∀ᵐ u ∂Tv, (1 - u / L) * R u ≤ R u := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
        with u hu
      exact mul_le_of_le_one_left (hRnonneg u hu) (hphi1 u hu)
    exact (integral_mono_ae hprod_int hRint hle).trans htimeR
  have hintA : (∫ x : Phase, forceWeight α p x *
      ‖n2A α f χ B c nu L s Φ p x‖ ∂μ) ≤ CA := hWA.trans htimeA
  -- `LU` similarly, with `φ = 1`
  have hFleLU : ∀ x : Phase, forceWeight α p x * ‖n2LU α f χ B c nu L s Φ p x‖ ≤
      ∫ u : ℝ, (1 : ℝ) * (forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) ∂Tv := by
    intro x
    have h1 := norm_n2LU_le_integral_centredKernel (α := α) (f := f) (χ := χ)
      (B := B) (c := c) (nu := nu) (L := L) (s := s) (Φ := Φ) hL0 p x
    have hle : forceWeight α p x * ‖n2LU α f χ B c nu L s Φ p x‖ ≤
        forceWeight α p x * ∫ u : ℝ, ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) :=
      mul_le_mul_of_nonneg_left h1 (forceWeight_nonneg α p x)
    have hEq : forceWeight α p x * (∫ u : ℝ,
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
        ∫ u : ℝ, (1 : ℝ) * (forceWeight α p x *
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) ∂Tv := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [Tv]
      ring
    exact hle.trans_eq hEq
  have hWLU := weighted_integral_majorant_le (μ := μ) (L := L) hL0
    (W := fun x : Phase => forceWeight α p x) (forceWeight_nonneg α p) hWint
    (F := fun x : Phase => ‖n2LU α f χ B c nu L s Φ p x‖) hFLU_int
    (M := fun (u : ℝ) (x : Phase) => ‖centredKernel α f χ B c nu Φ (s + u) s p x‖)
    (by intro u hu x; exact norm_nonneg _) hMprod_int
    (φ := fun _ : ℝ => (1 : ℝ)) continuous_const
    (fun u hu => by norm_num) (fun u hu => by norm_num) hFleLU hRint hpt
  have htimeLU : (∫ u : ℝ, (1 : ℝ) * R u ∂Tv) ≤ CA := by
    have hEq : (∫ u : ℝ, (1 : ℝ) * R u ∂Tv) = ∫ u : ℝ, R u ∂Tv := by
      refine integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [hEq]
    exact htimeR
  have hintLU : (∫ x : Phase, forceWeight α p x *
      ‖n2LU α f χ B c nu L s Φ p x‖ ∂μ) ≤ CA := hWLU.trans htimeLU
  exact ⟨hFA_int, hintA, hFLU_int, hintLU⟩



end RieszChaos.N2
