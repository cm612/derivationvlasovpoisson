module

public import VPFPChaos.Tracking.H3.Close.Kernel
public import VPFPChaos.Tracking.F2.BiasRefData
public import VPFPChaos.Tracking.H3MGFInitial
public import VPFPChaos.Tracking.S1.PosExistence
public import Mathlib.Probability.Moments.Variance

/-!
# H3 centred moment: second-moment bound from the density of `ρ_t`

This module proves the moment fields of `trkH3Close_MomentInput` that follow
from the centred identity for the backward test, without any general Dynkin
argument.  The identity is taken in the flexible form

`u 0 z = ∫ w, J_a(y0, X (z, w), jc0) ∂W`

for an endpoint map `X` agreeing almost surely with the reference position
`γ (z, w) t` under `oneLaw fIn W`.  This covers both the canonical fixed-noise
flow endpoint `trkS2_flowMap` (used by `trkH3Close_CentredIdentity`) and the
`γ` form directly.

The analytic ingredients are:

* the bounded-density domination `ρ_t ≤ M₀ • volume` of
  `F2.trkP3_rho_dominated_refData`;
* the squared `L²` bound `∫ J_a² ≤ C a⁻¹` of
  `H3Close.trkH3M7_Ja_sq_integral_le_of_le_smul`.

The constants depend only on `T, C₀, m, κ, φ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal ProbabilityTheory
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open ProbabilityTheory

/-- Integrals against `initialMeasure fIn` written against the density `fIn`. -/
lemma trkH3M3_integral_initialMeasure {fIn g : Phase → ℝ}
    (hf_meas : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) :
    (∫ z : Phase, g z * fIn z) = ∫ z : Phase, g z ∂(initialMeasure fIn) := by
  unfold initialMeasure
  change (∫ z : Phase, g z * fIn z) =
    ∫ z : Phase, g z ∂(volume.withDensity (ENNReal.ofReal ∘ fIn))
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hf_meas)
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change g z * fIn z = (ENNReal.ofReal (fIn z)).toReal • g z
  rw [ENNReal.toReal_ofReal (hnn z), smul_eq_mul, mul_comm]

set_option maxHeartbeats 800000 in
/-- **Centred second-moment bound from a generalised centred identity.** -/
theorem trkH3M_second_moment_gen
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH3_Mollifier φ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      ∀ (C₀' : ℝ) (N : ℕ), 2 ≤ N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (X : Phase × C(ℝ≥0, Pos) → Pos),
        (∀ᵐ p ∂(oneLaw fIn W), X p = (γ p t).1) →
      ∀ (y0 : Pos) (jc0 : Fin 3) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ),
        (mfun t = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0) →
        (∀ z : Phase, u 0 z =
          ∫ w : C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (X (z, w)) jc0 ∂W) →
        ∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ C2 / trkH3_a N := by
  obtain ⟨Mρ, hMρpos, hMρ⟩ := VPFPChaos.Tracking.F2.trkP3_rho_dominated_refData hT hm hκ
  obtain ⟨CJ, hCJ0, hCJ⟩ := trkH3M7_Ja_sq_integral_le_of_le_smul hφ
  refine ⟨Mρ * CJ, mul_nonneg hMρpos.le hCJ0, ?_⟩
  intro ν hν0 hν1 C₀' N hN fIn W E γ hD t ht X hX_ae y0 jc0 u mfun hmf hu
  let a : ℝ := trkH3_a N
  have ha : 0 < a := trkH3_a_pos hN
  let J : Pos → ℝ := fun x => trkH3_Ja φ a y0 x jc0
  have hJcont : Continuous J := trkH3M7_Ja_continuous hφ ha y0 jc0
  have hJmeas : Measurable J := hJcont.measurable
  obtain ⟨CB, hCB0, hCB⟩ := trkH3M7_Ja_bound hφ
  have hJbd : ∀ x : Pos, |J x| ≤ CB * a ^ (-(2 : ℝ)) := by
    intro x
    simpa [J, Real.norm_eq_abs] using hCB a ha y0 x jc0
  let m : ℝ := mfun t
  have hm_eq : m = trkH3_m φ a fIn W γ t y0 jc0 := by
    simpa [m, a] using hmf
  let μ : Measure Phase := initialMeasure fIn
  let π : Measure (Phase × C(ℝ≥0, Pos)) := μ.prod W
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hπeq : π = oneLaw fIn W := rfl
  haveI hπprob : IsProbabilityMeasure π := by dsimp [π]; infer_instance
  haveI hone : IsProbabilityMeasure (oneLaw fIn W) := by rw [← hπeq]; infer_instance
  let F : Phase × C(ℝ≥0, Pos) → ℝ := fun p => J (X p)
  have huF : ∀ z : Phase, u 0 z = ∫ w : C(ℝ≥0, Pos), F (z, w) ∂W := by
    intro z; simpa [F, J, a] using hu z
  have hγ_ae : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1) π := by
    rw [hπeq]; exact (hD.aemeasurable t ht).fst
  have hX_ae_prod : X =ᵐ[π] (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1) := by
    change X =ᵐ[oneLaw fIn W] (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
    exact hX_ae
  have hX_meas : AEMeasurable X π :=
    (aemeasurable_congr hX_ae_prod).mpr hγ_ae
  have hFae : AEMeasurable F π := by
    have h := hJmeas.comp_aemeasurable hX_meas
    simpa [F, Function.comp_def] using h
  have hFbd : ∀ p : Phase × C(ℝ≥0, Pos), ‖F p‖ ≤ CB * a ^ (-(2 : ℝ)) := by
    intro p
    have h := hJbd (X p)
    simpa [F, Real.norm_eq_abs] using h
  have hFint : Integrable F π :=
    Integrable.of_bound hFae.aestronglyMeasurable _ (ae_of_all _ fun p => hFbd p)
  have hu_bd : ∀ z : Phase, |u 0 z| ≤ CB * a ^ (-(2 : ℝ)) := by
    intro z
    rw [huF z]
    have hbound : ∀ᵐ w ∂W, ‖F (z, w)‖ ≤ CB * a ^ (-(2 : ℝ)) :=
      ae_of_all _ fun w => hFbd (z, w)
    have h := norm_integral_le_of_norm_le_const hbound
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hu_ae : AEStronglyMeasurable (fun z : Phase => u 0 z) μ := by
    have hFae' : AEStronglyMeasurable F (μ.prod W) := by
      simpa [π] using hFae.aestronglyMeasurable
    have hInt : AEStronglyMeasurable
        (fun z : Phase => ∫ w : C(ℝ≥0, Pos), F (z, w) ∂W) μ :=
      hFae'.integral_prod_right'
    refine hInt.congr ?_
    filter_upwards with z
    exact (huF z).symm
  have hleft_ae : AEStronglyMeasurable (fun z : Phase => (u 0 z - m) ^ 2) μ := by
    have hsub : AEStronglyMeasurable (fun z : Phase => u 0 z - m) μ :=
      hu_ae.sub aestronglyMeasurable_const
    convert hsub.mul hsub using 1
    ext z
    simp [Pi.mul_apply, pow_two]
  have hleft_bd : ∀ z : Phase,
      ‖(u 0 z - m) ^ 2‖ ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
    intro z
    have h1 : |u 0 z - m| ≤ CB * a ^ (-(2 : ℝ)) + |m| := by
      calc |u 0 z - m| ≤ |u 0 z| + |m| := abs_sub _ _
        _ ≤ CB * a ^ (-(2 : ℝ)) + |m| := add_le_add (hu_bd z) le_rfl
    have h2 : (u 0 z - m) ^ 2 ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (u 0 z - m)) h1 2
      simpa [sq_abs] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  have hleft_int : Integrable (fun z : Phase => (u 0 z - m) ^ 2) μ :=
    Integrable.of_bound hleft_ae _ (ae_of_all _ fun z => hleft_bd z)
  have hGae : AEStronglyMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (F p - m) ^ 2)
      (μ.prod W) := by
    have hFae' : AEStronglyMeasurable F (μ.prod W) := by
      simpa [π] using hFae.aestronglyMeasurable
    have hsub : AEStronglyMeasurable (fun p : Phase × C(ℝ≥0, Pos) => F p - m)
        (μ.prod W) := hFae'.sub aestronglyMeasurable_const
    convert hsub.mul hsub using 1
    ext p
    simp [Pi.mul_apply, pow_two]
  have hGbd : ∀ p : Phase × C(ℝ≥0, Pos),
      ‖(F p - m) ^ 2‖ ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
    intro p
    have h1 : |F p - m| ≤ CB * a ^ (-(2 : ℝ)) + |m| := by
      calc |F p - m| ≤ |F p| + |m| := abs_sub _ _
        _ ≤ CB * a ^ (-(2 : ℝ)) + |m| := by
            have h := hJbd (X p)
            have hFabs : |F p| ≤ CB * a ^ (-(2 : ℝ)) := by simpa [F] using h
            exact add_le_add hFabs le_rfl
    have h2 : (F p - m) ^ 2 ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (F p - m)) h1 2
      simpa [sq_abs] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  have hGint : Integrable (fun p : Phase × C(ℝ≥0, Pos) => (F p - m) ^ 2)
      (μ.prod W) :=
    Integrable.of_bound hGae _ (ae_of_all _ fun p => hGbd p)
  have hFint' : Integrable F (μ.prod W) := by simpa [π] using hFint
  have hFfib := hFint'.prod_right_ae
  have hGfib := hGint.prod_right_ae
  have hconv : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ => t ^ 2) :=
    Even.convexOn_pow (by norm_num : Even 2)
  have hcont_sq : ContinuousOn (fun t : ℝ => t ^ 2) (univ : Set ℝ) :=
    (continuous_pow 2).continuousOn
  have hjensen_ae : ∀ᵐ z ∂μ, (u 0 z - m) ^ 2 ≤
      ∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ^ 2 ∂W := by
    filter_upwards [hFfib, hGfib] with z hFz hGz
    have hIntSub : Integrable (fun w : C(ℝ≥0, Pos) => F (z, w) - m) W :=
      hFz.sub (integrable_const m)
    have hJ := hconv.map_integral_le hcont_sq isClosed_univ
      (ae_of_all _ fun w => Set.mem_univ _) hIntSub hGz
    have hint_eq : (∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ∂W) = u 0 z - m := by
      rw [integral_sub hFz (integrable_const m), integral_const, probReal_univ]
      simp [huF z]
    rw [hint_eq] at hJ
    exact hJ
  have hGint_fun : Integrable
      (fun z : Phase => ∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ^ 2 ∂W) μ :=
    hGint.integral_prod_left
  have hint_le : ∫ z : Phase, (u 0 z - m) ^ 2 ∂μ ≤
      ∫ z : Phase, (∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ^ 2 ∂W) ∂μ :=
    integral_mono_ae hleft_int hGint_fun hjensen_ae
  have hprod : ∫ z : Phase,
        (∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ^ 2 ∂W) ∂μ =
      ∫ p : Phase × C(ℝ≥0, Pos), (F p - m) ^ 2 ∂(μ.prod W) :=
    (integral_prod (fun p : Phase × C(ℝ≥0, Pos) => (F p - m) ^ 2) hGint).symm
  let ρ : Measure Pos := trkH3_rho fIn W γ t
  have hρprob : IsProbabilityMeasure ρ := by
    dsimp [ρ]; unfold trkH3_rho; infer_instance
  have hmρ : ∫ x : Pos, J x ∂ρ = m := by
    rw [hm_eq]; simp [trkH3_m, J, ρ]
  have hF_eq : (fun p : Phase × C(ℝ≥0, Pos) => F p) =ᵐ[oneLaw fIn W]
      (fun p : Phase × C(ℝ≥0, Pos) => J (γ p t).1) := by
    filter_upwards [hX_ae] with p hp
    simp [F, hp]
  have hG_eq : (fun p : Phase × C(ℝ≥0, Pos) => (F p - m) ^ 2) =ᵐ[oneLaw fIn W]
      (fun p : Phase × C(ℝ≥0, Pos) => (J (γ p t).1 - m) ^ 2) := by
    filter_upwards [hX_ae] with p hp
    simp [F, hp]
  have hpush : ∫ p : Phase × C(ℝ≥0, Pos), (F p - m) ^ 2 ∂(μ.prod W) =
      ∫ x : Pos, (J x - m) ^ 2 ∂ρ := by
    calc ∫ p : Phase × C(ℝ≥0, Pos), (F p - m) ^ 2 ∂(μ.prod W)
        = ∫ p : Phase × C(ℝ≥0, Pos), (F p - m) ^ 2 ∂(oneLaw fIn W) := rfl
      _ = ∫ p : Phase × C(ℝ≥0, Pos), (J (γ p t).1 - m) ^ 2 ∂(oneLaw fIn W) :=
            integral_congr_ae hG_eq
      _ = ∫ x : Pos, (J x - m) ^ 2 ∂ρ := by
            unfold ρ trkH3_rho
            have hγ_one : AEMeasurable
                (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1) (oneLaw fIn W) :=
              (hD.aemeasurable t ht).fst
            have hg_ae : AEStronglyMeasurable (fun x : Pos => (J x - m) ^ 2)
                (Measure.map (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
                  (oneLaw fIn W)) :=
              ((hJcont.sub continuous_const).pow 2).measurable.aestronglyMeasurable
            rw [integral_map hγ_one hg_ae]
  have hvariance : ∫ x : Pos, (J x - m) ^ 2 ∂ρ ≤ ∫ x : Pos, J x ^ 2 ∂ρ := by
    have hve := ProbabilityTheory.variance_eq_integral (μ := ρ) (X := J) hJmeas.aemeasurable
    rw [hmρ] at hve
    rw [← hve]
    have hle := ProbabilityTheory.variance_le_expectation_sq (μ := ρ) (X := J)
      hJmeas.aestronglyMeasurable
    simpa [Pi.pow_apply] using hle
  have hdom : ρ ≤ ENNReal.ofReal Mρ • (volume : Measure Pos) := by
    have h := hMρ ν hν0 hν1 C₀' N fIn W E γ hD t ht
    simpa [ρ, trkH3_rho, trkP3_rho] using h
  obtain ⟨_hIntSq, hsq_le⟩ := hCJ a ha y0 jc0 ρ Mρ hMρpos.le hdom
  have hsq_bound : ∫ x : Pos, J x ^ 2 ∂ρ ≤ Mρ * (CJ * a⁻¹) := by
    simpa [J] using hsq_le
  have hμeq : ∫ z : Phase, (u 0 z - m) ^ 2 * fIn z =
      ∫ z : Phase, (u 0 z - m) ^ 2 ∂μ := by
    rw [trkH3M3_integral_initialMeasure (fIn := fIn)
      (g := fun z : Phase => (u 0 z - m) ^ 2) hD.measurable hD.nonneg]
  have hfinal_eq : Mρ * (CJ * a⁻¹) = (Mρ * CJ) / trkH3_a N := by
    dsimp [a]
    rw [div_eq_mul_inv, ← mul_assoc]
  calc ∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z
      = ∫ z : Phase, (u 0 z - m) ^ 2 * fIn z := rfl
    _ = ∫ z : Phase, (u 0 z - m) ^ 2 ∂μ := hμeq
    _ ≤ ∫ z : Phase, (∫ w : C(ℝ≥0, Pos), (F (z, w) - m) ^ 2 ∂W) ∂μ := hint_le
    _ = ∫ p : Phase × C(ℝ≥0, Pos), (F p - m) ^ 2 ∂(μ.prod W) := hprod
    _ = ∫ x : Pos, (J x - m) ^ 2 ∂ρ := hpush
    _ ≤ ∫ x : Pos, J x ^ 2 ∂ρ := hvariance
    _ ≤ Mρ * (CJ * a⁻¹) := hsq_bound
    _ = (Mρ * CJ) / trkH3_a N := hfinal_eq

set_option maxHeartbeats 800000 in
/-- **Second-moment package from a generalised centred identity.**  Supplies the
square integrability, the `C₂ / a` second-moment bound and the uniform `K`
estimate, with constants depending only on `T, C₀, m, κ, φ`. -/
theorem trkH3M_moment_fields_gen
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH3_Mollifier φ) :
    ∃ C2 K : ℝ, 0 ≤ C2 ∧ 0 ≤ K ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      ∀ (C₀' : ℝ) (N : ℕ), 2 ≤ N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (X : Phase × C(ℝ≥0, Pos) → Pos),
        (∀ᵐ p ∂(oneLaw fIn W), X p = (γ p t).1) →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        trkH3_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (mfun t = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0) →
        (∀ z : Phase, u 0 z =
          ∫ w : C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (X (z, w)) jc0 ∂W) →
        Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume ∧
        (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ C2 / trkH3_a N) ∧
        (∀ z : Phase, |(trkH3_a N) ^ 2 * (u 0 z - mfun t)| ≤ K) := by
  obtain ⟨CB, hCB0, hCB⟩ := trkH3M7_Ja_bound hφ
  obtain ⟨C2, hC2, hSecondGen⟩ := trkH3M_second_moment_gen T C0 m κ hT hm hκ φ hφ
  refine ⟨C2, 2 * CB, hC2, mul_nonneg (by norm_num) hCB0, ?_⟩
  intro ν hν0 hν1 C₀' N hN fIn W E γ hD t ht X hX_ae u Gfun hB y0 jc0 mfun hmf hu
  let a : ℝ := trkH3_a N
  have ha : 0 < a := trkH3_a_pos hN
  let J : Pos → ℝ := fun x => trkH3_Ja φ a y0 x jc0
  have hJbd : ∀ x : Pos, |J x| ≤ CB * a ^ (-(2 : ℝ)) := by
    intro x
    simpa [J, Real.norm_eq_abs] using hCB a ha y0 x jc0
  let m : ℝ := mfun t
  have hm_eq : m = trkH3_m φ a fIn W γ t y0 jc0 := by simpa [m, a] using hmf
  have hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hone : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw; infer_instance
  let F : Phase × C(ℝ≥0, Pos) → ℝ := fun p => J (X p)
  have huF : ∀ z : Phase, u 0 z = ∫ w : C(ℝ≥0, Pos), F (z, w) ∂W := by
    intro z; simpa [F, J, a] using hu z
  have hFbd : ∀ p : Phase × C(ℝ≥0, Pos), ‖F p‖ ≤ CB * a ^ (-(2 : ℝ)) := by
    intro p
    have h := hJbd (X p)
    simpa [F, Real.norm_eq_abs] using h
  have hu_bd : ∀ z : Phase, |u 0 z| ≤ CB * a ^ (-(2 : ℝ)) := by
    intro z
    rw [huF z]
    have hbound : ∀ᵐ w ∂W, ‖F (z, w)‖ ≤ CB * a ^ (-(2 : ℝ)) :=
      ae_of_all _ fun w => hFbd (z, w)
    have h := norm_integral_le_of_norm_le_const hbound
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  let ρ : Measure Pos := trkH3_rho fIn W γ t
  have hρprob : IsProbabilityMeasure ρ := by
    dsimp [ρ]; unfold trkH3_rho; infer_instance
  have hmρ : ∫ x : Pos, J x ∂ρ = m := by
    rw [hm_eq]; simp [trkH3_m, J, ρ]
  have hu_cont : Continuous (fun z : Phase => u 0 z) :=
    (hB.contDiff_z 0 ⟨le_rfl, ht.1⟩).continuous
  have hu_meas : Measurable (fun z : Phase => u 0 z) := hu_cont.measurable
  have hfIn_int : Integrable fIn volume := trkH3_fIn_integrable hD hm hκ
  have hsq_meas : Measurable (fun z : Phase => (u 0 z - m) ^ 2) :=
    (hu_meas.sub measurable_const).pow_const 2
  have hsq_ae : AEStronglyMeasurable (fun z : Phase => (u 0 z - m) ^ 2) volume :=
    hsq_meas.aestronglyMeasurable
  have hsq_bd : ∀ z : Phase,
      ‖(u 0 z - m) ^ 2‖ ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
    intro z
    have h1 : |u 0 z - m| ≤ CB * a ^ (-(2 : ℝ)) + |m| := by
      calc |u 0 z - m| ≤ |u 0 z| + |m| := abs_sub _ _
        _ ≤ CB * a ^ (-(2 : ℝ)) + |m| := add_le_add (hu_bd z) le_rfl
    have h2 : (u 0 z - m) ^ 2 ≤ (CB * a ^ (-(2 : ℝ)) + |m|) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (u 0 z - m)) h1 2
      simpa [sq_abs] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h2
  have hint2 : Integrable (fun z : Phase => (u 0 z - m) ^ 2 * fIn z) volume :=
    hfIn_int.bdd_mul (f := fun z : Phase => (u 0 z - m) ^ 2) hsq_ae
      (ae_of_all _ fun z => hsq_bd z)
  have hm_bd : |m| ≤ CB * a ^ (-(2 : ℝ)) := by
    have hbound : ∀ᵐ x ∂ρ, ‖J x‖ ≤ CB * a ^ (-(2 : ℝ)) :=
      ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hJbd x
    have h := norm_integral_le_of_norm_le_const (μ := ρ) hbound
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    rw [← hmρ]; exact h
  have hKbd : ∀ z : Phase, |a ^ 2 * (u 0 z - m)| ≤ 2 * CB := by
    intro z
    have h1 : |u 0 z - m| ≤ 2 * (CB * a ^ (-(2 : ℝ))) := by
      calc |u 0 z - m| ≤ |u 0 z| + |m| := abs_sub _ _
        _ ≤ CB * a ^ (-(2 : ℝ)) + CB * a ^ (-(2 : ℝ)) := add_le_add (hu_bd z) hm_bd
        _ = 2 * (CB * a ^ (-(2 : ℝ))) := by ring
    have hpow : a ^ (2 : ℕ) * a ^ (-(2 : ℝ)) = 1 := by
      have h1' : a ^ (2 : ℕ) = a ^ (2 : ℝ) := (Real.rpow_natCast a 2).symm
      rw [h1', ← Real.rpow_add ha, show (2 : ℝ) + (-(2 : ℝ)) = 0 by norm_num,
        Real.rpow_zero]
    have ha2 : 0 ≤ (a ^ (2 : ℕ) : ℝ) := sq_nonneg a
    calc |a ^ 2 * (u 0 z - m)| = |a ^ 2| * |u 0 z - m| := abs_mul _ _
      _ = a ^ 2 * |u 0 z - m| := by rw [abs_of_nonneg ha2]
      _ ≤ a ^ 2 * (2 * (CB * a ^ (-(2 : ℝ)))) := mul_le_mul_of_nonneg_left h1 ha2
      _ = 2 * CB := by
          rw [show a ^ 2 * (2 * (CB * a ^ (-(2 : ℝ)))) =
            2 * CB * (a ^ (2 : ℕ) * a ^ (-(2 : ℝ))) by ring]
          rw [hpow]; ring
  refine ⟨hint2, ?_, ?_⟩
  · exact hSecondGen ν hν0 hν1 C₀' N hN fIn W E γ hD t ht X hX_ae y0 jc0 u mfun hmf hu
  · intro z
    simpa [a, m] using hKbd z

/-- **Second-moment package with the fixed-noise `flowMap` identity.**  Matches
`trkH3Close_CentredIdentity`, whose field is `F2.trkP3_RefData_s2Field hD`. -/
theorem trkH3M_moment_fields_flow
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH3_Mollifier φ) :
    ∃ C2 K : ℝ, 0 ≤ C2 ∧ 0 ≤ K ∧
      ∀ (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (C₀' : ℝ) (N : ℕ), 2 ≤ N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        trkH3_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (mfun t = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0) →
        (∀ z : Phase, u 0 z =
          ∫ w : C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0
              (VPFPChaos.Tracking.S2.trkS2_flowMap (VPFPChaos.Tracking.F2.trkP3_RefData_s2Field hD)
                hT.le hν0 w 0 t z).1 jc0 ∂W) →
        Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume ∧
        (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ C2 / trkH3_a N) ∧
        (∀ z : Phase, |(trkH3_a N) ^ 2 * (u 0 z - mfun t)| ≤ K) := by
  obtain ⟨C2, K, h1, h2, h⟩ := trkH3M_moment_fields_gen T C0 m κ hT hm hκ φ hφ
  refine ⟨C2, K, h1, h2, ?_⟩
  intro ν hν0 hν1 C₀' N hN fIn W E γ hD t ht u Gfun hB y0 jc0 mfun hmf hu_flow
  let hField := VPFPChaos.Tracking.F2.trkP3_RefData_s2Field hD
  have hX_ae : ∀ᵐ p ∂(oneLaw fIn W),
      (VPFPChaos.Tracking.S2.trkS2_flowMap hField hT.le hν0 p.2 0 t p.1).1 = (γ p t).1 := by
    filter_upwards [VPFPChaos.Tracking.F2.trkP3_RefData_eq_refPath hT hD hν0] with p hp
    have hpt := hp t ht
    have hfm := VPFPChaos.Tracking.S3.trkS3_refPath_eq_flowMap hField hT.le hν0 p.2 p.1 ht
    rw [hpt, hfm]
  exact h ν hν0 hν1 C₀' N hN fIn W E γ hD t ht
    (fun p : Phase × C(ℝ≥0, Pos) =>
      (VPFPChaos.Tracking.S2.trkS2_flowMap hField hT.le hν0 p.2 0 t p.1).1)
    hX_ae u Gfun hB y0 jc0 mfun hmf hu_flow

/-- **H3 centred second moment** in the `γ` form. -/
theorem trkH3M_second_moment_bound
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkH3_Mollifier φ) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      ∀ (C₀' : ℝ) (N : ℕ), 2 ≤ N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (y0 : Pos) (jc0 : Fin 3) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ),
        (mfun t = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0) →
        (∀ z : Phase, u 0 z =
          ∫ w : C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (γ (z, w) t).1 jc0 ∂W) →
        ∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ C2 / trkH3_a N := by
  obtain ⟨C2, hC2, h⟩ := trkH3M_second_moment_gen T C0 m κ hT hm hκ φ hφ
  refine ⟨C2, hC2, ?_⟩
  intro ν hν0 hν1 C₀' N hN fIn W E γ hD t ht y0 jc0 u mfun hmf hu
  exact h ν hν0 hν1 C₀' N hN fIn W E γ hD t ht
    (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
    (ae_of_all _ fun p => rfl) y0 jc0 u mfun hmf hu

end VPFPChaos.Tracking.H3Close
