module

public import VPFPChaos.Tracking.A4.A4KernelL2
public import VPFPChaos.Tracking.A4.A4Arithmetic
public import VPFPChaos.Tracking.A4.UncurryMeasurable
public import VPFPChaos.Tracking.A4.SpatialDensity
public import VPFPChaos.Tracking.A4.Measurability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.Basic

/-!
# A4 support: the weighted `L²` bound for the backward function `u`

For `u(s,z) = ∫_W J_a(y - X_{s,t}(z,w)) dW(w)` we prove the Jensen bound
`∫ u(s,z)² (1+|v|²) w(z) dz ≤ C a⁻¹`, uniformly in the data and in `s ≤ t`.
It uses the unconditional weighted spatial-density theorem
`trkA4_WeightDensityLipschitz_of_preimage_proved` and the kernel estimate
`∫ |J_a|² ≤ C a⁻¹` from `A4KernelL2.lean`.  This is the boundary and potential
term control needed by the weak-backward energy reduction.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Elementary variance/Jensen inequality for a probability measure:
the square of the integral is at most the integral of the square. -/
lemma trkA4_sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {W : Measure Ω} [IsProbabilityMeasure W] {f : Ω → ℝ}
    (hf : Integrable f W) (hf2 : Integrable (fun x : Ω => f x ^ 2) W) :
    (∫ x : Ω, f x ∂W) ^ 2 ≤ ∫ x : Ω, f x ^ 2 ∂W := by
  let m : ℝ := ∫ x : Ω, f x ∂W
  have h2 : Integrable (fun x : Ω => (2 * m) * f x) W := hf.const_mul (2 * m)
  have h3 : Integrable (fun _ : Ω => m ^ 2) W := integrable_const _
  have hcen : Integrable (fun x : Ω => f x ^ 2 - (2 * m) * f x + m ^ 2) W :=
    (hf2.sub h2).add h3
  have hexp : Integrable (fun x : Ω => (f x - m) ^ 2) W :=
    hcen.congr (Eventually.of_forall fun x => by ring)
  have hnn : 0 ≤ ∫ x : Ω, (f x - m) ^ 2 ∂W :=
    integral_nonneg fun x => sq_nonneg _
  have hEq : ∫ x : Ω, (f x - m) ^ 2 ∂W = (∫ x : Ω, f x ^ 2 ∂W) - m ^ 2 := by
    have hlin : ∫ x : Ω, ((f x ^ 2 - (2 * m) * f x) + m ^ 2) ∂W =
        (∫ x : Ω, f x ^ 2 ∂W) - ∫ x : Ω, (2 * m) * f x ∂W + ∫ x : Ω, m ^ 2 ∂W := by
      calc ∫ x : Ω, ((f x ^ 2 - (2 * m) * f x) + m ^ 2) ∂W
          = (∫ x : Ω, (f x ^ 2 - (2 * m) * f x) ∂W) + ∫ x : Ω, m ^ 2 ∂W :=
              integral_add (hf2.sub h2) h3
        _ = ((∫ x : Ω, f x ^ 2 ∂W) - ∫ x : Ω, (2 * m) * f x ∂W) + ∫ x : Ω, m ^ 2 ∂W := by
              rw [integral_sub hf2 h2]
    have h1 : ∫ x : Ω, (f x - m) ^ 2 ∂W =
        ∫ x : Ω, ((f x ^ 2 - (2 * m) * f x) + m ^ 2) ∂W :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [h1, hlin, integral_const_mul, integral_const]
    have hm : (∫ x : Ω, f x ∂W) = m := rfl
    simp [hm, m, measure_univ, smul_eq_mul]
    ring
  linarith

/-- The weighted spatial image of `F = (1+|v|²) w` has a bounded density in the
sense of `trkS2_densityMass`. -/
lemma trkA4_weight_densityMass_proved
    {T C₀ m κ lam : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ {E : ℝ → Pos → Pos},
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
        trkS2_densityMass
          (trkS2_spatialImage (trkA4_end Φ) p s t
            (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) C := by
  obtain ⟨C, hCpos, hC⟩ :=
    trkA4_WeightDensityLipschitz_of_preimage_proved T C₀ m κ lam hT hm hκ hlam
  exact ⟨C, hCpos, fun ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT =>
    hC ν hν hν1 E hE_meas hE_bdd hE_lip W hW Φ hΦ p s t hs hst htT⟩

/-- **Weighted `L²` bound for the backward function.**  For every `s ≤ t`,
`∫ u(s,z)² (1+|v|²) w(z) dz ≤ C a⁻¹` with `C` independent of `ν, E, W, Φ, s, t, y, k, N`. -/
theorem trkA4_lintegral_u_weighted_sq_le {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    (T C₀ m κ lam : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ∀ (y : Pos) (k : Fin 3),
        (∫⁻ z : Phase,
          ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) *
            ENNReal.ofReal
              (trkA4_u φ (trkA4_a N) W Φ s t y k z ^ 2) ∂volume)
          ≤ ENNReal.ofReal (C * (trkA4_a N)⁻¹) := by
  classical
  obtain ⟨Cdens, hCdens_pos, hDens⟩ :=
    trkA4_weight_densityMass_proved (T := T) (C₀ := C₀) (m := m) (κ := κ) (lam := lam)
      hT hm hκ hlam
  obtain ⟨CJ, hCJ0, hJa⟩ := trkA4_lintegral_Ja_sq_le hφ
  obtain ⟨CJa, hCJa0, hJab⟩ := trkA4_Ja_bound hφ
  let C : ℝ := max 1 (Cdens * CJ + 1)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ s t hs hst htT y k
  have hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let a : ℝ := trkA4_a N
  have ha : 0 < a := trkA4_a_pos hN
  let F : Phase → ℝ := fun z => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z
  have hF_meas : Measurable F := by
    simpa [F, trkA4_w_eq_trkS2_weight] using trkS2_weighted_measurable m lam
  let p : C(ℝ≥0, Pos) → Phase → ℝ := fun w z =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k
  have hp_meas_ae : AEMeasurable (Function.uncurry (fun z w => p w z)) (volume.prod W) := by
    have hp_cont_z : ∀ w : C(ℝ≥0, Pos), Continuous (fun z : Phase => p w z) := by
      intro w
      have hend : Continuous (fun z : Phase => trkA4_end Φ w s t z) :=
        trkA4_end_continuous hT.le hν.le hE_meas hE_bdd hE_lip hΦ w hs hst htT
      have hfst : Continuous (fun z : Phase => (trkA4_end Φ w s t z).1) :=
        continuous_fst.comp hend
      exact (trkA4_Ja_continuous hφ ha y k).comp hfst
    have hp_ae_w : ∀ z : Phase, AEMeasurable (fun w => p w z) W := by
      intro z
      have hae0 : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W :=
        hΦ.aemeasurable s t hs hst htT z
      have hae : AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) W := by
        have htmp := continuous_fst.measurable.comp_aemeasurable hae0
        simpa [trkA4_end, Function.comp_def] using htmp
      exact (trkA4_Ja_continuous hφ ha y k).measurable.comp_aemeasurable hae
    exact trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable
      (μ := W) (ν := (volume : Measure Phase))
      (u := fun z w => p w z) (fun w => hp_cont_z w) (fun z => hp_ae_w z)
  have hF_meas_ae : Measurable (fun z : Phase => ENNReal.ofReal (F z)) :=
    ENNReal.measurable_ofReal.comp hF_meas
  have hp_int : ∀ z : Phase, Integrable (fun w : C(ℝ≥0, Pos) => p w z) W := by
    intro z
    refine Integrable.of_bound
      ((trkA4_u_integrand_aemeasurable (φ := φ) (a := a) hφ ha hΦ hs hst htT y k z).aestronglyMeasurable)
      (CJa * a ^ (-(2 : ℝ))) ?_
    filter_upwards with w
    exact hJab a ha y ((trkA4_end Φ w s t z).1) k
  have hp2_int : ∀ z : Phase, Integrable (fun w : C(ℝ≥0, Pos) => p w z ^ 2) W := by
    intro z
    refine Integrable.of_bound
      ((hp_int z).aestronglyMeasurable.pow 2) ((CJa * a ^ (-(2 : ℝ))) ^ 2) ?_
    filter_upwards with w
    have hle := hJab a ha y ((trkA4_end Φ w s t z).1) k
    have hsq : ‖p w z‖ ^ 2 ≤ (CJa * a ^ (-(2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hjensen_z : ∀ z : Phase,
      ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ≤
        ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (p w z ^ 2) ∂W := by
    intro z
    have hsq := trkA4_sq_integral_le_integral_sq (W := W)
      (f := fun w : C(ℝ≥0, Pos) => p w z) (hp_int z) (hp2_int z)
    have hreal : ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ≤
        ENNReal.ofReal (∫ w : C(ℝ≥0, Pos), p w z ^ 2 ∂W) :=
      ENNReal.ofReal_le_ofReal (by
        simpa [trkA4_u, p, trkA4_end] using hsq)
    have hconv : ENNReal.ofReal (∫ w : C(ℝ≥0, Pos), p w z ^ 2 ∂W) =
        ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (p w z ^ 2) ∂W :=
      ofReal_integral_eq_lintegral_ofReal (hp2_int z)
        (Eventually.of_forall fun w => sq_nonneg _)
    simpa [hconv] using hreal
  have hjoint_meas : AEMeasurable
      (fun q : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (F q.1) * ENNReal.ofReal (p q.2 q.1 ^ 2))
      (volume.prod W) := by
    have hFq : AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal (F q.1))
        (volume.prod W) :=
      (hF_meas_ae.comp measurable_fst).aemeasurable
    have hp2q : AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) => ENNReal.ofReal (p q.2 q.1 ^ 2))
        (volume.prod W) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hp_meas_ae.pow_const 2)
    exact hFq.mul hp2q
  have hmeas_inner_z : ∀ z : Phase,
      AEMeasurable (fun w : C(ℝ≥0, Pos) => ENNReal.ofReal (p w z ^ 2)) W := by
    intro z
    have hpz : AEMeasurable (fun w : C(ℝ≥0, Pos) => p w z) W := by
      have hae0 : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W :=
        hΦ.aemeasurable s t hs hst htT z
      have hae : AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) W := by
        have htmp := continuous_fst.measurable.comp_aemeasurable hae0
        simpa [trkA4_end, Function.comp_def] using htmp
      exact (trkA4_Ja_continuous hφ ha y k).measurable.comp_aemeasurable hae
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hpz.pow_const 2)
  have hswap_ineq :
      (∫⁻ z : Phase, ENNReal.ofReal (F z) *
          (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (p w z ^ 2) ∂W) ∂volume)
        = ∫⁻ w : C(ℝ≥0, Pos),
            ∫⁻ z : Phase,
              ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume ∂W := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (F z) *
          (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (p w z ^ 2) ∂W) ∂volume)
        = ∫⁻ z : Phase, ∫⁻ w : C(ℝ≥0, Pos),
            ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂W ∂volume := by
          refine lintegral_congr fun z => ?_
          exact (lintegral_const_mul'' (ENNReal.ofReal (F z)) (hmeas_inner_z z)).symm
      _ = ∫⁻ w : C(ℝ≥0, Pos),
            ∫⁻ z : Phase,
              ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume ∂W :=
          MeasureTheory.lintegral_lintegral_swap (μ := (volume : Measure Phase)) (ν := W)
            (f := fun z w => ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2)) hjoint_meas
  have hstep1 :
      (∫⁻ z : Phase, ENNReal.ofReal (F z) *
          ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ∂volume)
        ≤ ∫⁻ w : C(ℝ≥0, Pos),
            ∫⁻ z : Phase,
              ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume ∂W := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (F z) *
          ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ∂volume)
        ≤ ∫⁻ z : Phase, ENNReal.ofReal (F z) *
            (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (p w z ^ 2) ∂W) ∂volume := by
          refine lintegral_mono fun z => ?_
          exact mul_le_mul_of_nonneg_left (hjensen_z z) (by positivity)
      _ = ∫⁻ w : C(ℝ≥0, Pos),
            ∫⁻ z : Phase,
              ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume ∂W := hswap_ineq
  have hslice_bound : ∀ w : C(ℝ≥0, Pos),
      (∫⁻ z : Phase, ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume) ≤
        ENNReal.ofReal (Cdens * CJ * a⁻¹) := by
    intro w
    have hdens_w := hDens ν hν hν1 hE_meas hE_bdd hE_lip W hW Φ hΦ w s t hs hst htT
    obtain ⟨⟨g, hg_meas, hgb, hμ⟩, hmass⟩ := hdens_w
    let Fwp : Pos → ℝ := fun x => trkA4_Ja φ a y x k ^ 2
    have hFwp_cont : Continuous Fwp := by
      have hJa_c := trkA4_Ja_continuous hφ ha y k
      exact hJa_c.pow 2
    have hFwp_meas : Measurable (fun x : Pos => ENNReal.ofReal (Fwp x)) :=
      ENNReal.measurable_ofReal.comp hFwp_cont.measurable
    have hXmeas : Measurable (fun z : Phase => (trkA4_end Φ w s t z).1) := by
      have hend : Continuous (fun z : Phase => trkA4_end Φ w s t z) :=
        trkA4_end_continuous hT.le hν.le hE_meas hE_bdd hE_lip hΦ w hs hst htT
      exact (continuous_fst.comp hend).measurable
    have hsp := trkA4_lintegral_spatialImage (Φ := Φ) (p := w) (s := s) (t := t)
      (m := m) (lam := lam) hXmeas (F := fun x => ENNReal.ofReal (Fwp x)) hFwp_meas
    have hleft_eq :
        (∫⁻ z : Phase, ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume) =
          ∫⁻ x : Pos, ENNReal.ofReal (Fwp x) ∂
            (trkS2_spatialImage (trkA4_end Φ) w s t F) := by
      rw [hsp]
      apply lintegral_congr
      intro z
      rw [mul_comm]
    have hbound_dens :
        (∫⁻ x : Pos, ENNReal.ofReal (Fwp x) ∂
            (trkS2_spatialImage (trkA4_end Φ) w s t F)) ≤
          ENNReal.ofReal (Cdens * CJ * a⁻¹) := by
      rw [hμ]
      have hgm : Measurable (fun x : Pos => ENNReal.ofReal (g x)) :=
        ENNReal.measurable_ofReal.comp hg_meas
      rw [lintegral_withDensity_eq_lintegral_mul volume hgm hFwp_meas]
      have hle : ∀ x : Pos,
          ENNReal.ofReal (g x) * ENNReal.ofReal (Fwp x) ≤
            ENNReal.ofReal Cdens * ENNReal.ofReal (Fwp x) := by
        intro x
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hgb x).2) (by positivity)
      calc (∫⁻ x : Pos, ENNReal.ofReal (g x) * ENNReal.ofReal (Fwp x) ∂volume)
          ≤ ∫⁻ x : Pos, ENNReal.ofReal Cdens * ENNReal.ofReal (Fwp x) ∂volume :=
              lintegral_mono hle
        _ = ENNReal.ofReal Cdens * ∫⁻ x : Pos, ENNReal.ofReal (Fwp x) ∂volume :=
              lintegral_const_mul _ hFwp_meas
        _ ≤ ENNReal.ofReal Cdens * ENNReal.ofReal (CJ * a⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hJa_le := hJa a ha y k
              simpa [Fwp, Real.norm_eq_abs, sq_abs] using hJa_le
        _ = ENNReal.ofReal (Cdens * (CJ * a⁻¹)) := by
              rw [← ENNReal.ofReal_mul hCdens_pos.le]
        _ = ENNReal.ofReal (Cdens * CJ * a⁻¹) := by ring_nf
    calc (∫⁻ z : Phase, ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume)
        = ∫⁻ x : Pos, ENNReal.ofReal (Fwp x) ∂
            (trkS2_spatialImage (trkA4_end Φ) w s t F) := hleft_eq
      _ ≤ ENNReal.ofReal (Cdens * CJ * a⁻¹) := hbound_dens
  have hconst_le :
      (∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (Cdens * CJ * a⁻¹) ∂W) =
        ENNReal.ofReal (Cdens * CJ * a⁻¹) := by
    rw [lintegral_const, measure_univ, mul_one]
  calc (∫⁻ z : Phase, ENNReal.ofReal (F z) *
        ENNReal.ofReal (trkA4_u φ a W Φ s t y k z ^ 2) ∂volume)
      ≤ ∫⁻ w : C(ℝ≥0, Pos),
          ∫⁻ z : Phase, ENNReal.ofReal (F z) * ENNReal.ofReal (p w z ^ 2) ∂volume ∂W :=
        hstep1
    _ ≤ ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal (Cdens * CJ * a⁻¹) ∂W :=
        lintegral_mono hslice_bound
    _ = ENNReal.ofReal (Cdens * CJ * a⁻¹) := hconst_le
    _ ≤ ENNReal.ofReal (C * a⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod_le : Cdens * CJ ≤ C := by
          have h1 : Cdens * CJ + 1 ≤ C := le_max_right _ _
          linarith
        have hainv_nn : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
        calc Cdens * CJ * a⁻¹ ≤ C * a⁻¹ :=
          mul_le_mul_of_nonneg_right hprod_le hainv_nn

end VPFPChaos.Tracking.A4
