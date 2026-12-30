module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.ExtKernel
public import RepulsiveChaos.Likelihood.Identity
public import ChaosF.Gen.KernelVel
public import ChaosF.Gen.EnvVel

/-! # Part F, Section 9: near-field score projections (L11196) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open RepulsiveChaos (forceMean markLaw centreKernel rho_bound'
  phase_probability_integrable dens_contDiff mark_integral_eq_vec)

lemma omi_radial_norm {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (K : Pos → Pos) (R : ℝ) (x : Pos) :
    ‖radialForce χ K R x‖ ≤ ‖K x‖ := by
  unfold radialForce
  rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2

/-- The truncated force is dominated by the Coulomb kernel on a ball of radius `3R`. -/
lemma omi_near_l1 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hKm : Measurable (radialForce χ (coreForce ζ ε) R)) :
    Integrable (radialForce χ (coreForce ζ ε) R) ∧
      (∫ x, ‖radialForce χ (coreForce ζ ε) R x‖) ≤ 12 * Real.pi * R := by
  let K := radialForce χ (coreForce ζ ε) R
  let A := Metric.ball (0 : Pos) (3 * R)
  have hzero (x : Pos) (hx : x ∉ A) : K x = 0 := by
    have hdist : 3 * R ≤ ‖x‖ := by
      simpa [A, Metric.mem_ball, dist_zero_right, not_lt] using hx
    unfold K radialForce
    rw [hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith)), zero_smul]
  have hdom (x : Pos) : ‖K x‖ ≤ ‖CoulombCutoff.coulombKernel 1 x‖ := by
    rw [RepulsiveChaos.norm_coulomb]
    exact (omi_radial_norm hχ _ R x).trans (xt_coreForce_norm hζ hε x)
  have hball : 0 < 3 * R := by positivity
  have hA : IntegrableOn (CoulombCutoff.coulombKernel 1) A :=
    CoulombCutoff.integrableOn_coulombKernel_ball 1 hball
  have hKI : IntegrableOn K A :=
    hA.norm.mono' hKm.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  change Integrable K ∧ (∫ x, ‖K x‖) ≤ 12 * Real.pi * R
  constructor
  · have hEq : K = A.indicator K := by
      funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · rw [hzero x hx, Set.indicator_of_notMem hx]
    rw [hEq]
    exact (integrable_indicator_iff measurableSet_ball).2 hKI
  · have hEq : (fun x => ‖K x‖) = A.indicator (fun x => ‖K x‖) := by
      funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · rw [hzero x hx, norm_zero, Set.indicator_of_notMem hx]
    rw [hEq, integral_indicator measurableSet_ball]
    refine (integral_mono hKI.norm hA.norm hdom).trans_eq ?_
    rw [CoulombCutoff.integral_norm_coulombKernel_ball 1 hball]
    norm_num <;> ring

/-- A uniform pointwise bound on the cutoff force for a fixed core radius. -/
lemma omi_core_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 4 / ε ^ 2 := by
  by_cases hx : x = 0
  · simp only [coreForce, if_pos hx, norm_zero]
    positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd : 0 ≤ ‖x‖ / ε := (div_pos hn hε).le
  by_cases hr : ‖x‖ / ε ≤ 3 / 4
  · have hpow : 0 ≤ 1 - sigmaStar := by unfold sigmaStar eta; norm_num
    have hp : (‖x‖ / ε) ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hd (by linarith) hpow
    unfold coreForce coreProfile
    rw [if_neg hx, hζ.one_of_le _ hd hr, one_mul, sub_self, zero_mul, add_zero,
      norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one,
      Real.norm_of_nonneg (by positivity), xt_rpow_neg_two hε]
    calc
      _ ≤ (ε ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 4 / ε ^ 2 := by
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right (by positivity)]
        norm_num
  · have hhalf : ε / 2 ≤ ‖x‖ := by
      have h := (lt_div_iff₀ hε).mp (lt_of_not_ge hr)
      linarith
    refine (xt_coreForce_norm hζ hε x).trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := mul_le_mul hhalf hhalf (by positivity : 0 ≤ ε / 2) hn.le
    nlinarith

/-- Express the force mean as a convolution with the translated spatial density. -/
lemma omi_forceMean_shifted {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    forceMean K f t x = ∫ y, CoulombCutoff.spatialDensity f t (x - y) • K y := by
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const M)
      (((dns_dens_contDiff hf.toDensData ht).continuous.aestronglyMeasurable).smul
        (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  unfold forceMean
  rw [dns_mark_integral_eq_vec hf.toDensData ht]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hspatial : (fun y : Pos => ∫ v : Pos, f t (y, v) • K (x - y)) =
      fun y => CoulombCutoff.spatialDensity f t y • K (x - y) := by
    funext y
    exact integral_smul_const (fun v => f t (y, v)) (K (x - y))
  rw [hspatial]
  have hs := integral_sub_left_eq_self (μ := volume)
    (fun y : Pos => CoulombCutoff.spatialDensity f t (x - y) • K y) x
  simpa only [sub_sub_cancel] using hs

/-- A bounded integrable kernel has a force mean bounded by its spatial `L¹` norm. -/
lemma omi_forceMean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKi : Integrable K) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    ‖forceMean K f t x‖ ≤ (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * ∫ y, ‖K y‖ := by
  let D := |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))
  rw [omi_forceMean_shifted hf ht K hKm hKb x, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hKi.norm.const_mul D) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (dns_rho_bound' hf.toDensData ht (x - y)) (norm_nonneg _)

/-- The mean over the marks of a nonnegative kernel, shifted by `x`, is at most `D` times its integral. -/
lemma omi_shift_mean_le {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (g : Pos → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hgi : Integrable g) (hgm : Measurable g) {M : ℝ}
    (hgb : ∀ y, g y ≤ M) (x : Pos) :
    ∫ a : Phase, g (x - a.1) ∂(markLaw f t) ≤ (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * ∫ y, g y := by
  have hd := hf.toDensData
  have hk : Measurable (fun a : Phase => g (x - a.1)) := hgm.comp (measurable_const.sub measurable_fst)
  have hint : Integrable (fun a : Phase => f t a * g (x - a.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const M)
      ((dns_dens_contDiff hf.toDensData ht).continuous.aestronglyMeasurable.mul hk.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul_of_nonneg_left (hgb _) (norm_nonneg _)
  rw [gen_markLaw_integral_eq hd ht]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hρ (y : Pos) : CoulombCutoff.spatialDensity f t y ≤ |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖)) :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact dns_rho_bound' hf.toDensData ht y)
  have hρ0 (y : Pos) : 0 ≤ CoulombCutoff.spatialDensity f t y :=
    integral_nonneg fun v => (hd.positive t ht (y, v)).le
  have hgi' : Integrable (fun y : Pos => (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * g (x - y)) :=
    (hgi.comp_sub_left x).const_mul _
  calc ∫ y : Pos, ∫ v : Pos, f t (y, v) * g (x - (y, v).1)
      = ∫ y : Pos, CoulombCutoff.spatialDensity f t y * g (x - y) := by
        congr 1; funext y
        show ∫ v : Pos, f t (y, v) * g (x - y) = _
        rw [integral_mul_const]; rfl
    _ ≤ ∫ y : Pos, (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * g (x - y) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (hρ0 y) (hg0 _)) hgi'
          (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hρ y) (hg0 _))
    _ = (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * ∫ y, g y := by
        rw [integral_const_mul, integral_sub_left_eq_self]

/-- The centering terms are each bounded by the near-force mean and the velocity term times the scale. -/
theorem omi_near_projections (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ u ∈ Icc 0 T, ∀ z z' : Phase,
      |centredS E.s E.f (nearK E χ N) u z z' - pairS E.s (nearK E χ N) u z z'| ≤ C * scTau N * (1 + ‖z.2‖ + ‖z'.2‖) := by
  let D := |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))
  let C := 6 * |Cf| * (12 * Real.pi * D) + 1
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, 2, ?_⟩
  intro E hE hT N _ hN t ht z z'
  have hf : BaseData T pad Cf cf E.f := by
    rw [← hT]
    exact hE.data
  have hd : DensData T pad Cf cf E.f := hf.toDensData
  have hs : VelData T pad |Cf| E.s := by
    rw [← hT]
    exact hE.vel.mono (le_abs_self Cf)
  have hpad : t ∈ paddedWindow T pad := by
    change -pad < t ∧ t < T + pad
    constructor <;> linarith [ht.1, ht.2, hf.pad_pos]
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hNr _
  let R := scTau N
  have hR : 0 < R := Real.rpow_pos_of_pos hNr _
  let K := nearK E χ N
  have hKm : Measurable K :=
    (hχ.smooth.continuous.measurable.comp (measurable_norm.div_const R)).smul
      (xt_coreForce_meas hE.cut hε)
  have hKo (x : Pos) : K (-x) = -K x := by
    change χ (‖-x‖ / R) • coreForce E.ζ (E.ε N) (-x) =
      -(χ (‖x‖ / R) • coreForce E.ζ (E.ε N) x)
    rw [norm_neg, xt_coreForce_neg, smul_neg]
  have hKb (x : Pos) : ‖K x‖ ≤ 4 / (E.ε N) ^ 2 :=
    (omi_radial_norm hχ (E.K N) R x).trans (omi_core_bound hE.cut hε x)
  obtain ⟨hKi, hKr⟩ := omi_near_l1 hχ hE.cut hε hR hKm
  have hmean (x : Pos) : ‖forceMean K E.f t x‖ ≤ D * (12 * Real.pi * R) :=
    (omi_forceMean hf hpad K hKm hKi hKb x).trans (mul_le_mul_of_nonneg_left hKr hD)
  have hvel (x : Pos) : ‖velMean E.s E.f K t x‖ ≤ |Cf| * (D * (12 * Real.pi * R)) := by
    refine (gen_velMean_norm_le hd hs hpad K hKm _ hKb x).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact (omi_shift_mean_le hf hpad (fun y => ‖K y‖) (fun y => norm_nonneg _) hKi.norm hKm.norm hKb x).trans
      (mul_le_mul_of_nonneg_left hKr hD)
  have hproj (z : Phase) : ‖projS E.s E.f K t z‖ ≤ 2 * (|Cf| * (D * (12 * Real.pi * R))) := by
    rw [gen_projS_eq hd hs hpad K hKm _ hKb z]
    have hin : ‖inner ℝ (E.s t z) (forceMean K E.f t z.1)‖ ≤ |Cf| * (D * (12 * Real.pi * R)) := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hs.norm_le hpad z) (hmean z.1) (norm_nonneg _) (abs_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    linarith [hvel z.1]
  have hmeanS : ‖projMeanS E.s E.f K t‖ ≤ 2 * (|Cf| * (D * (12 * Real.pi * R))) := by
    have := gen_markLaw_prob hd hpad
    unfold projMeanS
    have h := norm_integral_le_of_norm_le_const (μ := markLaw E.f t)
      (C := 2 * (|Cf| * (D * (12 * Real.pi * R)))) (Filter.Eventually.of_forall fun z => hproj z)
    simpa using h
  have hKo' := hKo
  change |centredS E.s E.f K t z z' - pairS E.s K t z z'| ≤ C * R * (1 + ‖z.2‖ + ‖z'.2‖)
  have hcs : centredS E.s E.f K t z z' - pairS E.s K t z z' =
      -projS E.s E.f K t z - projS E.s E.f K t z' + projMeanS E.s E.f K t := by
    rw [gen_centred_eq_pieces E.s E.f K hKo' t z z']
    ring
  rw [hcs, ← Real.norm_eq_abs]
  have hsum : 6 * (|Cf| * (D * (12 * Real.pi * R))) ≤ C * R := by
    dsimp [C]
    have hq : 0 ≤ |Cf| * (D * (12 * Real.pi * R)) := by positivity
    nlinarith
  calc ‖-projS E.s E.f K t z - projS E.s E.f K t z' + projMeanS E.s E.f K t‖
      ≤ ‖-projS E.s E.f K t z - projS E.s E.f K t z'‖ + ‖projMeanS E.s E.f K t‖ := norm_add_le _ _
    _ ≤ (‖projS E.s E.f K t z‖ + ‖projS E.s E.f K t z'‖) + ‖projMeanS E.s E.f K t‖ :=
        add_le_add ((norm_sub_le _ _).trans (by rw [norm_neg])) le_rfl
    _ ≤ 6 * (|Cf| * (D * (12 * Real.pi * R))) := by linarith [hproj z, hproj z', hmeanS]
    _ ≤ C * R := hsum
    _ ≤ C * R * (1 + ‖z.2‖ + ‖z'.2‖) :=
      le_mul_of_one_le_right (mul_nonneg hC.le hR.le) (by linarith [norm_nonneg z.2, norm_nonneg z'.2])

#print axioms omi_near_projections

end ChaosF.Proofs
