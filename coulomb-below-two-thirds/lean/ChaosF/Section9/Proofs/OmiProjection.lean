module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.ExtKernel
public import RepulsiveChaos.Likelihood.Identity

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
    (hf : RepulsiveData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    forceMean K f t x = ∫ y, CoulombCutoff.spatialDensity f t (x - y) • K y := by
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((phase_probability_integrable hf ht).norm.mul_const M)
      (((dens_contDiff hf ht).continuous.aestronglyMeasurable).smul
        (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  unfold forceMean
  rw [mark_integral_eq_vec hf ht]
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
    (hf : RepulsiveData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKi : Integrable K) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    ‖forceMean K f t x‖ ≤ (|Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))) * ∫ y, ‖K y‖ := by
  let D := |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))
  rw [omi_forceMean_shifted hf ht K hKm hKb x, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hKi.norm.const_mul D) (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (rho_bound' hf ht (x - y)) (norm_nonneg _)

/-- The centering terms are each bounded by the near-force mean times the score bound. -/
theorem omi_near_projections (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ u ∈ Icc 0 T, ∀ z z' : Phase,
      |centredScore E.f (nearK E χ N) u z z' - pairScore E.f (nearK E χ N) u z z'| ≤ C * scTau N * (1 + ‖z.2‖ + ‖z'.2‖) := by
  let D := |Cf| * ∫ v : Pos, Real.exp (-(cf * ‖v‖))
  let C := 2 * |Cf| * (12 * Real.pi * D) + 1
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, 2, ?_⟩
  intro E hE hT N _ hN t ht z z'
  have hf : RepulsiveData T pad Cf cf E.f := by
    rw [← hT]
    exact hE.data.toRepulsive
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
  have hscore (w : Phase) : ‖score E.f t w‖ ≤ Cf := by
    have hw := hf.field_score_derivatives t hpad w 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hw
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hw
  have hinner (w : Phase) : ‖inner ℝ (score E.f t w) (forceMean K E.f t w.1)‖
      ≤ |Cf| * (D * (12 * Real.pi * R)) := by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hscore w).trans (le_abs_self _)) (hmean w.1) (norm_nonneg _) (abs_nonneg _))
  have hfacts := RepulsiveChaos.centredScore_facts hf K hKm hKo
    ⟨4 / (E.ε N) ^ 2, by positivity, hKb⟩ t hpad
  have hcol : (∫ w, pairScore E.f K t w z' ∂markLaw E.f t) =
      inner ℝ (score E.f t z') (forceMean K E.f t z'.1) := by
    calc
      _ = ∫ w, pairScore E.f K t z' w ∂markLaw E.f t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun w =>
          RepulsiveChaos.pairScore_symm E.f K hKo t w z')
      _ = _ := (hfacts.2.1 z').2
  change |centredScore E.f K t z z' - pairScore E.f K t z z'| ≤ C * R * (1 + ‖z.2‖ + ‖z'.2‖)
  rw [← Real.norm_eq_abs]
  unfold centredScore centreKernel
  rw [hfacts.2.2.1, add_zero, (hfacts.2.1 z).2, hcol]
  let A := inner ℝ (score E.f t z) (forceMean K E.f t z.1)
  let B := inner ℝ (score E.f t z') (forceMean K E.f t z'.1)
  change ‖pairScore E.f K t z z' - A - B - pairScore E.f K t z z'‖ ≤ _
  rw [show pairScore E.f K t z z' - A - B - pairScore E.f K t z z' = -A - B by ring]
  calc
    ‖-A - B‖ ≤ ‖A‖ + ‖B‖ := by simpa only [norm_neg] using (norm_sub_le (-A) B)
    _ ≤ |Cf| * (D * (12 * Real.pi * R)) + |Cf| * (D * (12 * Real.pi * R)) :=
      add_le_add (hinner z) (hinner z')
    _ = (2 * |Cf| * (12 * Real.pi * D)) * R := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hR.le
    _ ≤ C * R * (1 + ‖z.2‖ + ‖z'.2‖) :=
      le_mul_of_one_le_right (mul_nonneg hC.le hR.le) (by linarith [norm_nonneg z.2, norm_nonneg z'.2])

#print axioms omi_near_projections

end ChaosF.Proofs
