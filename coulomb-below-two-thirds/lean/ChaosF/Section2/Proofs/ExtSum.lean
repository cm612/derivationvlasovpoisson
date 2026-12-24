module

public import ChaosF.Section2.Proofs.ExtSquare
public import ChaosF.Section2.Proofs.ExtCond

/-! # Part F, Section 2: the coloured mean-field sum and the exterior bounds (nodes F-S3 to F-S5, file ExtSum)

Helper prefix `xs_`.  Uniform constant version of `xm_mean` (the constant of `xm_mean` is only
existentially quantified after the data, so it is re-proved here with a constant independent of
the data), column bounds for the centred pair kernel, and the per-colouring bad sets. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open CoulombCutoff

/-- The conclusion of `xm_mean` with the constant `Kg`, for all data. -/
def XsMeanProp (Kg : ℝ) : Prop := ∀ {μ : Measure Phase} [IsProbabilityMeasure μ]
    {U : Phase → Phase → ℝ} (hU : Measurable (Function.uncurry U)) {B M v : ℝ}
    (hB : ∀ z z', |U z z'| ≤ B) (hc : ∀ z, ∫ z', U z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', |U z z'| ∂μ ≤ M) (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, U z z' ^ 2 ∂μ ≤ v)
    (hM0 : 0 < M) (hv0 : 0 < v) (N : ℕ) (J : Finset (Fin N)) (q : ℝ) (hq : 2 ≤ q),
    ∃ Gs : Set (Fin N → Phase), MeasurableSet Gs ∧
      Measure.pi (fun _ : Fin N => μ) Gsᶜ ≤ ENNReal.ofReal (Real.exp (-q)) ∧
      ∀ Z ∈ Gs, ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ ≤
        N * v + Kg * (N * Real.sqrt q * Real.sqrt (M ^ 2 * v) + N * q * (M * M) +
          Real.sqrt N * (q * Real.sqrt q) * Real.sqrt (M ^ 2 * v) + q ^ 2 * (B * M))

/-- `xm_mean` with a constant `Kg` independent of all the data. -/
theorem xs_mean_K : ∃ Kg : ℝ, 0 ≤ Kg ∧ XsMeanProp Kg := by
  obtain ⟨Cg, hCg, hsub⟩ := smla2_glz_sub
  have hK0 : 0 ≤ 8 * Real.exp 1 * Cg := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hCg.le
  refine ⟨8 * Real.exp 1 * Cg, hK0, ?_⟩
  unfold XsMeanProp
  intro μ _ U hU B M v hB hc hM1 hM2 hv1 hv2 hM0 hv0 N J q hq
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hGB := xm_glz_bounds hU hB hc hM1 hM2 hM0.le hv0.le hv1
  set a := Real.sqrt (M ^ 2 * v) with ha_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = M ^ 2 * v := Real.sq_sqrt (by positivity)
  have hapos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hRHS_nn : 0 ≤ (N : ℝ) * Real.sqrt q * a + N * q * (M * M) +
      Real.sqrt N * (q * Real.sqrt q) * a + q ^ 2 * (B * M) := by
    have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0.le
    have hq0 : 0 ≤ q := by linarith
    have h1 : 0 ≤ (N : ℝ) * Real.sqrt q * a :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ha0
    have h2 : 0 ≤ (N : ℝ) * q * (M * M) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hq0) (mul_self_nonneg M)
    have h3 : 0 ≤ Real.sqrt N * (q * Real.sqrt q) * a :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hq0 (Real.sqrt_nonneg _))) ha0
    have h4 : 0 ≤ q ^ 2 * (B * M) := mul_nonneg (sq_nonneg _) hBM
    linarith
  rcases Finset.eq_empty_or_nonempty J with hJe | hJne
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun Z _ => ?_⟩
    · rw [Set.compl_univ, measure_empty]
      exact zero_le
    · rw [hJe]
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hv0.le) (mul_nonneg hK0 hRHS_nn)
  have hm1 : 1 ≤ J.card := Finset.card_pos.mpr hJne
  have hmR1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hm1
  have hmN : (J.card : ℝ) ≤ N := by
    have h := Finset.card_le_univ J
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hq0 : 0 ≤ q := by linarith
  set s := Real.sqrt q with hs_def
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set r := Real.sqrt (J.card : ℝ) with hr_def
  have hr2 : r ^ 2 = (J.card : ℝ) := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM0.le
  set X := q * s * a / r with hX_def
  set Y := q ^ 2 * (B * M) / (J.card : ℝ) with hY_def
  set T := s * a + q * (M * M) + X + Y with hT_def
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (mul_nonneg hq0 hs0.le) ha0) hr0.le
  have hY0 : 0 ≤ Y := div_nonneg (mul_nonneg (sq_nonneg _) hBM) (by linarith)
  have hsa0 : 0 ≤ s * a := mul_nonneg hs0.le ha0
  have hqMM0 : 0 ≤ q * (M * M) := mul_nonneg hq0 (mul_self_nonneg M)
  have hT1 : s * a ≤ T := by rw [hT_def]; linarith
  have hT2 : q * (M * M) ≤ T := by rw [hT_def]; linarith
  have hT3 : X ≤ T := by rw [hT_def]; linarith
  have hT4 : Y ≤ T := by rw [hT_def]; linarith
  have hTpos : 0 < T := lt_of_lt_of_le (mul_pos hs0 hapos) hT1
  have hET : 0 ≤ 4 * Real.exp 1 * Cg := mul_nonneg (by positivity) hCg.le
  set u := 4 * Real.exp 1 * Cg * T with hu_def
  have hu_ge : ∀ x : ℝ, x ≤ T → 4 * Real.exp 1 * Cg * x ≤ u := fun x hx =>
    mul_le_mul_of_nonneg_left hx hET
  have hu_pos : 0 < u := mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) hCg) hTpos
  have hh1 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 ≤ u ^ 2 := by
    have e1 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 = (4 * Real.exp 1 * Cg * (s * a)) ^ 2 := by
      rw [← hs2]; ring
    rw [e1]
    exact pow_le_pow_left₀ (mul_nonneg hET hsa0) (hu_ge _ hT1) 2
  have hh2 : 4 * Real.exp 1 * Cg * q * (M * M) ≤ u := by
    calc 4 * Real.exp 1 * Cg * q * (M * M) = 4 * Real.exp 1 * Cg * (q * (M * M)) := by ring
      _ ≤ u := hu_ge _ hT2
  have hh3 : 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 ≤ (J.card : ℝ) * u ^ 2 := by
    have hXr : X * r = q * s * a := div_mul_cancel₀ _ hr0.ne'
    have e1 : (J.card : ℝ) * (4 * Real.exp 1 * Cg * X) ^ 2 =
        16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 := by
      rw [← hr2]
      calc r ^ 2 * (4 * Real.exp 1 * Cg * X) ^ 2 = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * (X * r) ^ 2 := by
            ring
        _ = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * (q * s * a) ^ 2 := by rw [hXr]
        _ = 16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * a ^ 2 := by rw [← hs2]; ring
    rw [← e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hET hX0) (hu_ge _ hT3) 2)
      (Nat.cast_nonneg _)
  have hh4 : 4 * Real.exp 1 * Cg * q ^ 2 * (B * M) ≤ (J.card : ℝ) * u := by
    have hYm : Y * (J.card : ℝ) = q ^ 2 * (B * M) := div_mul_cancel₀ _ (by linarith)
    calc 4 * Real.exp 1 * Cg * q ^ 2 * (B * M) = 4 * Real.exp 1 * Cg * (Y * (J.card : ℝ)) := by
          rw [hYm]; ring
      _ = (J.card : ℝ) * (4 * Real.exp 1 * Cg * Y) := by ring
      _ ≤ (J.card : ℝ) * u := mul_le_mul_of_nonneg_left (hu_ge _ hT4) (Nat.cast_nonneg _)
  have hprob := hsub μ (xm_G μ U) hGB N J hm1 q hq u hu_pos hh1 hh2 hh3 hh4
  have hG_le_v : ∀ z, xm_G μ U z z ≤ v := fun z => by
    have e : xm_G μ U z z = ∫ w, U w z ^ 2 ∂μ := by
      unfold xm_G; congr 1; funext w; ring
    rw [e]; exact hv2 z
  set Gs : Set (Fin N → Phase) := {Z | ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ ≤
    (J.card : ℝ) * v + 2 * (J.card : ℝ) * u} with hGs_def
  refine ⟨Gs, ?_, ?_, ?_⟩
  · have hFm : Measurable (fun p : (Fin N → Phase) × Phase => (∑ k ∈ J, U p.2 (p.1 k)) ^ 2) := by
      have hsum : Measurable (fun p : (Fin N → Phase) × Phase => ∑ k ∈ J, U p.2 (p.1 k)) :=
        Finset.measurable_sum _ fun k _ =>
          hU.comp (measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst))
      exact hsum.pow_const 2
    have hmeas : Measurable (fun Z : Fin N → Phase => ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ) :=
      xm_meas_int (μ := μ) (F := fun (Z : Fin N → Phase) (z : Phase) => (∑ k ∈ J, U z (Z k)) ^ 2) hFm
    exact measurableSet_le hmeas measurable_const
  · refine le_trans (measure_mono ?_) hprob
    intro Z hZ
    simp only [hGs_def, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hZ
    have hexp := xm_expand (μ := μ) hU hB J Z
    rw [xm_split J (fun k l => xm_G μ U (Z k) (Z l)) (fun k l => xm_G_symm μ U (Z k) (Z l))]
      at hexp
    have hdiag : ∑ k ∈ J, xm_G μ U (Z k) (Z k) ≤ (J.card : ℝ) * v := by
      calc ∑ k ∈ J, xm_G μ U (Z k) (Z k) ≤ ∑ k ∈ J, v :=
            Finset.sum_le_sum fun k _ => hG_le_v (Z k)
        _ = (J.card : ℝ) * v := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSgt : (J.card : ℝ) * u < ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l) := by
      linarith
    have hmpos : (0 : ℝ) < (J.card : ℝ) := by linarith
    show u ≤ |((J.card : ℕ) : ℝ)⁻¹ * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l)|
    calc u ≤ ((J.card : ℕ) : ℝ)⁻¹ * ∑ k ∈ J, ∑ l ∈ J.filter (fun l => k < l), xm_G μ U (Z k) (Z l) := by
          rw [inv_mul_eq_div, le_div_iff₀ hmpos]; linarith
      _ ≤ _ := le_abs_self _
  · intro Z hZ
    simp only [hGs_def, Set.mem_setOf_eq] at hZ
    have hmT : (J.card : ℝ) * T = (J.card : ℝ) * (s * a) + (J.card : ℝ) * (q * (M * M)) +
        r * (q * s * a) + q ^ 2 * (B * M) := by
      have hXr : X * r = q * s * a := div_mul_cancel₀ _ hr0.ne'
      have hYm : Y * (J.card : ℝ) = q ^ 2 * (B * M) := div_mul_cancel₀ _ (by linarith)
      rw [hT_def]
      calc (J.card : ℝ) * (s * a + q * (M * M) + X + Y)
          = (J.card : ℝ) * (s * a) + (J.card : ℝ) * (q * (M * M)) + r ^ 2 * X +
            Y * (J.card : ℝ) := by rw [← hr2]; ring
        _ = _ := by
          rw [hYm]
          have : r ^ 2 * X = r * (q * s * a) := by rw [← hXr]; ring
          rw [this]
    have hr_le : r ≤ Real.sqrt N := Real.sqrt_le_sqrt hmN
    have hkey : (J.card : ℝ) * T ≤ (N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) +
        Real.sqrt N * (q * s * a) + q ^ 2 * (B * M) := by
      rw [hmT]
      have e1 : (J.card : ℝ) * (s * a) ≤ (N : ℝ) * (s * a) :=
        mul_le_mul_of_nonneg_right hmN hsa0
      have e2 : (J.card : ℝ) * (q * (M * M)) ≤ (N : ℝ) * (q * (M * M)) :=
        mul_le_mul_of_nonneg_right hmN hqMM0
      have e3 : r * (q * s * a) ≤ Real.sqrt N * (q * s * a) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
      nlinarith [e1, e2, e3]
    have hu2 : 2 * (J.card : ℝ) * u = 8 * Real.exp 1 * Cg * ((J.card : ℝ) * T) := by
      rw [hu_def]; ring
    have hvN : (J.card : ℝ) * v ≤ (N : ℝ) * v := mul_le_mul_of_nonneg_right hmN hv0.le
    have hfin : 8 * Real.exp 1 * Cg * ((J.card : ℝ) * T) ≤
        8 * Real.exp 1 * Cg * ((N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) +
          Real.sqrt N * (q * s * a) + q ^ 2 * (B * M)) :=
      mul_le_mul_of_nonneg_left hkey hK0
    have hstmt : (N : ℝ) * s * a + (N : ℝ) * (q * (M * M)) + Real.sqrt N * (q * s * a) +
        q ^ 2 * (B * M) = (N : ℝ) * Real.sqrt q * a + N * q * (M * M) +
          Real.sqrt N * (q * Real.sqrt q) * a + q ^ 2 * (B * M) := by
      rw [← hs_def]; ring
    rw [hstmt] at hfin
    linarith [hZ, hu2, hfin, hvN]



/-- `‖outForce(a - b)‖ = ‖outForce(b - a)‖` (oddness of `outForce`). -/
lemma xs_norm_swap {χ ζ : ℝ → ℝ} (ε d : ℝ) (a b : Pos) :
    ‖outForce χ ζ ε d (a - b)‖ = ‖outForce χ ζ ε d (b - a)‖ := by
  rw [← neg_sub a b, xt_out_odd, norm_neg]

/-- Position marginal of `‖outForce‖` (row `L¹` mass), at any point `y`. -/
lemma xs_mass_row {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (y : Pos) :
    ∫ w : Phase, ‖outForce χ ζ ε d (y - w.1)‖ ∂(RepulsiveChaos.markLaw f t) ≤ xt_C1 Cf cf := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hρnn := fun x : Pos => RepulsiveChaos.spatial_nonneg hf.toRepulsive ht x
  have hρle := fun x : Pos => RepulsiveChaos.spatial_le hf.toRepulsive ht x
  have hρint := RepulsiveChaos.spatial_integrable hf.toRepulsive ht
  have hρ1 := RepulsiveChaos.spatial_integral hf.toRepulsive ht
  have hnO : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖) :=
    (xt_out_meas hχ hζ hε d).norm
  have hOB : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖‖ ≤ 16 / d ^ 2 := by
    intro v
    rw [norm_norm]
    exact (xt_out_le hχ hζ hε hd v).2
  have h := xt_marg hf ht y hnO hOB
  beta_reduce at h
  rw [h]
  have hint1 : Integrable (fun x : Pos => (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0)) := by
    have := (RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left y
    exact this
  have hψint' : ∫ x : Pos, (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) =
      3 * RepulsiveChaos.ballVol := by
    have hs : ∫ x : Pos, (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) =
        ∫ z : Pos, (if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0) :=
      integral_sub_left_eq_self (μ := volume)
        (fun z : Pos => if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0) y
    rw [hs, RepulsiveChaos.integral_inv_sq_ball zero_le_one]
    ring
  have hint2 : Integrable (fun x : Pos =>
      RepulsiveChaos.rhoBound Cf cf * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) +
        CoulombCutoff.spatialDensity f t x) :=
    (hint1.const_mul _).add hρint
  have hval : ∫ x : Pos, (RepulsiveChaos.rhoBound Cf cf *
      (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) + CoulombCutoff.spatialDensity f t x) =
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 := by
    rw [integral_add (hint1.const_mul _) hρint, integral_const_mul, hψint', hρ1]
  unfold xt_C1
  rw [← hval]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (hρnn x) (norm_nonneg _)) hint2
    (Filter.Eventually.of_forall fun x => ?_)
  have hψ0 : 0 ≤ (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) := by
    split_ifs <;> positivity
  calc CoulombCutoff.spatialDensity f t x * ‖outForce χ ζ ε d (y - x)‖
      ≤ CoulombCutoff.spatialDensity f t x *
          ((if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) + 1) :=
        mul_le_mul_of_nonneg_left (xt_out_norm_psi hχ hζ hε hd (y - x)) (hρnn x)
    _ = CoulombCutoff.spatialDensity f t x * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t x := by ring
    _ ≤ RepulsiveChaos.rhoBound Cf cf * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0) +
          CoulombCutoff.spatialDensity f t x := by
        have := mul_le_mul_of_nonneg_right (hρle x) hψ0
        linarith

/-- Position marginal of `‖outForce‖²` (row `L²` mass), at any point `y`. -/
lemma xs_sq_row {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (y : Pos) :
    ∫ w : Phase, ‖outForce χ ζ ε d (y - w.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hρnn := fun x : Pos => RepulsiveChaos.spatial_nonneg hf.toRepulsive ht x
  have hρle := fun x : Pos => RepulsiveChaos.spatial_le hf.toRepulsive ht x
  have hgm2 : Measurable (fun v : Pos => ‖outForce χ ζ ε d v‖ ^ 2) :=
    ((xt_out_meas hχ hζ hε d).norm).pow_const 2
  have hgB2 : ∀ v : Pos, ‖‖outForce χ ζ ε d v‖ ^ 2‖ ≤ (16 / d ^ 2) ^ 2 := by
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd v).2 2
  have h := xt_marg hf ht y hgm2 hgB2
  beta_reduce at h
  rw [h]
  have hint4 : Integrable (fun x : Pos =>
      RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0)) :=
    ((RepulsiveChaos.integrable_inv_fourth_tail (r := d / 4) (by positivity)).comp_sub_left
      y).const_mul _
  have hs4 : ∫ x : Pos, (if d / 4 < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0) =
      ∫ z : Pos, (if d / 4 < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) :=
    integral_sub_left_eq_self (μ := volume)
      (fun z : Pos => if d / 4 < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) y
  have hval : ∫ x : Pos, RepulsiveChaos.rhoBound Cf cf *
      (if d / 4 < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0) =
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
    rw [integral_const_mul, hs4, RepulsiveChaos.integral_inv_fourth_tail (by positivity)]
  have hpt : ∀ x : Pos, CoulombCutoff.spatialDensity f t x * ‖outForce χ ζ ε d (y - x)‖ ^ 2 ≤
      RepulsiveChaos.rhoBound Cf cf * (if d / 4 < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0) := by
    intro x
    exact mul_le_mul (hρle x) (xt_out_norm_sq_psi hχ hζ hε hd (y - x)) (sq_nonneg _)
      (RepulsiveChaos.rhoBound_nonneg hf.C_pos.le)
  rw [← hval]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (hρnn x) (sq_nonneg _)) hint4
    (Filter.Eventually.of_forall hpt)

/-- Coordinates of the centred kernel are the pair kernel `xt_pairU`. -/
lemma xs_coord_eq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (e : Fin 3) (z z' : Phase) :
    xt_pairU χ ζ ε d q e μ z z' = xt_cen χ ζ ε d q μ z.1 z' e := by
  have hI : Integrable (fun w : Phase => q • outForce χ ζ ε d (z.1 - w.1)) μ :=
    xt_int_vec hχ hζ hε hd μ z.1
  have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj e) hI
  unfold xt_pairU xt_cen
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [PiLp.proj_apply] at hc
  rw [← hc]
  simp

/-- The coordinate of the centred kernel is jointly measurable in the two marks. -/
lemma xs_pair_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (e : Fin 3) :
    Measurable (fun p : Phase × Phase => xt_cen χ ζ ε d q μ p.1.1 p.2 e) := by
  have key := xt_cen_joint (d := d) (q := q) hχ hζ hε μ
  have hm : Measurable (fun p : Phase × Phase => ((p.1.1, p.2) : Pos × Phase)) :=
    Measurable.prodMk ((measurable_fst.comp measurable_fst)) (measurable_snd)
  have hJ := key.comp hm
  have hP : Measurable (fun v : Pos => v e) :=
    (EuclideanSpace.proj e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
  exact hP.comp hJ

/-- Positivity of `C1` and of the variance constant `K`. -/
lemma xs_C1_pos' {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) :
    0 < xt_C1 Cf cf := by
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
  unfold xt_C1
  linarith

lemma xs_K_pos {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) :
    0 < xt_K Cf cf := by
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have h1 := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
  have h2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hrb) hBv
  unfold xt_K
  nlinarith [sq_nonneg (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)]

/-- Bounded measurable functions of the marks have integrable squares (`outForce` bounded). -/
lemma xs_int_sq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (y : Pos) :
    Integrable (fun w : Phase => ‖outForce χ ζ ε d (y - w.1)‖ ^ 2) μ := by
  refine Integrable.mono' (integrable_const ((16 / d ^ 2) ^ 2)) ?_
    (Filter.Eventually.of_forall fun w => ?_)
  · have hm : Measurable (fun w : Phase => ‖outForce χ ζ ε d (y - w.1)‖ ^ 2) :=
      ((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm.pow_const 2
    exact hm.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (xt_out_le hχ hζ hε hd _).2 2

/-- The mean-field term of the pair kernel: `|∫ q outForce_e(y - w) dμ(w)| ≤ q C1`. -/
lemma xs_mean_bound {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (e : Fin 3) (y : Pos) :
    |∫ w : Phase, q * outForce χ ζ ε d (y - w.1) e ∂(RepulsiveChaos.markLaw f t)| ≤
      q * xt_C1 Cf cf := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hi : Integrable (fun w : Phase => q * ‖outForce χ ζ ε d (y - w.1)‖)
      (RepulsiveChaos.markLaw f t) :=
    (xt_int_out_norm hχ hζ hε hd (RepulsiveChaos.markLaw f t) y).const_mul q
  have h1 : ‖∫ w : Phase, q * outForce χ ζ ε d (y - w.1) e ∂(RepulsiveChaos.markLaw f t)‖ ≤
      ∫ w : Phase, q * ‖outForce χ ζ ε d (y - w.1)‖ ∂(RepulsiveChaos.markLaw f t) :=
    norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun w => by
      beta_reduce
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (xt_coord_le _ e) hq)
  rw [Real.norm_eq_abs,
    show (∫ w : Phase, q * ‖outForce χ ζ ε d (y - w.1)‖ ∂(RepulsiveChaos.markLaw f t)) =
      q * ∫ w : Phase, ‖outForce χ ζ ε d (y - w.1)‖ ∂(RepulsiveChaos.markLaw f t) from
        integral_const_mul _ _] at h1
  have h2 := xs_mass_row hf ht hχ hζ hε hd y
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hq)

/-- Column `L¹` bound of the pair kernel: `∫ |U(z,z')| dμ(z) ≤ 2 C1 q`. -/
lemma xs_col_L1 {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (e : Fin 3) (z' : Phase) :
    ∫ z : Phase, |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'|
      ∂(RepulsiveChaos.markLaw f t) ≤ 2 * xt_C1 Cf cf * q := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hsw : ∀ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ = ‖outForce χ ζ ε d (z'.1 - z.1)‖ :=
    fun z => xs_norm_swap ε d z.1 z'.1
  have hpt : ∀ z : Phase, |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'| ≤
      q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ + q * xt_C1 Cf cf := by
    intro z
    unfold xt_pairU
    have hA : |q * outForce χ ζ ε d (z.1 - z'.1) e| ≤ q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ := by
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (xt_coord_le _ e) hq
    have hB := xs_mean_bound hf ht hχ hζ hε hd hq e z.1
    exact (abs_sub _ _).trans (add_le_add hA hB)
  have hint1 : Integrable (fun z : Phase => ‖outForce χ ζ ε d (z.1 - z'.1)‖)
      (RepulsiveChaos.markLaw f t) :=
    (xt_int_out_norm hχ hζ hε hd (RepulsiveChaos.markLaw f t) z'.1).congr
      (Filter.Eventually.of_forall fun z => (hsw z).symm)
  have hbound : ∫ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ ∂(RepulsiveChaos.markLaw f t) ≤
      xt_C1 Cf cf := by
    have heq : (fun z : Phase => ‖outForce χ ζ ε d (z.1 - z'.1)‖) =
        fun z : Phase => ‖outForce χ ζ ε d (z'.1 - z.1)‖ := funext hsw
    rw [heq]
    exact xs_mass_row hf ht hχ hζ hε hd z'.1
  calc ∫ z : Phase, |xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z'|
        ∂(RepulsiveChaos.markLaw f t)
      ≤ ∫ z : Phase, (q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ + q * xt_C1 Cf cf)
          ∂(RepulsiveChaos.markLaw f t) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
          ((hint1.const_mul q).add (integrable_const _)) (Filter.Eventually.of_forall hpt)
    _ = q * ∫ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ ∂(RepulsiveChaos.markLaw f t) +
          q * xt_C1 Cf cf := by
        rw [integral_add (hint1.const_mul q) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ q * xt_C1 Cf cf + q * xt_C1 Cf cf := by
        have := mul_le_mul_of_nonneg_left hbound hq
        linarith
    _ = 2 * xt_C1 Cf cf * q := by ring

/-- Column `L²` bound of the pair kernel: `∫ U(z,z')² dμ(z) ≤ K q²/d`. -/
lemma xs_col_L2 {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) (e : Fin 3) (z' : Phase) :
    ∫ z : Phase, (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤ xt_K Cf cf * q ^ 2 / d := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hC1 : 0 ≤ xt_C1 Cf cf := (xs_C1_pos' hf).le
  have hpt : ∀ z : Phase, (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2 ≤
      2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) + 2 * (q * xt_C1 Cf cf) ^ 2 := by
    intro z
    have hM := xs_mean_bound hf ht hχ hζ hε hd hq e z.1
    have hA : |q * outForce χ ζ ε d (z.1 - z'.1) e| ≤ q * ‖outForce χ ζ ε d (z.1 - z'.1)‖ := by
      rw [abs_mul, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (xt_coord_le _ e) hq
    have hA2 := pow_le_pow_left₀ (abs_nonneg _) hA 2
    rw [sq_abs] at hA2
    have hM2 := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs] at hM2
    unfold xt_pairU
    generalize (∫ w : Phase, q * outForce χ ζ ε d (z.1 - w.1) e ∂(RepulsiveChaos.markLaw f t)) = M at hM2 ⊢
    generalize q * outForce χ ζ ε d (z.1 - z'.1) e = A at hA2 ⊢
    nlinarith [sq_nonneg (A + M), mul_pow q (‖outForce χ ζ ε d (z.1 - z'.1)‖) 2]
  have hsq : ∫ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2 ∂(RepulsiveChaos.markLaw f t) ≤
      RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹) := by
    have heq : (fun z : Phase => ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) =
        fun z : Phase => ‖outForce χ ζ ε d (z'.1 - z.1)‖ ^ 2 := by
      funext z
      rw [xs_norm_swap ε d z.1 z'.1]
    rw [heq]
    exact xs_sq_row hf ht hχ hζ hε hd z'.1
  have hint : Integrable (fun z : Phase => ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2)
      (RepulsiveChaos.markLaw f t) :=
    (xs_int_sq hχ hζ hε hd (RepulsiveChaos.markLaw f t) z'.1).congr
      (Filter.Eventually.of_forall fun z => by
        show ‖outForce χ ζ ε d (z'.1 - z.1)‖ ^ 2 = ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2
        rw [xs_norm_swap ε d z'.1 z.1])
  have hmono : ∫ z : Phase, (xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤
      ∫ z : Phase, (2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
        2 * (q * xt_C1 Cf cf) ^ 2) ∂(RepulsiveChaos.markLaw f t) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _)
      (((hint.const_mul (q ^ 2)).const_mul 2).add (integrable_const _))
      (Filter.Eventually.of_forall hpt)
  have hsplit : ∫ z : Phase, (2 * (q ^ 2 * ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2) +
        2 * (q * xt_C1 Cf cf) ^ 2) ∂(RepulsiveChaos.markLaw f t) =
      2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2
        ∂(RepulsiveChaos.markLaw f t) + 2 * (q * xt_C1 Cf cf) ^ 2 := by
    rw [integral_add ((hint.const_mul (q ^ 2)).const_mul 2) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hfin1 : 2 * q ^ 2 * ∫ z : Phase, ‖outForce χ ζ ε d (z.1 - z'.1)‖ ^ 2
        ∂(RepulsiveChaos.markLaw f t) ≤
      2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hK : xt_K Cf cf * q ^ 2 / d = 24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d +
      2 * (xt_C1 Cf cf) ^ 2 * q ^ 2 / d := by
    unfold xt_K xt_C1
    ring
  have hval : 2 * q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) =
      24 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q ^ 2 / d := by
    field_simp
    ring
  have hc1 : 2 * (q * xt_C1 Cf cf) ^ 2 ≤ 2 * (xt_C1 Cf cf) ^ 2 * q ^ 2 / d := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg (sq_nonneg (q * xt_C1 Cf cf)) (sub_nonneg.mpr hd1)]
  have hc2 : 2 * (xt_C1 Cf cf) ^ 2 * q ^ 2 / d = 2 * (q * xt_C1 Cf cf) ^ 2 / d := by ring
  linarith [hmono, hsplit, hfin1, hval, hK, hc1]

/-- The row bound of the Bernstein bound, `Ξ` for a coordinate. -/
noncomputable def xs_bound (Kg n Q M v B : ℝ) : ℝ :=
  n * v + Kg * (n * Real.sqrt Q * Real.sqrt (M ^ 2 * v) + n * Q * (M * M) +
    Real.sqrt n * (Q * Real.sqrt Q) * Real.sqrt (M ^ 2 * v) + Q ^ 2 * (B * M))

lemma xs_bound_nonneg {Kg n Q M v B : ℝ} (hKg : 0 ≤ Kg) (hn : 0 ≤ n) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hv : 0 ≤ v) (hB : 0 ≤ B) : 0 ≤ xs_bound Kg n Q M v B := by
  unfold xs_bound
  have h1 : 0 ≤ M ^ 2 * v := mul_nonneg (sq_nonneg _) hv
  have h2 := Real.sqrt_nonneg Q
  have h3 := Real.sqrt_nonneg n
  have h4 := Real.sqrt_nonneg (M ^ 2 * v)
  have h5 : 0 ≤ M * M := mul_nonneg hM hM
  have h6 : 0 ≤ B * M := mul_nonneg hB hM
  have h7 : 0 ≤ n * Real.sqrt Q * Real.sqrt (M ^ 2 * v) + n * Q * (M * M) +
    Real.sqrt n * (Q * Real.sqrt Q) * Real.sqrt (M ^ 2 * v) + Q ^ 2 * (B * M) := by
    have := mul_nonneg (mul_nonneg hn h2) h4
    have := mul_nonneg (mul_nonneg hn hQ) h5
    have := mul_nonneg (mul_nonneg h3 (mul_nonneg hQ h2)) h4
    have := mul_nonneg (sq_nonneg Q) h6
    linarith
  have h8 : 0 ≤ n * v := mul_nonneg hn hv
  nlinarith [mul_nonneg hKg h7]

/-- The truncation radius of the Bernstein row bound. -/
noncomputable def xs_CR (Cf cf A : ℝ) : ℝ :=
  xt_rowC Cf cf A 1 + 2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf)

/-- The threshold `L` of the coloured sum. -/
noncomputable def xs_Lval (Kg Cf cf A n p q d : ℝ) : ℝ :=
  2 * n * xs_bound Kg n (A * p) (2 * xt_C1 Cf cf * q) (xt_K Cf cf * q ^ 2 / d) (32 * q / d ^ 2) +
    A * p * ((xs_CR Cf cf A * (p * q / d ^ 2)) ^ 2 + 1)

/-- `d + 1/N ≤ 2 p q / d²` under the exponent inequality `d³ ≤ p q`. -/
lemma xs_dq_le {N : ℕ} (hN : 2 ≤ N) {d p : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hp1 : 1 ≤ p)
    (hdpq : d ^ 3 ≤ p * charge N) : d + (N : ℝ)⁻¹ ≤ 2 * (p * charge N / d ^ 2) := by
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hqpos : 0 < (N : ℝ)⁻¹ := inv_pos.2 hNpos
  have hd2 : 0 < d ^ 2 := by positivity
  have h1 : d ≤ p * charge N / d ^ 2 := by
    rw [le_div_iff₀ hd2]
    calc d * d ^ 2 = d ^ 3 := by ring
      _ ≤ p * charge N := hdpq
  have hd2' : d ^ 2 ≤ p := by nlinarith
  have h2 : (N : ℝ)⁻¹ ≤ p * charge N / d ^ 2 := by
    rw [le_div_iff₀ hd2, hq]
    nlinarith [mul_le_mul_of_nonneg_left hd2' hqpos.le]
  linarith

/-- The exponent of the conditional tail is at most `-A p`. -/
lemma xs_exp_le {n c m0 Mt Ap L : ℝ} (hMt : 0 < Mt) (hm0 : 0 ≤ m0) (hc : c ≤ n)
    (hL : L = 2 * n * m0 + Ap * Mt) : 2 * c * m0 / Mt - L / Mt ≤ -Ap := by
  have e1 : 2 * c * m0 / Mt - L / Mt = (2 * c * m0 - L) / Mt := by ring
  rw [e1, div_le_iff₀ hMt]
  have := mul_le_mul_of_nonneg_right hc hm0
  nlinarith

/-- A sum of a bounded family of functions is bounded by the count times the bound. -/
lemma xs_sum_bdd {N : ℕ} (J : Finset (Fin N)) (g : Fin N → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hg : ∀ k, |g k| ≤ B) : |∑ k ∈ J, g k| ≤ N * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => hg k).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (J.card : ℝ) ≤ N := by
    have h1 : J.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  nlinarith

/-- A coordinate of a finite sum in `EuclideanSpace ℝ (Fin 3)`. -/
lemma xs_sum_coord {ι : Type*} (s : Finset ι) (v : ι → Pos) (e : Fin 3) :
    (∑ k ∈ s, v k) e = ∑ k ∈ s, v k e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The sum of coordinates is bounded by the norm of the sum. -/
lemma xs_row_coord_bound (v : Pos) (e : Fin 3) (B : ℝ) (h : ‖v‖ ≤ B) : |v e| ≤ B :=
  (xt_coord_le v e).trans h

/-- Row event for a source set `J` (receivers outside `J`): the centred row is bounded by
`xs_CR (p q/d²)` outside a set of mass `exp(-A p)`. -/
lemma xs_row_J {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (ha : 0 ≤ A) (hp1 : 1 ≤ likelihoodScale N)
    (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N) (J I : Finset (Fin N))
    (hIJ : ∀ i ∈ I, i ∉ J) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) Gᶜ ≤
        ENNReal.ofReal (1 * Real.exp (-A * likelihoodScale N)) ∧
      ∀ Z ∈ G, ∀ i ∈ I, ‖∑ k ∈ J, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t)
          (Z i).1 (Z k)‖ ≤ xs_CR Cf cf A * (likelihoodScale N * charge N / d ^ 2) := by
  obtain ⟨G, hG, hGood⟩ := xt_row_final hf ht hχ hζ hε hεd hd hd1 hN ha
    (by norm_num : (0 : ℝ) ≤ 1) hp1 hdpq hlogN J
  obtain ⟨hGm, hGmass⟩ := hG
  refine ⟨G, hGm, hGmass, fun Z hZ i hi => ?_⟩
  have hrow := hGood Z hZ i
  have hbias := xt_row_bias hf ht hχ hζ hε hεd hd hN Z J i
  rw [Finset.erase_eq_of_notMem (hIJ i hi)] at hbias
  have htri : ‖∑ k ∈ J, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ≤
      ‖outRow (outForce χ ζ ε d) f t Z J i‖ +
        ‖outRow (outForce χ ζ ε d) f t Z J i -
          ∑ k ∈ J, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ := by
    have := norm_sub_le (outRow (outForce χ ζ ε d) f t Z J i)
      (outRow (outForce χ ζ ε d) f t Z J i -
        ∑ k ∈ J, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k))
    rwa [sub_sub_cancel] at this
  have hCm : 0 ≤ 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf := by
    have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
    have hBv : 0 ≤ RepulsiveChaos.ballVol := by
      unfold RepulsiveChaos.ballVol
      exact measureReal_nonneg
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBv) hrb)
      (mul_nonneg (by norm_num) hf.C_pos.le)
  have hdq := xs_dq_le hN hd hd1 hp1 hdpq
  have hb2 := mul_le_mul_of_nonneg_left hdq hCm
  have hbias' : ‖outRow (outForce χ ζ ε d) f t Z J i -
        ∑ k ∈ J, xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) *
        (2 * (likelihoodScale N * charge N / d ^ 2)) :=
    hbias.trans hb2
  unfold xs_CR
  nlinarith [htri, hrow, hbias']

/-- The pair kernel of a coordinate is jointly measurable (in the form used for `xm_mean`). -/
lemma xs_U_meas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] (e : Fin 3) :
    Measurable (Function.uncurry fun z z' : Phase => xt_pairU χ ζ ε d q e μ z z') := by
  have h := xs_pair_meas (d := d) (q := q) hχ hζ hε μ e
  have heq : (Function.uncurry fun z z' : Phase => xt_pairU χ ζ ε d q e μ z z') =
      fun p : Phase × Phase => xt_cen χ ζ ε d q μ p.1.1 p.2 e := by
    funext p
    exact xs_coord_eq hχ hζ hε hd μ e p.1 p.2
  rw [heq]
  exact h

/-- The mean-field good event for one coordinate `e` and a source set `J`. -/
lemma xs_GA {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) {N : ℕ} (hN : 2 ≤ N) {A : ℝ}
    (hQ : 2 ≤ A * likelihoodScale N) (Kg : ℝ) (hKP : XsMeanProp Kg) (e : Fin 3)
    (J : Finset (Fin N)) :
    ∃ Gs : Set (Fin N → Phase), MeasurableSet Gs ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) Gsᶜ ≤
        ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) ∧
      ∀ Z ∈ Gs, ∫ z, (∑ k ∈ J, xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z (Z k)) ^ 2
          ∂(RepulsiveChaos.markLaw f t) ≤ xs_bound Kg N (A * likelihoodScale N)
            (2 * xt_C1 Cf cf * charge N) (xt_K Cf cf * charge N ^ 2 / d) (32 * charge N / d ^ 2) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqpos : 0 < charge N := inv_pos.2 hNpos
  have hqnn : 0 ≤ charge N := hqpos.le
  have hU := xs_U_meas (d := d) (q := charge N) hχ hζ hε hd (RepulsiveChaos.markLaw f t) e
  have hc : ∀ z : Phase, ∫ z', xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z'
      ∂(RepulsiveChaos.markLaw f t) = 0 := by
    intro z
    have heq : (fun z' : Phase => xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z') =
        fun z' : Phase => xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) z.1 z' e :=
      funext fun z' => xs_coord_eq hχ hζ hε hd (RepulsiveChaos.markLaw f t) e z z'
    rw [heq]
    exact xt_cen_coord hχ hζ hε hd (RepulsiveChaos.markLaw f t) z.1 e
  obtain ⟨hB', hM1', hv1'⟩ := xt_norms_inst hχ hζ hf ht hε hd hd1 hqnn e
  have hB : ∀ z z' : Phase, |xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z'| ≤
      32 * charge N / d ^ 2 := hB'
  have hM1 : ∀ z : Phase, ∫ z', |xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z'|
      ∂(RepulsiveChaos.markLaw f t) ≤ 2 * xt_C1 Cf cf * charge N := fun z => hM1' z
  have hv1 : ∀ z : Phase, ∫ z', (xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z') ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤ xt_K Cf cf * charge N ^ 2 / d := fun z => hv1' z
  have hv2 : ∀ z' : Phase, ∫ z, (xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z') ^ 2
      ∂(RepulsiveChaos.markLaw f t) ≤ xt_K Cf cf * charge N ^ 2 / d :=
    fun z' => xs_col_L2 hf ht hχ hζ hε hd hd1 hqnn e z'
  have hM2 : ∀ z' : Phase, ∫ z, |xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z'|
      ∂(RepulsiveChaos.markLaw f t) ≤ 2 * xt_C1 Cf cf * charge N :=
    fun z' => xs_col_L1 hf ht hχ hζ hε hd hqnn e z'
  have hM0 : 0 < 2 * xt_C1 Cf cf * charge N := by
    have := xs_C1_pos' hf
    positivity
  have hv0 : 0 < xt_K Cf cf * charge N ^ 2 / d := by
    have := xs_K_pos hf
    positivity
  obtain ⟨Gs, hGm, hmass, hbd⟩ := hKP hU hB hc hM1 hM2 hv1 hv2 hM0 hv0 N J (A * likelihoodScale N) hQ
  refine ⟨Gs, hGm, ?_, hbd⟩
  have e1 : -A * likelihoodScale N = -(A * likelihoodScale N) := by ring
  rw [e1]
  exact hmass

/-- Measurability of the conditional bad set `{Z ∈ GA, L ≤ ∑ min}`. -/
lemma xs_E_meas {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) (I J : Finset (Fin N)) {Gs : Set (Fin N → Phase)}
    (hGm : MeasurableSet Gs) (Mt L : ℝ) :
    MeasurableSet {Z : Fin N → Phase | Z ∈ Gs ∧ L ≤ ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) Mt} := by
  have hpair : ∀ i k : Fin N, Measurable (fun Z : Fin N → Phase => U (Z i) (Z k)) := by
    intro i k
    have hp : Measurable (fun Z : Fin N → Phase => (Z i, Z k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact hU.comp hp
  have hsumM : Measurable (fun Z : Fin N → Phase =>
      ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) Mt) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.min ((Finset.measurable_sum _ fun k _ => hpair i k).pow_const 2) measurable_const
  exact hGm.inter (measurableSet_le measurable_const hsumM)

/-- Exponent of the conditional tail is bounded by `-A p` (the constant chosen in `xs_S1`). -/
lemma xs_int_min_le {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B : ℝ} (hB : ∀ z z', |U z z'| ≤ B) (hB0 : 0 ≤ B)
    (J : Finset (Fin N)) (Z : Fin N → Phase) (Mt : ℝ) (hMt : 0 ≤ Mt) :
    Integrable (fun z => min ((∑ k ∈ J, U z (Z k)) ^ 2) Mt) μ ∧
      Integrable (fun z => (∑ k ∈ J, U z (Z k)) ^ 2) μ := by
  have hmeas : ∀ k : Fin N, Measurable (fun z : Phase => U z (Z k)) := by
    intro k
    exact hU.comp (measurable_id.prodMk measurable_const)
  have hsm : Measurable (fun z : Phase => (∑ k ∈ J, U z (Z k)) ^ 2) :=
    (Finset.measurable_sum _ fun k _ => hmeas k).pow_const 2
  have hbd : ∀ z : Phase, |∑ k ∈ J, U z (Z k)| ≤ N * B := fun z =>
    xs_sum_bdd J (fun k => U z (Z k)) hB0 (fun k => hB z (Z k))
  have hsqb : ∀ z : Phase, |(∑ k ∈ J, U z (Z k)) ^ 2| ≤ (N * B) ^ 2 := by
    intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hbd z
    have h2 : (∑ k ∈ J, U z (Z k)) ^ 2 = |∑ k ∈ J, U z (Z k)| ^ 2 := (sq_abs _).symm
    rw [h2]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hI2 : Integrable (fun z => (∑ k ∈ J, U z (Z k)) ^ 2) μ :=
    xm_int_of_bdd hsm (C := (N * B) ^ 2) (fun z => by simpa using hsqb z)
  have hmin : Measurable (fun z => min ((∑ k ∈ J, U z (Z k)) ^ 2) Mt) :=
    Measurable.min hsm measurable_const
  refine ⟨xm_int_of_bdd hmin (C := max ((N * B) ^ 2) Mt) (fun z => ?_), hI2⟩
  rw [abs_of_nonneg (le_min (sq_nonneg _) hMt)]
  exact (min_le_right _ _).trans (le_max_right _ _)


/-- Truncation identity: a bounded square is below the cap `B² + 1`. -/
lemma xs_min_id {x B : ℝ} (h : |x| ≤ B) : min (x ^ 2) (B ^ 2 + 1) = x ^ 2 := by
  apply min_eq_left
  have h1 := abs_le.mp h
  nlinarith [sq_nonneg x, sq_nonneg B, sq_le_sq' h1.1 h1.2]

/-- Per coordinate and colouring: a bad set of mass at most `2 exp(-A p)` outside of which the
coloured sum of squares of the pair kernel is at most `L`, on the row event. -/
lemma xs_ce {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1) {N : ℕ} (hN : 2 ≤ N) {A : ℝ}
    (hQ : 2 ≤ A * likelihoodScale N) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg) (e : Fin 3)
    (I J : Finset (Fin N)) (hIJ : ∀ k ∈ J, k ∉ I) :
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) Bad ≤
        ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
          ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) ∧
      ∀ Z : Fin N → Phase, Z ∉ Bad →
        (∀ i ∈ I, |∑ k ∈ J, xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)|
          ≤ xs_CR Cf cf A * (likelihoodScale N * charge N / d ^ 2)) →
        ∑ i ∈ I, (∑ k ∈ J, xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2
          ≤ xs_Lval Kg Cf cf A N (likelihoodScale N) (charge N) d := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqpos : 0 < charge N := inv_pos.2 hNpos
  have hqnn : 0 ≤ charge N := hqpos.le
  obtain ⟨Gs, hGm, hGmass, hGbd⟩ := xs_GA hf ht hχ hζ hε hd hd1 hN hQ Kg hKP e J
  have hU := xs_U_meas (d := d) (q := charge N) hχ hζ hε hd (RepulsiveChaos.markLaw f t) e
  obtain ⟨hB', -, -⟩ := xt_norms_inst hχ hζ hf ht hε hd hd1 hqnn e
  have hcard : ((I.card : ℕ) : ℝ) ≤ N := by
    have h := Finset.card_le_univ I
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hA0 : 0 ≤ A * likelihoodScale N := by linarith
  have hM0 : 0 ≤ 2 * xt_C1 Cf cf * charge N :=
    mul_nonneg (mul_nonneg (by norm_num) (xs_C1_pos' hf).le) hqnn
  have hv0 : 0 ≤ xt_K Cf cf * charge N ^ 2 / d :=
    div_nonneg (mul_nonneg (xs_K_pos hf).le (sq_nonneg _)) hd.le
  have hB0 : 0 ≤ 32 * charge N / d ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hqnn) (sq_nonneg d)
  have hm0 : 0 ≤ xs_bound Kg N (A * likelihoodScale N) (2 * xt_C1 Cf cf * charge N)
      (xt_K Cf cf * charge N ^ 2 / d) (32 * charge N / d ^ 2) :=
    xs_bound_nonneg hKg (Nat.cast_nonneg N) hA0 hM0 hv0 hB0
  set p := likelihoodScale N with hp
  set q := charge N with hq
  set Mt : ℝ := (xs_CR Cf cf A * (p * q / d ^ 2)) ^ 2 + 1 with hMt_def
  set m0 : ℝ := xs_bound Kg N (A * p) (2 * xt_C1 Cf cf * q) (xt_K Cf cf * q ^ 2 / d)
    (32 * q / d ^ 2) with hm0_def
  set L : ℝ := xs_Lval Kg Cf cf A N p q d with hL_def
  have hMt : 0 < Mt := by positivity
  have hLeq : L = 2 * (N : ℝ) * m0 + A * p * Mt := rfl
  have hexp : 2 * ((I.card : ℕ) : ℝ) * m0 / Mt - L / Mt ≤ -A * p := by
    rw [neg_mul]
    exact xs_exp_le hMt hm0 hcard hLeq
  have hmean : ∀ Z ∈ Gs, ∫ z, min ((∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z (Z k)) ^ 2)
      Mt ∂(RepulsiveChaos.markLaw f t) ≤ m0 := by
    intro Z hZ
    obtain ⟨hint1, hint2⟩ := xs_int_min_le (μ := RepulsiveChaos.markLaw f t) hU hB' hB0 J Z Mt hMt.le
    calc ∫ z, min ((∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z (Z k)) ^ 2) Mt
          ∂(RepulsiveChaos.markLaw f t)
        ≤ ∫ z, (∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z (Z k)) ^ 2
          ∂(RepulsiveChaos.markLaw f t) :=
          integral_mono hint1 hint2 (fun z => min_le_left _ _)
      _ ≤ m0 := hGbd Z hZ
  have hxb := xb_cond (RepulsiveChaos.markLaw f t)
    (U := fun z z' => xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) z z') hU I J hIJ Gs hGm
    (M := Mt) (m0 := m0) (L := L) hMt hmean
  have hE1 := hxb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp))
  refine ⟨Gsᶜ ∪ {Z : Fin N → Phase | Z ∈ Gs ∧ L ≤ ∑ i ∈ I,
      min ((∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2) Mt},
    hGm.compl.union (xs_E_meas (μ := RepulsiveChaos.markLaw f t) hU I J hGm Mt L), ?_, ?_⟩
  · calc _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add hGmass hE1
  · intro Z hZ hrow
    have hZG : Z ∈ Gs := by
      by_contra h
      exact hZ (Or.inl h)
    have hlt : ∑ i ∈ I, min ((∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2)
        Mt < L := by
      by_contra h
      exact hZ (Or.inr ⟨hZG, not_lt.mp h⟩)
    have heq : ∑ i ∈ I, (∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2
        = ∑ i ∈ I, min ((∑ k ∈ J, xt_pairU χ ζ ε d q e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2)
          Mt :=
      Finset.sum_congr rfl fun i hi => (xs_min_id (hrow i hi)).symm
    rw [heq]
    exact hlt.le

/-- A coordinate of a row sum of the pair kernel. -/
lemma xs_coord_row {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ} (Z : Fin N → Phase)
    (J : Finset (Fin N)) (i : Fin N) (e : Fin 3) :
    ∑ k ∈ J, xt_pairU χ ζ ε d q e μ (Z i) (Z k) =
      (∑ k ∈ J, xt_cen χ ζ ε d q μ (Z i).1 (Z k)) e := by
  rw [xs_sum_coord]
  exact Finset.sum_congr rfl fun k _ => xs_coord_eq hχ hζ hε hd μ e (Z i) (Z k)

/-- Receivers of a colouring are not sources. -/
lemma xs_disj {N : ℕ} (c : Fin N → Bool) (S : Finset (Fin N)) :
    ∀ i ∈ Finset.univ.filter (fun i => c i = true), i ∉ S.filter (fun k => c k = false) := by
  intro i hi hJi
  have h1 := (Finset.mem_filter.mp hi).2
  have h2 := (Finset.mem_filter.mp hJi).2
  exact absurd (h1.symm.trans h2) (by decide)

/-- Per colouring: a bad set of mass at most `7 exp(-A p)`, outside of which the sum over the
three coordinates of the coloured sums of squares is at most `3 L`. -/
lemma xs_bad_c {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (ha : 0 ≤ A) (hp1 : 1 ≤ likelihoodScale N)
    (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N)
    (hQ : 2 ≤ A * likelihoodScale N) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    (S : Finset (Fin N)) (c : Fin N → Bool) :
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) Bad ≤
        7 * ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) ∧
      ∀ Z : Fin N → Phase, Z ∉ Bad →
        ∑ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
          (∑ k ∈ S.filter (fun k => c k = false),
            xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2
          ≤ 3 * xs_Lval Kg Cf cf A N (likelihoodScale N) (charge N) d := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hdisj := xs_disj c S
  have hdisj' : ∀ k ∈ S.filter (fun k => c k = false),
      k ∉ Finset.univ.filter (fun i => c i = true) := fun k hk hkI => hdisj k hkI hk
  obtain ⟨G, hGm, hGmass, hGgood⟩ := xs_row_J hf ht hχ hζ hε hεd hd hd1 hN ha hp1 hdpq hlogN
    (S.filter (fun k => c k = false)) (Finset.univ.filter (fun i => c i = true)) hdisj
  choose Bd hBdm hBdmass hBdgood using fun e : Fin 3 =>
    xs_ce hf ht hχ hζ hε hd hd1 hN hQ Kg hKg hKP e (Finset.univ.filter (fun i => c i = true))
      (S.filter (fun k => c k = false)) hdisj'
  refine ⟨Gᶜ ∪ ⋃ e, Bd e, hGm.compl.union (MeasurableSet.iUnion hBdm), ?_, ?_⟩
  · rw [one_mul] at hGmass
    have hU : Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) (⋃ e, Bd e) ≤
        ∑ e : Fin 3, Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) (Bd e) :=
      measure_iUnion_fintype_le _ _
    calc _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
          (ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
            ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
            (ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
              ENNReal.ofReal (Real.exp (-A * likelihoodScale N))) +
            (ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) +
              ENNReal.ofReal (Real.exp (-A * likelihoodScale N)))) := by
        refine add_le_add hGmass (hU.trans ?_)
        rw [Fin.sum_univ_three]
        exact add_le_add (add_le_add (hBdmass 0) (hBdmass 1)) (hBdmass 2)
      _ = 7 * ENNReal.ofReal (Real.exp (-A * likelihoodScale N)) := by ring
  · intro Z hZ
    have hZG : Z ∈ G := by
      by_contra h
      exact hZ (Or.inl h)
    have hZB : ∀ e, Z ∉ Bd e := fun e h => hZ (Or.inr (Set.mem_iUnion.mpr ⟨e, h⟩))
    have hrowU : ∀ e : Fin 3, ∀ i ∈ Finset.univ.filter (fun i => c i = true),
        |∑ k ∈ S.filter (fun k => c k = false), xt_pairU χ ζ ε d (charge N) e
          (RepulsiveChaos.markLaw f t) (Z i) (Z k)| ≤
          xs_CR Cf cf A * (likelihoodScale N * charge N / d ^ 2) := by
      intro e i hi
      rw [xs_coord_row hχ hζ hε hd (RepulsiveChaos.markLaw f t) Z _ i e]
      exact (xt_coord_le _ e).trans (hGgood Z hZG i hi)
    have hg : ∀ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (∑ k ∈ S.filter (fun k => c k = false), xt_pairU χ ζ ε d (charge N) e
          (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2 ≤
          xs_Lval Kg Cf cf A N (likelihoodScale N) (charge N) d :=
      fun e => hBdgood e Z (hZB e) (hrowU e)
    rw [Fin.sum_univ_three]
    linarith [hg 0, hg 1, hg 2]

/-- Markov's inequality for the count of events `B i` containing a point. -/
lemma xs_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*} [Fintype ι]
    [Nonempty ι] (B : ι → Set Ω) (hB : ∀ i, MeasurableSet (B i)) {m θ : ℝ} (hm0 : 0 ≤ m)
    (hθ : 0 < θ) (hm : ∀ i, P (B i) ≤ ENNReal.ofReal m) :
    ∃ G : Set Ω, MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal (m / θ) ∧
      ∀ ω ∈ G, ((Finset.univ.filter (fun i => ω ∈ B i)).card : ℝ) < (Fintype.card ι : ℝ) * θ := by
  classical
  have hKpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hKθ : 0 < (Fintype.card ι : ℝ) * θ := mul_pos hKpos hθ
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  set F : Ω → ENNReal := fun ω => ∑ i, (B i).indicator (1 : Ω → ENNReal) ω with hF_def
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_const (a := (1 : ENNReal))).indicator (hB i)
  set A : Set Ω := {ω | ENNReal.ofReal (K * θ) ≤ F ω} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hFm
  refine ⟨Aᶜ, hAm.compl, ?_, ?_⟩
  · rw [compl_compl]
    have hint : ∫⁻ ω, F ω ∂P = ∑ i, P (B i) :=
      (lintegral_finsetSum _ fun i _ => (measurable_const (a := (1 : ENNReal))).indicator (hB i)).trans
        (Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hB i))
    have hsum : ∑ i, P (B i) ≤ ENNReal.ofReal (K * m) := by
      refine (Finset.sum_le_sum fun i _ => hm i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    have hmark := mul_meas_ge_le_lintegral (μ := P) hFm (ENNReal.ofReal (K * θ))
    have hc : ENNReal.ofReal (K * θ) * P A ≤ ENNReal.ofReal (K * θ) * ENNReal.ofReal (m / θ) := by
      calc ENNReal.ofReal (K * θ) * P A ≤ ∫⁻ ω, F ω ∂P := hmark
        _ = ∑ i, P (B i) := hint
        _ ≤ ENNReal.ofReal (K * m) := hsum
        _ = ENNReal.ofReal (K * θ) * ENNReal.ofReal (m / θ) := by
          rw [← ENNReal.ofReal_mul hKθ.le]
          congr 1
          field_simp
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hKθ).ne'
      ENNReal.ofReal_ne_top).1 hc
  · intro ω hω
    have hlt : F ω < ENNReal.ofReal (K * θ) := lt_of_not_ge hω
    have hFc : F ω = ((Finset.univ.filter (fun i => ω ∈ B i)).card : ENNReal) := by
      simp only [hF_def, Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
    rw [hFc, ← ENNReal.ofReal_natCast] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hKθ).1 hlt

/-- Splitting a sum over colourings into good and bad colourings, with a count bound. -/
lemma xs_count_sum {N : ℕ} (T : (Fin N → Bool) → ℝ) (bad : (Fin N → Bool) → Prop)
    [DecidablePred bad] {L Sup δ : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ Sup)
    (hgood : ∀ c, ¬ bad c → T c ≤ 3 * L) (hsup : ∀ c, T c ≤ Sup)
    (hcount : ((Finset.univ.filter bad).card : ℝ) < (2 : ℝ) ^ N * δ) :
    ∑ c, T c ≤ (2 : ℝ) ^ N * (3 * L + δ * Sup) := by
  have hpt : ∀ c, T c ≤ 3 * L + (if bad c then Sup else 0) := by
    intro c
    by_cases h : bad c
    · simp only [h, if_true]
      linarith [hsup c]
    · simp only [h, if_false, add_zero]
      exact hgood c h
  have hcard : (2 : ℝ) ^ N = ((Finset.univ : Finset (Fin N → Bool)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  calc ∑ c, T c ≤ ∑ c, (3 * L + (if bad c then Sup else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = (2 : ℝ) ^ N * (3 * L) + Sup * ((Finset.univ.filter bad).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ N * (3 * L) + Sup * ((2 : ℝ) ^ N * δ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcount.le hS)
    _ = (2 : ℝ) ^ N * (3 * L + δ * Sup) := by ring

/-- The colouring identity: the sum of squared row sums over the three coordinates is bounded
by the colour sums of coordinate-wise coloured squares. -/
lemma xs_colour_identity {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N))
    (u : Fin 3 → Fin N → Fin N → ℝ) :
    ∑ e : Fin 3, ∑ i, (∑ k ∈ S.erase i, u e i k) ^ 2 ≤
      16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ e : Fin 3,
        ∑ i ∈ Finset.univ.filter (fun i => c i = true),
          (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 := by
  have hswap : ∀ e : Fin 3, ∑ i, ∑ c : Fin N → Bool,
      (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 else 0) =
      ∑ c : Fin N → Bool, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 := by
    intro e
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_filter]
  calc ∑ e : Fin 3, ∑ i, (∑ k ∈ S.erase i, u e i k) ^ 2
      ≤ ∑ e : Fin 3, 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ i, ∑ c : Fin N → Bool,
          (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 else 0) :=
        Finset.sum_le_sum fun e _ => xt_colour_sq hN S (u e)
    _ = 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ e : Fin 3, ∑ c : Fin N → Bool,
          ∑ i ∈ Finset.univ.filter (fun i => c i = true),
            (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hswap e]
    _ = 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ e : Fin 3,
          ∑ i ∈ Finset.univ.filter (fun i => c i = true),
            (∑ k ∈ S.filter (fun k => c k = false), u e i k) ^ 2 := by
        rw [Finset.sum_comm]

lemma xs_seven_ofReal (x : ℝ) (hx : 0 ≤ x) :
    (7 : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (7 * x) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

lemma xs_ratio (a p : ℝ) :
    7 * Real.exp (-(2 * a + 4) * p) / Real.exp (-(a + 2) * p) = 7 * Real.exp (-(a + 2) * p) := by
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

lemma xs_card_le {N : ℕ} (I : Finset (Fin N)) : (I.card : ℝ) ≤ N := by
  have h := Finset.card_le_univ I
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- Crude uniform bound on a coloured sum of squares. -/
lemma xs_T_bound {N : ℕ} (u : Fin 3 → Fin N → Fin N → ℝ) (I J : Finset (Fin N)) {B0 : ℝ}
    (hB0 : 0 ≤ B0) (hu : ∀ e i k, |u e i k| ≤ B0) :
    ∑ e : Fin 3, ∑ i ∈ I, (∑ k ∈ J, u e i k) ^ 2 ≤ 3 * ((N : ℝ) * ((N : ℝ) * B0) ^ 2) := by
  have hsq : ∀ e i, (∑ k ∈ J, u e i k) ^ 2 ≤ ((N : ℝ) * B0) ^ 2 := by
    intro e i
    have h := xs_sum_bdd J (fun k => u e i k) hB0 (fun k => hu e i k)
    calc (∑ k ∈ J, u e i k) ^ 2 = |∑ k ∈ J, u e i k| ^ 2 := (sq_abs _).symm
      _ ≤ ((N : ℝ) * B0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hI : ∀ e, ∑ i ∈ I, (∑ k ∈ J, u e i k) ^ 2 ≤ (N : ℝ) * ((N : ℝ) * B0) ^ 2 := by
    intro e
    refine (Finset.sum_le_sum fun i _ => hsq e i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (xs_card_le I) (sq_nonneg _)
  rw [Fin.sum_univ_three]
  linarith [hI 0, hI 1, hI 2]

/-- The squared norms of the centred row sums, in coordinates. -/
lemma xs_norm_sq_sum {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ} (Z : Fin N → Phase)
    (T : Fin N → Finset (Fin N)) :
    ∑ i, ‖∑ k ∈ T i, xt_cen χ ζ ε d q μ (Z i).1 (Z k)‖ ^ 2 =
      ∑ e : Fin 3, ∑ i, (∑ k ∈ T i, xt_pairU χ ζ ε d q e μ (Z i) (Z k)) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [xs_coord_row hχ hζ hε hd μ Z (T i) i e, Real.norm_eq_abs, sq_abs]

lemma xs_Lval_nonneg {Kg Cf cf A n p q d : ℝ} (hKg : 0 ≤ Kg) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hd : 0 < d) (hn : 0 ≤ n) (hC1 : 0 ≤ xt_C1 Cf cf) (hK0 : 0 ≤ xt_K Cf cf) :
    0 ≤ xs_Lval Kg Cf cf A n p q d := by
  have hM : 0 ≤ 2 * xt_C1 Cf cf * q := mul_nonneg (mul_nonneg (by norm_num) hC1) hq
  have hv : 0 ≤ xt_K Cf cf * q ^ 2 / d := div_nonneg (mul_nonneg hK0 (sq_nonneg _)) hd.le
  have hB0 : 0 ≤ 32 * q / d ^ 2 := div_nonneg (mul_nonneg (by norm_num) hq) (sq_nonneg d)
  have h1 := xs_bound_nonneg hKg hn (mul_nonneg hA hp) hM hv hB0
  have h2 : 0 ≤ 2 * n * xs_bound Kg n (A * p) (2 * xt_C1 Cf cf * q) (xt_K Cf cf * q ^ 2 / d)
      (32 * q / d ^ 2) := mul_nonneg (mul_nonneg (by norm_num) hn) h1
  have h3 : 0 ≤ A * p * ((xs_CR Cf cf A * (p * q / d ^ 2)) ^ 2 + 1) :=
    mul_nonneg (mul_nonneg hA hp) (by positivity)
  unfold xs_Lval
  linarith

/-- Total coloured bound: outside a set of mass `7 exp(-(a+2)p)`, the sum of squared centred row
sums is at most `16 (3L + δ Sup)`. -/
lemma xs_total {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ likelihoodScale N)
    (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N)
    (hQ : 2 ≤ (2 * a + 4) * likelihoodScale N) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    (S : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) Gᶜ ≤
        ENNReal.ofReal (7 * Real.exp (-(a + 2) * likelihoodScale N)) ∧
      ∀ Z ∈ G, ∑ i, ‖∑ k ∈ S.erase i,
          xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ^ 2 ≤
        16 * (3 * xs_Lval Kg Cf cf (2 * a + 4) N (likelihoodScale N) (charge N) d +
          Real.exp (-(a + 2) * likelihoodScale N) *
            (3 * ((N : ℝ) * ((N : ℝ) * (32 * charge N / d ^ 2)) ^ 2))) := by
  classical
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t ht).1
  have hA0 : 0 ≤ 2 * a + 4 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqnn : 0 ≤ charge N := (inv_pos.2 hNpos).le
  have hB0 : 0 ≤ 32 * charge N / d ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hqnn) (sq_nonneg d)
  have hBall : ∀ e : Fin 3, ∀ z z' : Phase,
      |xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) z z'| ≤ 32 * charge N / d ^ 2 :=
    fun e => (xt_norms_inst hχ hζ hf ht hε hd hd1 hqnn e).1
  choose Bad hBm hBmass hBgood using fun c : Fin N → Bool =>
    xs_bad_c hf ht hχ hζ hε hεd hd hd1 hN hA0 hp1 hdpq hlogN hQ Kg hKg hKP S c
  have hm0 : 0 ≤ 7 * Real.exp (-(2 * a + 4) * likelihoodScale N) := by positivity
  have hθ : 0 < Real.exp (-(a + 2) * likelihoodScale N) := Real.exp_pos _
  have hmass : ∀ c, Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) (Bad c) ≤
      ENNReal.ofReal (7 * Real.exp (-(2 * a + 4) * likelihoodScale N)) := fun c =>
    (hBmass c).trans (le_of_eq (xs_seven_ofReal _ (Real.exp_nonneg _)))
  obtain ⟨G, hGm, hGmass, hGcount⟩ := xs_markov (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw f t)
    Bad hBm hm0 hθ hmass
  refine ⟨G, hGm, ?_, ?_⟩
  · rw [xs_ratio] at hGmass
    exact hGmass
  · intro Z hZ
    have hcardN : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hcount := hGcount Z hZ
    rw [hcardN] at hcount
    have hsum1 := xs_count_sum (N := N)
      (fun c => ∑ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (∑ k ∈ S.filter (fun k => c k = false),
          xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2)
      (fun c => Z ∈ Bad c)
      (L := xs_Lval Kg Cf cf (2 * a + 4) N (likelihoodScale N) (charge N) d)
      (Sup := 3 * ((N : ℝ) * ((N : ℝ) * (32 * charge N / d ^ 2)) ^ 2))
      (δ := Real.exp (-(a + 2) * likelihoodScale N))
      (xs_Lval_nonneg hKg hA0 (by unfold likelihoodScale; positivity) hqnn hd hNpos.le
        (xs_C1_pos' hf).le (xs_K_pos hf).le)
      (by positivity)
      (fun c hc => by
        have := hBgood c Z hc
        linarith)
      (fun c => by
        have hT := xs_T_bound (N := N)
          (fun e i k => xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k))
          (Finset.univ.filter (fun i => c i = true)) (S.filter (fun k => c k = false)) hB0
          (fun e i k => hBall e (Z i) (Z k))
        exact hT)
      hcount
    have hid := xs_colour_identity hN S
      (fun e i k => xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k))
    have hnorm := xs_norm_sq_sum (q := charge N) hχ hζ hε hd (RepulsiveChaos.markLaw f t) Z (fun i => S.erase i)
    calc ∑ i, ‖∑ k ∈ S.erase i,
          xt_cen χ ζ ε d (charge N) (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ^ 2
        = ∑ e : Fin 3, ∑ i, (∑ k ∈ S.erase i,
            xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2 := hnorm
      _ ≤ 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ e : Fin 3,
          ∑ i ∈ Finset.univ.filter (fun i => c i = true),
            (∑ k ∈ S.filter (fun k => c k = false),
              xt_pairU χ ζ ε d (charge N) e (RepulsiveChaos.markLaw f t) (Z i) (Z k)) ^ 2 := hid
      _ ≤ 16 * ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N *
          (3 * xs_Lval Kg Cf cf (2 * a + 4) N (likelihoodScale N) (charge N) d +
            Real.exp (-(a + 2) * likelihoodScale N) *
              (3 * ((N : ℝ) * ((N : ℝ) * (32 * charge N / d ^ 2)) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 16 * (3 * xs_Lval Kg Cf cf (2 * a + 4) N (likelihoodScale N) (charge N) d +
          Real.exp (-(a + 2) * likelihoodScale N) *
            (3 * ((N : ℝ) * ((N : ℝ) * (32 * charge N / d ^ 2)) ^ 2))) := by
        field_simp

end ChaosF.Proofs
