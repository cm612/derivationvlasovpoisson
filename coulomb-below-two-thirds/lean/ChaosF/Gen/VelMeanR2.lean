module

public import ChaosF.Gen.KernelVel
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-! # Part F, general velocity field: the second projection term is of order `R^2` (`vmr_`)

`velMean s f K t x = int J_s(x-y) . K(y) dy` (`gen_velMean_eq_velJ`), where `J_s = velJ s f t` is bounded and Lipschitz
(`gen_velJ_jets`).  `K` is odd, so `int K = 0` and `velMean = int (J_s(x-y) - J_s(x)) . K(y) dy`.  With
`|K(y)| <= D |y|^{-2}` and `|J_s(x-y) - J_s(x)| <= L |y|` this gives `|velMean| <= L D int_{|y|<R} |y|^{-1} dy = 2 pi L D R^2`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Classical CoulombCutoff RepulsiveChaos

/-- The second projection term of a general velocity field: `|velMean| <= 16 pi C Cs I D R^2`, `I = int exp(-c|v|)`. -/
theorem vmr_velMean_norm_le {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (D R : ℝ) (hD : 0 ≤ D) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ ‖x‖ → K x = 0) (hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ D / ‖x‖ ^ 2) (x : Pos) :
    ‖velMean s f K t x‖ ≤ 16 * Real.pi * (C * Cs * (∫ v : Pos, Real.exp (-(c * ‖v‖)))) * D * R ^ 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 8 * C * Cs * (∫ v : Pos, Real.exp (-(c * ‖v‖))) := ⟨_, rfl⟩
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hC : 0 ≤ C := hf.C_pos.le
  have hCs : 0 ≤ Cs := hs.C_nonneg ht
  have hL0 : 0 ≤ L := by rw [hLdef]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hCs) hI0
  have hexp (z : Pos) : Real.exp (-(c * ‖z‖)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hf.c_pos.le (norm_nonneg _)))
  obtain ⟨hVc, hVb⟩ := gen_velJ_jets hf hs ht
  -- `J_s` is bounded and Lipschitz with constant `L = 8 C Cs I`
  have hVbd : ∀ z : Pos, ‖velJ s f t z‖ ≤ L := fun z => by
    have h := hVb 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero] at h
    rw [hLdef]
    exact h.trans (mul_le_of_le_one_right (by rw [← hLdef]; exact hL0) (hexp z))
  have hlip : ∀ a b : Pos, ‖velJ s f t a - velJ s f t b‖ ≤ L * ‖a - b‖ := by
    intro a b
    have hd : ∀ z : Pos, ‖fderiv ℝ (velJ s f t) z‖ ≤ L := fun z => by
      have h := hVb 1 (by norm_num) z
      rw [norm_iteratedFDeriv_one] at h
      rw [hLdef]
      exact h.trans (mul_le_of_le_one_right (by rw [← hLdef]; exact hL0) (hexp z))
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hVc.differentiable (by norm_num) y)
      (fun y _ => hd y) convex_univ (mem_univ b) (mem_univ a)
  -- `K` is integrable (continuous, zero off the ball)
  have hzero : ∀ z ∉ Metric.ball (0:Pos) R, K z = 0 := fun z hz =>
    hsupp z (by simpa [Metric.mem_ball, not_lt] using hz)
  have hKI : Integrable K := by
    have he : K = (Metric.ball (0:Pos) R).indicator K := by
      funext z
      by_cases hz : z ∈ Metric.ball (0:Pos) R
      · simp [hz]
      · rw [Set.indicator_of_notMem hz, hzero z hz]
    have hball : IntegrableOn K (Metric.ball (0:Pos) R) :=
      (hKc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Pos) R)).mono_set Metric.ball_subset_closedBall
    rw [he]
    exact (integrable_indicator_iff measurableSet_ball).2 hball
  -- `int K = 0` by oddness
  have hKint0 : ∫ y, K y = 0 := by
    have h1 : ∫ y, K (-y) = ∫ y, K y := integral_neg_eq_self K volume
    simp only [hKodd, integral_neg] at h1
    have h2 : (2:ℝ) • ∫ y, K y = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [gen_velMean_eq_velJ hf hs ht K hKc.measurable M hM x]
  -- the constant term `J_s(x)` integrates to zero
  have hconst : ∫ y, inner ℝ (velJ s f t x) (K y) = 0 := by
    rw [integral_inner hKI (velJ s f t x), hKint0, inner_zero_right]
  have hcont1 : Continuous (fun y : Pos => velJ s f t (x - y) - velJ s f t x) :=
    (hVc.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hI1 : Integrable (fun y : Pos => inner ℝ (velJ s f t (x - y) - velJ s f t x) (K y)) := by
    refine Integrable.mono' (hKI.norm.const_mul (2 * L)) (hcont1.inner hKc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have ha : ‖velJ s f t (x - y) - velJ s f t x‖ ≤ 2 * L :=
      (norm_sub_le _ _).trans (by linarith [hVbd (x - y), hVbd x])
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hI2 : Integrable (fun y : Pos => inner ℝ (velJ s f t x) (K y)) :=
    Integrable.mono' (hKI.norm.const_mul L) (continuous_const.inner hKc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hVbd x) (norm_nonneg _)))
  have hsplit : ∫ y, inner ℝ (velJ s f t (x - y)) (K y) =
      ∫ y, inner ℝ (velJ s f t (x - y) - velJ s f t x) (K y) := by
    have e : ∀ y : Pos, inner ℝ (velJ s f t (x - y)) (K y) =
        inner ℝ (velJ s f t (x - y) - velJ s f t x) (K y) + inner ℝ (velJ s f t x) (K y) := fun y => by
      rw [← inner_add_left, sub_add_cancel]
    simp_rw [e]
    rw [integral_add hI1 hI2, hconst, add_zero]
  rw [hsplit]
  -- the integrand vanishes off the ball; on the ball it is bounded by `L D |y|^{-1}`
  have hz : ∀ y ∉ Metric.ball (0:Pos) R, inner ℝ (velJ s f t (x - y) - velJ s f t x) (K y) = 0 :=
    fun y hy => by rw [hzero y hy, inner_zero_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hm := integrableOn_rpow_norm_ball (s := 1) (r := R) (by norm_num) hR
  refine (norm_integral_le_of_norm_le (hm.const_mul (L * D))
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun y hy => ?_))).trans (le_of_eq ?_)
  · by_cases hy0 : y = 0
    · subst hy0
      simp
    · have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have ha : ‖velJ s f t (x - y) - velJ s f t x‖ ≤ L * ‖y‖ := by
        have h := hlip (x - y) x
        rwa [sub_sub_cancel_left, norm_neg] at h
      calc ‖inner ℝ (velJ s f t (x - y) - velJ s f t x) (K y)‖
          ≤ (L * ‖y‖) * (D / ‖y‖ ^ 2) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul ha (hdec y hy0) (norm_nonneg _) (mul_nonneg hL0 hp.le))
        _ = (L * D) * ‖y‖ ^ (-(1:ℝ)) := by
            rw [Real.rpow_neg_one]
            field_simp
  · rw [integral_const_mul, integral_rpow_norm_ball (s := 1) (r := R) (by norm_num) hR, hLdef]
    norm_num [Real.rpow_two]
    ring

end ChaosF
