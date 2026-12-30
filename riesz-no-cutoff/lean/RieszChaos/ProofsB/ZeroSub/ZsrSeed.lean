module

public import RieszChaos.ProofsB.ZeroSub.ZsrArc
public import RieszChaos.ProofsB.VarSup.ProcessH1

/-! # The time-integrated symmetric generator at the subcritical scale -/
@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs M6

theorem zsr_regKernel_min {α R : ℝ} {χ : ℝ → ℝ} (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (y : Pos) :
    ‖regularisedKernel α χ R y‖ ≤ min (R⁻¹ ^ α) (‖y‖⁻¹ ^ α) := by
  by_cases h : ‖y‖ ≤ R
  · rw [regularisedKernel_of_pos hR,
      hχ.eq_one _ (by positivity) ((div_le_one hR).2 h), sub_self, zero_smul, norm_zero]
    positivity
  · have hr := (lt_of_not_ge h)
    have hmin : min (R⁻¹ ^ α) (‖y‖⁻¹ ^ α) = ‖y‖⁻¹ ^ α := min_eq_right
      (Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hr.le) (by linarith [hα.1]))
    rw [hmin, ← Real.rpow_neg_eq_inv_rpow]
    exact (varSup_h1_norm_le hχ hR _).trans (pr_norm_riesz_le hα _)

theorem zsr_rpow_dist {α R x : ℝ} (hα : 1 < α) (hR : 0 < R) (hx : 0 ≤ x) :
    x * min (R⁻¹ ^ α) (x⁻¹ ^ α) ≤ R ^ (1 - α) := by
  have hpow (a : ℝ) (ha : 0 < a) : a * a⁻¹ ^ α = a ^ (1 - α) := by
    rw [← Real.rpow_neg_eq_inv_rpow, show 1 - α = -α + 1 by ring,
      Real.rpow_add_one ha.ne', mul_comm]
  rcases le_total x R with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hx).trans
      ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (hpow R hR))
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hx).trans
      ((hpow x (hR.trans_le h)).le.trans
        (Real.rpow_le_rpow_of_nonpos hR h (by linarith)))

set_option maxHeartbeats 750000 in
/-- A pairwise product bound on the score and on its difference, together
with the relative speed's arclength estimate, gives the weighted duration seed. -/
theorem zsr_seed {α T R L A B E : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hT : 0 < T) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hforce : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y,
      ‖rieszField α f r x - rieszField α f r y‖ ≤ L * ‖x-y‖)
    {w : Phase → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hsco : ∀ r ∈ Icc (0 : ℝ) T, ∀ z y,
      ‖velocityScore g r (Φ r 0 z)‖ ≤ B * w z * w y)
    (hdel : ∀ r ∈ Icc (0 : ℝ) T, ∀ z y,
      ‖velocityScore g r (Φ r 0 z) - velocityScore g r (Φ r 0 y)‖ ≤
        A * ‖Φ r 0 z - Φ r 0 y‖ * w z * w y)
    (hfield : ∀ r ∈ Icc (0 : ℝ) T, ∀ x, ‖regularisedRieszField α χ R g r x‖ ≤ E)
    (hcont : ∀ z y, ContinuousOn
      (fun r => regularisedPulledBackKernel α χ R g Φ r z y) (Icc (0 : ℝ) T))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) (z z' : Phase) :
    let Carc := ((Nat.ceil (T * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) *
      max (12 * Real.sqrt L * T) 16
    let C := A * (T + Carc + 2 * Carc / (1 - (2:ℝ) ^ (1 - α))) + 2 * B * E * T
    |∫ r in s..t, regularisedPulledBackKernel α χ R g Φ r z z' +
      regularisedPulledBackKernel α χ R g Φ r z' z| ≤
        C * R ^ (1-α) * w z * w z' := by
  dsimp only
  let Carc := ((Nat.ceil (T * Real.sqrt (2 * L)) + 2 : ℕ) : ℝ) * max (12 * Real.sqrt L * T) 16
  let k := fun r => regularisedPulledBackKernel α χ R g Φ r z z' +
    regularisedPulledBackKernel α χ R g Φ r z' z
  let y := fun r => position (Φ r 0 z) - position (Φ r 0 z')
  let V := fun r => velocity (Φ r 0 z) - velocity (Φ r 0 z')
  let G := fun r => rieszField α f r (position (Φ r 0 z)) -
    rieszField α f r (position (Φ r 0 z'))
  let kin := fun r => ‖V r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)
  let weight := w z * w z'
  have hw0 : 0 ≤ weight := mul_nonneg (hw z) (hw z')
  obtain ⟨hy, hV⟩ := varSup_h1_relative hΦ hT.le z z'
  have hG : ∀ r ∈ Icc (0 : ℝ) T, ‖G r‖ ≤ L * ‖y r‖ := fun r hr => hforce r hr _ _
  have hc : 0 ≤ Carc := by dsimp [Carc]; positivity
  have hα1 := hα.1
  have hbmin : 1 ≤ R ^ (1-α) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hR hR1 (by linarith : 1-α ≤ 0)
  have hpoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      |k r| ≤ A * weight * (R ^ (1-α) + kin r) + (2 * B * E) * weight := by
    let ψ := velocityScore g r (Φ r 0 z)
    let ψ' := velocityScore g r (Φ r 0 z')
    let K := regularisedKernel α χ R (y r)
    let e := regularisedRieszField α χ R g r (position (Φ r 0 z))
    let e' := regularisedRieszField α χ R g r (position (Φ r 0 z'))
    have hneg : position (Φ r 0 z') - position (Φ r 0 z) = -(y r) := by dsimp [y]; abel
    have heq : k r = ⟪ψ - ψ', K⟫_ℝ - ⟪ψ, e⟫_ℝ - ⟪ψ', e'⟫_ℝ := by
      dsimp only [k, regularisedPulledBackKernel, regularisedLinearisedKernel,
        regularisedForceKernel, ψ, ψ', K, e, e']
      rw [hneg, m4_regularisedKernel_neg hR]
      dsimp only [y]
      simp only [inner_sub_left, inner_sub_right, inner_neg_right]
      ring
    have hnorm : ‖Φ r 0 z - Φ r 0 z'‖ ≤ ‖y r‖ + ‖V r‖ := by
      change max ‖y r‖ ‖V r‖ ≤ _
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hdiff : ‖ψ - ψ'‖ ≤ A * weight * (‖y r‖ + ‖V r‖) := by
      have he : A * ‖Φ r 0 z - Φ r 0 z'‖ * w z * w z' =
          A * weight * ‖Φ r 0 z - Φ r 0 z'‖ := by dsimp [weight]; ring
      exact (hdel r hr z z').trans (he.le.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
    have hp : |⟪ψ - ψ', K⟫_ℝ| ≤ A * weight * (R ^ (1-α) + kin r) := by
      refine (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hdiff (zsr_regKernel_min hα hχ hR _) (norm_nonneg _) (by positivity)).trans ?_)
      dsimp only [kin]
      rw [mul_assoc, add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (zsr_rpow_dist hα1 hR (norm_nonneg _)) le_rfl)
        (by positivity)
    have hψ : ‖ψ‖ ≤ B * weight := (hsco r hr z z').trans_eq (by dsimp [weight]; ring)
    have hψ' : ‖ψ'‖ ≤ B * weight := (hsco r hr z' z).trans_eq (by dsimp [weight]; ring)
    have he1 := (abs_real_inner_le_norm ψ e).trans
      (mul_le_mul hψ (hfield r hr _) (norm_nonneg _) (mul_nonneg hB hw0))
    have he2 := (abs_real_inner_le_norm ψ' e').trans
      (mul_le_mul hψ' (hfield r hr _) (norm_nonneg _) (mul_nonneg hB hw0))
    rw [heq]
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp he1)) he2)).trans_eq
      (by ring)
  have hordered (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b) :
      |∫ r in a..b, k r| ≤
        (A * (T + Carc + 2 * Carc / (1 - (2:ℝ) ^ (1 - α))) + 2 * B * E * T) *
          R ^ (1 - α) * w z * w z' := by
    have hsub : Icc a b ⊆ Icc (0 : ℝ) T := fun r hr => ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
    have hyc : ContinuousOn (fun r => ‖y r‖) (Icc a b) :=
      (show ContinuousOn y (Icc a b) from fun r hr =>
        (hy r (hsub hr)).continuousWithinAt.mono hsub).norm
    have hVc : ContinuousOn (fun r => ‖V r‖) (Icc a b) :=
      (show ContinuousOn V (Icc a b) from fun r hr =>
        (hV r (hsub hr)).continuousWithinAt.mono hsub).norm
    have harc := m4_arclen_ball (X := y) (V := V) (G := G) (T0 := T) (L := L)
      hL hT hy hV hG ha.1 hb.2 hab
    obtain ⟨hint, hkin⟩ := zsr_arclength_rpow hα1 hR hc hab hyc hVc harc
    have hki : IntervalIntegrable kin volume a b := hint
    have hk : IntervalIntegrable k volume a b := by
      rw [← uIcc_of_le hab] at hsub
      exact (((hcont z z').add (hcont z' z)).mono hsub).intervalIntegrable
    let J := A * weight * R ^ (1-α) + (2 * B * E) * weight
    have hmon : (∫ r in a..b, |k r|) ≤ ∫ r in a..b, A * weight * kin r + J := by
      refine intervalIntegral.integral_mono_on hab hk.abs
        ((hki.const_mul (A * weight)).add intervalIntegrable_const) fun r hr => ?_
      have hp := hpoint r (hsub hr)
      dsimp [J]
      linarith only [hp, mul_add (A * weight) (R ^ (1-α)) (kin r)]
    have htime : b - a ≤ T := by linarith [ha.1, hb.2]
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    calc |∫ r in a..b, k r| ≤ ∫ r in a..b, |k r| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ _ := hmon
      _ = A * weight * (∫ r in a..b, kin r) + J * (b - a) := by
        rw [intervalIntegral.integral_add (hki.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
      _ ≤ A * weight * ((Carc + 2 * Carc / (1 - (2:ℝ) ^ (1 - α))) * R ^ (1-α)) + J * T :=
        add_le_add (mul_le_mul_of_nonneg_left hkin (mul_nonneg hA hw0))
          (mul_le_mul_of_nonneg_left htime hJ)
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_left hbmin (show 0 ≤ 2 * B * E * T * weight by positivity)
        dsimp [J, weight] at *
        nlinarith only [he]
  rcases le_total s t with h | h
  · exact hordered s t hs ht h
  · change |∫ r in s..t, k r| ≤ _
    rw [intervalIntegral.integral_symm t s, abs_neg]
    exact hordered t s ht hs h

#print axioms zsr_regKernel_min
#print axioms zsr_rpow_dist
#print axioms zsr_seed

end RieszChaos.ProofsB
