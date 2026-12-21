module

public import CoulombCutoff.Long.S5Paths.MultiplicityAux
public import CoulombCutoff.Long.S5Paths.PartnerMaskAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- On restarting from the actual marks, the position error grows linearly from zero.
The factor of elapsed time is needed when comparing the actual and reference near tubes. -/
theorem slowDom_position_error {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (hΦ : IsParticleFlow pd.Kε pd.Φ)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hφ : IsVlasovCharacteristic ω f pd.φ)
    {B Cs Lip ts a s : ℝ} (hLip0 : 0 ≤ Lip)
    (hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ t u z - pd.φ t u z'‖ ≤ Lip * ‖z - z'‖)
    (hcomp : ∀ t u r z, pd.φ t u (pd.φ u r z) = pd.φ t r z)
    (hstop : pd.BeforeStop B Cs ts Z₀) (hTs : ts ≤ pd.T)
    (ha : 0 ≤ a) (hs : s ∈ Set.Icc (0 : ℝ) (ts - a)) (j : Fin N) :
    ‖pd.errPos Z₀ a s j‖ ≤ (1 + 2 * Lip) * (Cs * etaScale pd.β N) * s := by
  let E := (1 + 2 * Lip) * (Cs * etaScale pd.β N)
  have he (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (ts - a)) :
      phaseDist (pd.Φ (a + r) Z₀ j) (pd.φ (a + r) a (pd.Φ a Z₀ j)) ≤ E :=
    multAux_stab hLip hLip0 hcomp (fun t ht k => (hstop t ht).2 k) hTs ha
      (by linarith [hr.1]) (by linarith [hr.2]) j
  have he0 : pd.errPos Z₀ a 0 j = 0 := by
    simp [PathData.errPos, refPos, hφ.self]
  have h := multAux_errPos_lip pd hΦ hφ Z₀ a (ts - a) E j he s hs 0
    ⟨le_rfl, hs.1.trans hs.2⟩
  simpa only [he0, sub_zero, abs_of_nonneg hs.1] using h

/-- Two such errors control the enlargement of any actual contact tube in restarted marks. -/
theorem slowDom_reference_tube {N : ℕ} (pd : PathData N) (Z₀ : Config N) (j k : Fin N)
    {a s E r : ℝ}
    (hj : ‖pd.errPos Z₀ a s j‖ ≤ E * s) (hk : ‖pd.errPos Z₀ a s k‖ ≤ E * s)
    (hr : ‖(pd.Φ (a + s) Z₀ j).1 - (pd.Φ (a + s) Z₀ k).1‖ ≤ r) :
    ‖refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)‖ ≤
      r + 2 * E * s := by
  let X := (pd.Φ (a + s) Z₀ j).1 - (pd.Φ (a + s) Z₀ k).1
  let Y := refPos pd.φ a s (pd.Φ a Z₀ j) - refPos pd.φ a s (pd.Φ a Z₀ k)
  have hY : Y = X + (pd.errPos Z₀ a s k - pd.errPos Z₀ a s j) := by
    dsimp [X, Y, PathData.errPos]
    abel
  change ‖Y‖ ≤ _
  rw [hY]
  linarith only [norm_add_le X (pd.errPos Z₀ a s k - pd.errPos Z₀ a s j),
    norm_sub_le (pd.errPos Z₀ a s k) (pd.errPos Z₀ a s j), hj, hk, hr]

/-- Actual contacts outside the error scale are bounded by the first, integral part of
the slow kernel. This comparison does not use a very-slow exclusion. -/
theorem slowDom_far_contact {ε B τ x y A : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hy : 0 ≤ y) (hA : 0 ≤ A) (hx : τ ≤ x) (hb : x ≤ B)
    (hxy : y ≤ x + A * τ) :
    τ ≤ B ∧ y ≤ (1 + A) * B ∧
      (ε + x) ^ (-(2 : ℝ)) ≤ (2 + A) ^ (2 : ℕ) * (τ + y) ^ (-(2 : ℝ)) := by
  have hx0 : 0 < x := hτ.trans_le hx
  have hu : 0 < ε + x := add_pos hε hx0
  have hv : 0 < τ + y := add_pos_of_pos_of_nonneg hτ hy
  have hC : 0 < 2 + A := by linarith
  refine ⟨hx.trans hb, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hx.trans hb) hA
    linarith only [h, hb, hxy]
  · have hmain : τ + y ≤ (2 + A) * (ε + x) := by
      have h := mul_le_mul_of_nonneg_left hx hA
      have h' := mul_nonneg hA hε.le
      linarith only [hx, hxy, h, h', hε]
    rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le, Real.rpow_two, Real.rpow_two]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hu _) (pow_pos hv _)]
    simp only [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hv.le hmain 2

/-- Integrate the far-contact comparison on a stopped prefix and enlarge the
nonnegative reference integral to the entire window. -/
theorem slowDom_far_integral {ε B τ A M s J : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hs : 0 ≤ s) (hsJ : s ≤ J)
    (P : Set ℝ) (x y F : ℝ → ℝ) (hy0 : ∀ t, 0 ≤ y t) (hy : Continuous y)
    (hF : IntervalIntegrable (P.indicator F) volume 0 s)
    (hcontact : ∀ t ∈ Set.Icc (0 : ℝ) s, t ∈ P →
      τ ≤ x t ∧ x t ≤ B ∧ y t ≤ x t + A * τ ∧
        F t ≤ M * (ε + x t) ^ (-(2 : ℝ))) :
    (∫ t in (0 : ℝ)..s, P.indicator F t) ≤
      (M * (2 + A) ^ (2 : ℕ)) * (∫ t in (0 : ℝ)..J,
        if τ ≤ B ∧ y t ≤ (1 + A) * B then (τ + y t) ^ (-(2 : ℝ)) else 0) := by
  let Q : Set ℝ := {t | τ ≤ B ∧ y t ≤ (1 + A) * B}
  let G (t : ℝ) := (τ + y t) ^ (-(2 : ℝ))
  have hg (t : ℝ) : 0 < τ + y t := add_pos_of_pos_of_nonneg hτ (hy0 t)
  have hc : Continuous G := by
    have hh := ((continuous_const.add hy).pow 2).inv₀ (fun t => (pow_pos (hg t) _).ne')
    convert hh using 1
    ext t
    change (τ + y t) ^ (-(2 : ℝ)) = ((τ + y t) ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg (hg t).le, Real.rpow_two]
  have hQ : MeasurableSet Q :=
    (MeasurableSet.const _).inter (measurableSet_le hy.measurable measurable_const)
  let C := M * (2 + A) ^ (2 : ℕ)
  have hC : 0 ≤ C := mul_nonneg hM (sq_nonneg _)
  have hi := partner_intervalIntegrable_indicator hc hQ 0 J
  have hi' := partner_intervalIntegrable_indicator hc hQ 0 s
  have hQeq (t : ℝ) : Q.indicator G t =
        if τ ≤ B ∧ y t ≤ (1 + A) * B then (τ + y t) ^ (-(2 : ℝ)) else 0 := by
    by_cases h : τ ≤ B ∧ y t ≤ (1 + A) * B
    · rw [Set.indicator_of_mem (show t ∈ Q from h), ite_eq_left h]
    · rw [Set.indicator_of_notMem (show t ∉ Q from h), ite_eq_right h]
  simp_rw [← hQeq]
  change _ ≤ C * ∫ t in (0 : ℝ)..J, Q.indicator G t
  refine (le_trans (intervalIntegral.integral_mono_on hs hF (hi'.const_mul C) ?_) ?_)
  · intro t ht
    by_cases hp : t ∈ P
    · obtain ⟨hl, hb, hxy, hf⟩ := hcontact t ht hp
      obtain ⟨hτB, hyB, hdom⟩ := slowDom_far_contact hε hτ (hy0 t) hA hl hb hxy
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show t ∈ Q from ⟨hτB, hyB⟩)]
      exact hf.trans (by dsimp [C, G]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdom hM)
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg hC (Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (hg z).le _) _)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hs hsJ
      (Filter.Eventually.of_forall fun t => Set.indicator_nonneg
        (fun z _ => Real.rpow_nonneg (hg z).le _) _) hi) hC

end CoulombCutoff
