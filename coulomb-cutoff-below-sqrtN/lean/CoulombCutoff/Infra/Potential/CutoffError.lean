module

public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Setting.CutoffKernel

/-!
# Error of the cutoff field

Infrastructure I3, node A.I3.7 (PLAN §3). Realises rev4 R4.2.5 (`‖E - K_ε ∗ ρ‖∞ ≲ ε² ‖∇ρ‖∞`,
used in §2 with `N ε² ≤ 1`).
Lean form: for every kernel of the class `eq:core` (`IsCutoffKernel`, so in particular for
`maxCutoffKernel`), with explicit constant `(2π|ω| + (4π/5) C₀) ε²` times the Lipschitz constant of `ρ`:
`K - Kε` is odd, supported in `B_ε`, `|K| |z| = |z|⁻¹` has `∫_{B_ε} = 2π ε²`, and
`|Kε(z)| ≤ C₀ ε⁻³ |z|` gives `∫_{B_ε} |Kε| |z| ≤ (4π/5) C₀ ε²`.

Main declarations: `cutoffConv`, `norm_kernelConv_sub_cutoffConv_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The regularised field `Kε ∗ ρ (x) = ∫ ρ(y) Kε(x - y) dy` (A.I3.7). -/
noncomputable def cutoffConv (Kε : Pos → Pos) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, ρ y • Kε (x - y)

/-- The Coulomb kernel is odd. -/
lemma coulombKernel_neg (ω : ℝ) (x : Pos) : coulombKernel ω (-x) = -coulombKernel ω x := by
  simp [coulombKernel]

/-- A cutoff kernel vanishes at the origin (it is odd). -/
lemma IsCutoffKernel.apply_zero {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε) :
    Kε 0 = 0 := by
  have := hK.odd 0
  rw [neg_zero] at this
  have h2 : Kε 0 + Kε 0 = 0 := by nth_rewrite 1 [this]; simp
  have h3 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; exact h2
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

/-- A cutoff kernel satisfies `‖Kε z‖ ≤ C₀ ε⁻³ ‖z‖`. -/
lemma IsCutoffKernel.norm_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    (z : Pos) : ‖Kε z‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖z‖ := by
  have := hK.lipschitz z 0
  simpa [hK.apply_zero] using this

/-- A cutoff kernel is continuous (hence measurable). -/
lemma IsCutoffKernel.continuous {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε) :
    Continuous Kε := by
  have : LipschitzWith (Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) Kε :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
      exact (hK.lipschitz x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact this.continuous

/-- A.I3.7 (R4.2.5): `‖K∗ρ - Kε∗ρ‖∞ ≤ (2π|ω| + (4π/5) C₀) · Lip(ρ) · ε²`, for `ρ ∈ L¹ ∩ L^∞`
with `|ρ(x) - ρ(y)| ≤ L ‖x - y‖`. -/
theorem norm_kernelConv_sub_cutoffConv_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {ρ : Pos → ℝ} {R L : ℝ}
    (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (hL : ∀ x y, |ρ x - ρ y| ≤ L * ‖x - y‖)
    (x : Pos) :
    ‖kernelConv ω ρ x - cutoffConv Kε ρ x‖ ≤ (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * L * ε ^ 2 := by
  classical
  set D : Pos → Pos := fun z => coulombKernel ω z - Kε z with hD
  have hDsupp : ∀ z, ε ≤ ‖z‖ → D z = 0 := fun z hz => by simp [hD, hK.eq_outside z hz]
  have hDodd : ∀ z, D (-z) = -D z := fun z => by
    simp only [hD, hK.odd, coulombKernel_neg]; abel
  have hKεball : IntegrableOn Kε (Metric.ball 0 ε) :=
    (hK.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Pos) ε)).mono_set
      Metric.ball_subset_closedBall
  have hDball : IntegrableOn D (Metric.ball 0 ε) := (integrableOn_coulombKernel_ball ω hε).sub hKεball
  have hDint : Integrable D := by
    rw [← integrableOn_univ]
    have : IntegrableOn D (Metric.ball 0 ε)ᶜ := by
      refine (integrableOn_zero (μ := volume) (s := (Metric.ball (0 : Pos) ε)ᶜ) (ε' := Pos)).congr_fun (fun z hz => ?_) measurableSet_ball.compl
      exact (hDsupp z (by simpa [Metric.mem_ball, not_lt] using hz)).symm
    simpa using hDball.union this
  have hD0 : ∫ z, D z = 0 := by
    have h1 : ∫ z, D (-z) = ∫ z, D z := integral_neg_eq_self D volume
    simp_rw [hDodd] at h1
    rw [integral_neg] at h1
    have h3 : (2 : ℝ) • ∫ z, D z = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hKint := integrable_kernelConv_integrand ω hint hR x
  have hρmeas : AEStronglyMeasurable ρ volume := hint.aestronglyMeasurable
  have hRn : ∀ y, ‖ρ y‖ ≤ R := fun y => by simpa [Real.norm_eq_abs] using hR y
  have hDρ : Integrable (fun y => ρ y • D (x - y)) :=
    (hDint.comp_sub_left x).bdd_smul R hρmeas (Filter.Eventually.of_forall hRn)
  have hg : Integrable (fun z => ρ (x - z) • D z) := by
    have := hDρ.comp_sub_left x
    simpa [sub_sub_cancel] using this
  have hKεint : Integrable (fun y => ρ y • Kε (x - y)) := by
    refine (hKint.sub hDρ).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hD, smul_sub, Pi.sub_apply]; abel
  have hdiff : kernelConv ω ρ x - cutoffConv Kε ρ x = ∫ z, (ρ (x - z) - ρ x) • D z := by
    have h1 : kernelConv ω ρ x - cutoffConv Kε ρ x = ∫ y, ρ y • D (x - y) := by
      unfold kernelConv cutoffConv
      rw [← integral_sub hKint hKεint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [hD, smul_sub]
    have h2 : ∫ y, ρ y • D (x - y) = ∫ z, ρ (x - z) • D z := by
      rw [← integral_sub_left_eq_self (fun z => ρ (x - z) • D z) volume x]
      simp
    have h3 : ∫ z, (ρ (x - z) - ρ x) • D z = ∫ z, ρ (x - z) • D z := by
      simp_rw [sub_smul]
      have h4 : Integrable (fun z => ρ x • D z) := hDint.smul (ρ x)
      rw [integral_sub hg h4, integral_smul, hD0, smul_zero, sub_zero]
    rw [h1, h2, h3]
  rw [hdiff]
  have hL0 : 0 ≤ L := by
    have := hL 0 (EuclideanSpace.single 0 1)
    have h1 : ‖(0 : Pos) - EuclideanSpace.single 0 1‖ = 1 := by simp
    rw [h1, mul_one] at this
    exact (abs_nonneg _).trans this
  have hzero : ∀ z ∉ Metric.ball (0 : Pos) ε, (ρ (x - z) - ρ x) • D z = 0 := fun z hz => by
    rw [hDsupp z (by simpa [Metric.mem_ball, not_lt] using hz), smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hm1 := integrableOn_rpow_norm_ball (s := 1) (by norm_num) hε
  have hm2 := integrableOn_rpow_norm_ball (s := -2) (by norm_num) hε
  have hmaj : IntegrableOn (fun z : Pos => L * (|ω| * ‖z‖ ^ (-(1 : ℝ)) +
      C₀ * (ε ^ 3)⁻¹ * ‖z‖ ^ (-(-2 : ℝ)))) (Metric.ball 0 ε) :=
    ((hm1.const_mul |ω|).add (hm2.const_mul (C₀ * (ε ^ 3)⁻¹))).const_mul L
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Metric.ball (0 : Pos) ε)) hmaj
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun z hz => ?_))).trans
    (le_of_eq ?_)
  · have hz' : ‖z‖ < ε := by simpa [Metric.mem_ball] using hz
    have hρz : |ρ (x - z) - ρ x| ≤ L * ‖z‖ := by simpa using hL (x - z) x
    have hDz : ‖D z‖ ≤ |ω| * ‖z‖ ^ (-(2 : ℝ)) + C₀ * (ε ^ 3)⁻¹ * ‖z‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_coulombKernel_eq]
      exact add_le_add le_rfl (hK.norm_le z)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul hρz hDz (norm_nonneg _) (by positivity)).trans ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have e1 : ‖z‖ * ‖z‖ ^ (-(2 : ℝ)) = ‖z‖ ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_one_add' hn.le (by norm_num)]; norm_num
      have e2 : ‖z‖ * ‖z‖ = ‖z‖ ^ (-(-2 : ℝ)) := by
        rw [neg_neg, Real.rpow_two]; ring
      calc L * ‖z‖ * (|ω| * ‖z‖ ^ (-(2 : ℝ)) + C₀ * (ε ^ 3)⁻¹ * ‖z‖)
          = L * (|ω| * (‖z‖ * ‖z‖ ^ (-(2 : ℝ))) + C₀ * (ε ^ 3)⁻¹ * (‖z‖ * ‖z‖)) := by ring
        _ ≤ _ := le_of_eq (by rw [e1, e2])
  · rw [integral_const_mul, integral_add (hm1.const_mul |ω|) (hm2.const_mul (C₀ * (ε ^ 3)⁻¹)),
      integral_const_mul, integral_const_mul]
    have i1 := integral_rpow_norm_ball (s := 1) (by norm_num) hε
    have i2 := integral_rpow_norm_ball (s := -2) (by norm_num) hε
    rw [i1, i2]
    have e3 : ε ^ ((3 : ℝ) - 1) = ε ^ 2 := by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have e5 : ε ^ ((3 : ℝ) - -2) = ε ^ 5 := by
      rw [show (3 : ℝ) - -2 = (5 : ℕ) by norm_num, Real.rpow_natCast]
    rw [e3, e5]
    have : ε ^ 3 ≠ 0 := by positivity
    field_simp
    ring

end CoulombCutoff
