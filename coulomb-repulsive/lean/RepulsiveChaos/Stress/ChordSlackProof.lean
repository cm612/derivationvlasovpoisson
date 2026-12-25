module
public import RepulsiveChaos.Stress.Setting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proof of `chord_slack` (D7): variation of a subgradient gap along a chord.

For an admissible test `φ` (convex, `C^∞`, Lipschitz) and a support slope `ξ` at `z`, the gap
`F u = φ(z₀ + u(z₁-z₀)) - φ z - ⟪ξ, z₀ + u(z₁-z₀) - z⟫` is convex, nonnegative, and has derivative
`⟪z₁-z₀, ∇φ - ξ⟫` on the chord. Its derivative changes sign at a minimiser `u₀`, so
`∫₀¹ |F'| = F 0 + F 1 - 2 F u₀ ≤ F 0 + F 1`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- The subgradient gap along the parametrised segment `u ↦ z₀ + u • (z₁ - z₀)`. -/
noncomputable def chordGap {d : ℕ} (φ : Space d → ℝ) (z₀ z₁ ξ z : Space d) (u : ℝ) : ℝ :=
  φ (z₀ + u • (z₁ - z₀)) - φ z - inner ℝ ξ (z₀ + u • (z₁ - z₀) - z)

/-- The chord gap is convex when `φ` is convex. -/
theorem chordGap_convexOn {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (z₀ z₁ ξ z : Space d) :
    ConvexOn ℝ univ (chordGap φ z₀ z₁ ξ z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hP : a • (z₀ + x • (z₁ - z₀)) + (1 - a) • (z₀ + y • (z₁ - z₀)) =
      z₀ + (a * x + (1 - a) * y) • (z₁ - z₀) := by module
  have hQ : a • (z₀ + x • (z₁ - z₀) - z) + (1 - a) • (z₀ + y • (z₁ - z₀) - z) =
      z₀ + (a * x + (1 - a) * y) • (z₁ - z₀) - z := by module
  have hc := hφ.1.2 (mem_univ (z₀ + x • (z₁ - z₀))) (mem_univ (z₀ + y • (z₁ - z₀))) ha hb (by ring)
  simp only [smul_eq_mul] at hc
  have hc' : φ (z₀ + (a * x + (1 - a) * y) • (z₁ - z₀)) ≤
      a * φ (z₀ + x • (z₁ - z₀)) + (1 - a) * φ (z₀ + y • (z₁ - z₀)) := by
    rw [← hP]
    exact hc
  have hin : inner ℝ ξ (z₀ + (a * x + (1 - a) * y) • (z₁ - z₀) - z) =
      a * inner ℝ ξ (z₀ + x • (z₁ - z₀) - z) + (1 - a) * inner ℝ ξ (z₀ + y • (z₁ - z₀) - z) := by
    rw [← hQ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have key : a * (φ (z₀ + x • (z₁ - z₀)) - φ z - inner ℝ ξ (z₀ + x • (z₁ - z₀) - z)) +
      (1 - a) * (φ (z₀ + y • (z₁ - z₀)) - φ z - inner ℝ ξ (z₀ + y • (z₁ - z₀) - z)) =
      a * φ (z₀ + x • (z₁ - z₀)) + (1 - a) * φ (z₀ + y • (z₁ - z₀)) - φ z -
        (a * inner ℝ ξ (z₀ + x • (z₁ - z₀) - z) + (1 - a) * inner ℝ ξ (z₀ + y • (z₁ - z₀) - z)) := by
    ring
  unfold chordGap
  simp only [smul_eq_mul]
  rw [hin]
  linarith [hc', key]

/-- The chord derivative of `φ` as a directional derivative. -/
theorem chordDeriv_eq {d : ℕ} (φ : Space d → ℝ) (x v ξ : Space d) :
    inner ℝ v (gradient φ x - ξ) = fderiv ℝ φ x v - inner ℝ ξ v := by
  have hg : inner ℝ v (gradient φ x) = fderiv ℝ φ x v := by
    unfold gradient
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [inner_sub_right, hg, real_inner_comm ξ v]

/-- Derivative of the chord gap along the chord. -/
theorem chordGap_hasDerivAt {d : ℕ} {φ : Space d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (z₀ z₁ ξ z : Space d) (u : ℝ) :
    HasDerivAt (chordGap φ z₀ z₁ ξ z) (inner ℝ (z₁ - z₀) (gradient φ (z₀ + u • (z₁ - z₀)) - ξ)) u := by
  have hP : HasDerivAt (fun u : ℝ => z₀ + u • (z₁ - z₀)) (z₁ - z₀) u := by
    simpa using ((hasDerivAt_id u).smul_const (z₁ - z₀)).const_add z₀
  have hφd : HasFDerivAt φ (fderiv ℝ φ (z₀ + u • (z₁ - z₀))) (z₀ + u • (z₁ - z₀)) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have h1 : HasDerivAt (fun u : ℝ => φ (z₀ + u • (z₁ - z₀)))
      (fderiv ℝ φ (z₀ + u • (z₁ - z₀)) (z₁ - z₀)) u :=
    hφd.comp_hasDerivAt u hP
  have h2 : HasDerivAt (fun u : ℝ => inner ℝ ξ (z₀ + u • (z₁ - z₀) - z)) (inner ℝ ξ (z₁ - z₀)) u := by
    have := ((innerSL ℝ ξ).hasFDerivAt).comp_hasDerivAt u (hP.sub_const z)
    convert this using 1 <;> rfl
  have h3 := (h1.sub_const (φ z)).sub h2
  have h4 : HasDerivAt (chordGap φ z₀ z₁ ξ z)
      (fderiv ℝ φ (z₀ + u • (z₁ - z₀)) (z₁ - z₀) - inner ℝ ξ (z₁ - z₀)) u := h3
  rw [chordDeriv_eq]
  exact h4

/-- Proof of `chord_slack`: the integral of `|F'|` over the chord is at most `F 0 + F 1`, since `F ≥ 0`
and `F'` changes sign once, at a minimiser of `F` on `[0,1]`. -/
theorem chord_slack_proof {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (z₀ z₁ ξ z : Space d) (hξ : ξ ∈ supportSlopes φ z) :
    (∫ u in Icc 0 1, |inner ℝ (z₁-z₀) (gradient φ (chord u z₁ z₀)-ξ)|) ≤
      (φ z₀-φ z-inner ℝ ξ (z₀-z))+(φ z₁-φ z-inner ℝ ξ (z₁-z)) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.2.1
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = chordGap φ z₀ z₁ ξ z := ⟨_, rfl⟩
  have hconv : ConvexOn ℝ univ F := by
    rw [hFdef]
    exact chordGap_convexOn hφ.1 z₀ z₁ ξ z
  have hd : ∀ u, HasDerivAt F (inner ℝ (z₁ - z₀) (gradient φ (z₀ + u • (z₁ - z₀)) - ξ)) u := by
    intro u
    rw [hFdef]
    exact chordGap_hasDerivAt hC z₀ z₁ ξ z u
  have hDeq : ∀ u, deriv F u = inner ℝ (z₁ - z₀) (gradient φ (z₀ + u • (z₁ - z₀)) - ξ) :=
    fun u => (hd u).deriv
  have hDc : Continuous (deriv F) := by
    have hPc : Continuous (fun u : ℝ => z₀ + u • (z₁ - z₀)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hEq : deriv F = fun u => fderiv ℝ φ (z₀ + u • (z₁ - z₀)) (z₁ - z₀) - inner ℝ ξ (z₁ - z₀) := by
      funext u
      rw [hDeq u, chordDeriv_eq]
    rw [hEq]
    exact (((hC.continuous_fderiv (by simp)).comp hPc).clm_apply continuous_const).sub continuous_const
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hFc.continuousOn
  have hu₀0 : 0 ≤ u₀ := hu₀.1
  have hu₀1 : u₀ ≤ 1 := hu₀.2
  have hmin' : ∀ v ∈ Icc (0:ℝ) 1, F u₀ ≤ F v := fun v hv => hmin hv
  have hF0 : 0 ≤ F u₀ := by
    have h : φ z + inner ℝ ξ (z₀ + u₀ • (z₁ - z₀) - z) ≤ φ (z₀ + u₀ • (z₁ - z₀)) := hξ _
    rw [hFdef]
    simp only [chordGap]
    linarith
  have hleft : ∀ u ∈ Ico (0:ℝ) u₀, deriv F u ≤ 0 := by
    intro u hu
    have hus : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, by linarith [hu.2, hu₀1]⟩
    have hs := hconv.deriv_le_slope (mem_univ u) (mem_univ u₀) hu.2 (hd u).differentiableAt
    rw [slope_def_field] at hs
    have hnum : F u₀ - F u ≤ 0 := by linarith [hmin' u hus]
    have hden : 0 ≤ u₀ - u := by linarith [hu.2]
    have hq : (F u₀ - F u) / (u₀ - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hden
    linarith
  have hright : ∀ u ∈ Ioc u₀ 1, 0 ≤ deriv F u := by
    intro u hu
    have hus : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.1, hu₀0], hu.2⟩
    have hs := hconv.slope_le_deriv (mem_univ u₀) (mem_univ u) hu.1 (hd u).differentiableAt
    rw [slope_def_field] at hs
    have hnum : 0 ≤ F u - F u₀ := by linarith [hmin' u hus]
    have hden : 0 ≤ u - u₀ := by linarith [hu.1]
    have hq : 0 ≤ (F u - F u₀) / (u - u₀) := div_nonneg hnum hden
    linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |deriv F u|) volume a b :=
    fun a b => (hDc.abs).intervalIntegrable a b
  have hsplit : (∫ u in (0:ℝ)..1, |deriv F u|) =
      (∫ u in (0:ℝ)..u₀, |deriv F u|) + ∫ u in u₀..1, |deriv F u| :=
    (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
  have hL : (∫ u in (0:ℝ)..u₀, |deriv F u|) = ∫ u in (0:ℝ)..u₀, -deriv F u := by
    apply intervalIntegral.integral_congr_ae
    have h2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (0:ℝ) u₀ ↔ x ∈ Ioc (0:ℝ) u₀ :=
      Filter.eventuallyEqSet_iff.1 Ioo_ae_eq_Ioc
    filter_upwards [h2] with x hx hxI
    rw [uIoc_of_le hu₀0] at hxI
    have hxo : x ∈ Ioo (0:ℝ) u₀ := hx.mpr hxI
    rw [abs_of_nonpos (hleft x ⟨hxo.1.le, hxo.2⟩)]
  have hR : (∫ u in u₀..1, |deriv F u|) = ∫ u in u₀..1, deriv F u := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hu₀1] at hx
    exact abs_of_nonneg (hright x hx)
  have hFint1 : ∫ u in (0:ℝ)..u₀, deriv F u = F u₀ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => by rw [hDeq x]; exact hd x) (hDc.intervalIntegrable _ _)
  have hFint2 : ∫ u in u₀..1, deriv F u = F 1 - F u₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => by rw [hDeq x]; exact hd x) (hDc.intervalIntegrable _ _)
  have hF0v : F 0 = φ z₀ - φ z - inner ℝ ξ (z₀ - z) := by
    rw [hFdef]
    simp [chordGap]
  have hF1v : F 1 = φ z₁ - φ z - inner ℝ ξ (z₁ - z) := by
    rw [hFdef]
    simp [chordGap]
  have hch : ∀ u : ℝ, chord u z₁ z₀ = z₀ + u • (z₁ - z₀) := fun u => by
    simp only [chord]
    module
  have hcongr : (∫ u in (0:ℝ)..1, |inner ℝ (z₁-z₀) (gradient φ (chord u z₁ z₀)-ξ)|) =
      ∫ u in (0:ℝ)..1, |deriv F u| := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hch]
    rw [hDeq u]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hcongr,
    hsplit, hL, hR, intervalIntegral.integral_neg, hFint1, hFint2, hF0v, hF1v]
  linarith

end RepulsiveChaos
