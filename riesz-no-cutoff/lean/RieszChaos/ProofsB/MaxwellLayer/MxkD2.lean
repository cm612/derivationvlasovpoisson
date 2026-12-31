module

public import RieszChaos.ProofsB.MaxwellLayer.MxkD
public import RieszChaos.ProofsB.MaxwellLayer.MxkC1
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! # The gradient of the truncated potential is bounded by `C |y|^(-2)` uniformly in the scales -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The radial profile of the truncated potential: `Y χ τ r y = mxkA χ τ r ‖y‖`. -/
noncomputable def mxkA (χ : ℝ → ℝ) (τ r u : ℝ) : ℝ := (χ (u / τ) - χ (u / r)) / u

/-- Derivative of the radial profile. -/
noncomputable def mxkAp (χ : ℝ → ℝ) (τ r u : ℝ) : ℝ :=
  ((deriv χ (u / τ) * (1 / τ) - deriv χ (u / r) * (1 / r)) * u - (χ (u / τ) - χ (u / r)) * 1) / u ^ 2

lemma mxk_Y_eq_mxkA (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : Y χ τ r y = mxkA χ τ r ‖y‖ := rfl

lemma mxk_chi_hasDerivAt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt χ (deriv χ p) p :=
  ((hχ.contDiffOn.contDiffAt (Ici_mem_nhds hp)).differentiableAt (by simp)).hasDerivAt

lemma mxk_mxkA_hasDerivAt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r u : ℝ} (hτ : 0 < τ)
    (hr : 0 < r) (hu : 0 < u) : HasDerivAt (mxkA χ τ r) (mxkAp χ τ r u) u := by
  have h1 : HasDerivAt (fun v => χ (v / τ)) (deriv χ (u / τ) * (1 / τ)) u := by
    have := (mxk_chi_hasDerivAt hχ (div_pos hu hτ)).comp u ((hasDerivAt_id u).div_const τ)
    convert this using 1 <;> first | rfl | simp [one_div]
  have h2 : HasDerivAt (fun v => χ (v / r)) (deriv χ (u / r) * (1 / r)) u := by
    have := (mxk_chi_hasDerivAt hχ (div_pos hu hr)).comp u ((hasDerivAt_id u).div_const r)
    convert this using 1 <;> first | rfl | simp [one_div]
  have hQ := ((h1.sub h2).div (hasDerivAt_id u) hu.ne')
  unfold mxkA mxkAp
  convert hQ using 1 <;> rfl

lemma mxk_term_bound {χ : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∀ u ∈ Icc (1 : ℝ) 2, |deriv χ u| ≤ M)
    (hz : ∀ v : ℝ, 0 < v → (v < 1 ∨ 2 < v) → deriv χ v = 0)
    {τ u : ℝ} (hτ : 0 < τ) (hu : 0 < u) :
    |deriv χ (u / τ) * (1 / τ) * u| ≤ 2 * M := by
  have e : deriv χ (u / τ) * (1 / τ) * u = deriv χ (u / τ) * (u / τ) := by
    field_simp
  rw [e]
  by_cases h : u / τ ∈ Icc (1 : ℝ) 2
  · rw [abs_mul, abs_of_pos (div_pos hu hτ)]
    have hD := hbd _ h
    have hq : u / τ ≤ 2 := h.2
    nlinarith [abs_nonneg (deriv χ (u / τ)), div_pos hu hτ]
  · have hv : (u / τ < 1 ∨ 2 < u / τ) := by
      rcases lt_or_ge (u / τ) 1 with h1 | h1
      · exact Or.inl h1
      · right
        by_contra hc
        exact h ⟨h1, le_of_not_gt hc⟩
    rw [hz _ (div_pos hu hτ) hv]
    simp only [zero_mul, abs_zero]
    positivity

lemma mxk_mxkAp_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {M : ℝ} (hM0 : 0 ≤ M)
    (hbd : ∀ u ∈ Icc (1 : ℝ) 2, |deriv χ u| ≤ M)
    {τ r u : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hu : 0 < u) :
    |mxkAp χ τ r u| ≤ (4 * M + 1) / u ^ 2 := by
  have hz : ∀ v : ℝ, 0 < v → (v < 1 ∨ 2 < v) → deriv χ v = 0 := by
    intro v hv hv'
    rcases hv' with h | h
    · exact mxk_chi_deriv_zero_lt hχ hv h
    · exact mxk_chi_deriv_zero_gt hχ h
  have hN : |χ (u / τ) - χ (u / r)| ≤ 1 := by
    obtain ⟨a0, a1⟩ := mxk_chi_range hχ (u := u / τ) (div_pos hu hτ).le
    obtain ⟨b0, b1⟩ := mxk_chi_range hχ (u := u / r) (div_pos hu hr).le
    rw [abs_le]
    constructor <;> linarith
  have hT1 := mxk_term_bound hM0 hbd hz hτ hu
  have hT2 := mxk_term_bound hM0 hbd hz hr hu
  have hnum : |(deriv χ (u / τ) * (1 / τ) - deriv χ (u / r) * (1 / r)) * u
      - (χ (u / τ) - χ (u / r)) * 1| ≤ 4 * M + 1 := by
    have e : (deriv χ (u / τ) * (1 / τ) - deriv χ (u / r) * (1 / r)) * u
        = deriv χ (u / τ) * (1 / τ) * u - deriv χ (u / r) * (1 / r) * u := by ring
    rw [e]
    have h3 := abs_sub (deriv χ (u / τ) * (1 / τ) * u - deriv χ (u / r) * (1 / r) * u)
      ((χ (u / τ) - χ (u / r)) * 1)
    have h4 := abs_sub (deriv χ (u / τ) * (1 / τ) * u) (deriv χ (u / r) * (1 / r) * u)
    have hN1 : |(χ (u / τ) - χ (u / r)) * 1| ≤ 1 := by rw [mul_one]; exact hN
    linarith
  unfold mxkAp
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < u ^ 2)]
  exact div_le_div_of_nonneg_right hnum (by positivity)

lemma mxk_inv_sq_eq {s : ℝ} (hs : 0 < s) : s ^ (-(2 : ℝ)) = 1 / s ^ 2 := by
  rw [Real.rpow_neg hs.le, Real.rpow_two, one_div]

/-- The gradient of the truncated potential is bounded by `C |y|^(-2)`, with `C` depending only
on the cutoff, for all scales `τ, r > 0`. -/
lemma mxk_grad_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r : ℝ), 0 < τ → 0 < r → ∀ y : Pos, y ≠ 0 →
      ‖gradient (Y χ τ r) y‖ ≤ C * ‖y‖ ^ (-(2 : ℝ)) := by
  obtain ⟨M, hM0, hbd⟩ := mxk_chi_deriv_bound hχ
  refine ⟨4 * M + 1, by positivity, fun τ r hτ hr y hy => ?_⟩
  have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hY := mxk_mxkA_hasDerivAt hχ hτ hr hs
  have hdn : DifferentiableAt ℝ (fun x : Pos => ‖x‖) y :=
    (((contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 (fun x : Pos => ‖x‖) y))).differentiableAt (by norm_num)
  have hn : HasFDerivAt (fun x : Pos => ‖x‖) (fderiv ℝ (fun x : Pos => ‖x‖) y) y :=
    hdn.hasFDerivAt
  have hcomp := hY.comp_hasFDerivAt y hn
  have hfun : Y χ τ r = mxkA χ τ r ∘ fun x : Pos => ‖x‖ := rfl
  have hder : fderiv ℝ (Y χ τ r) y = mxkAp χ τ r ‖y‖ • fderiv ℝ (fun x : Pos => ‖x‖) y := by
    rw [hfun]
    exact hcomp.fderiv
  have hnorm1 : ‖fderiv ℝ (fun x : Pos => ‖x‖) y‖ = 1 := norm_fderiv_norm hdn
  have hg : ‖gradient (Y χ τ r) y‖ = |mxkAp χ τ r ‖y‖| := by
    unfold gradient
    rw [LinearIsometryEquiv.norm_map, hder, norm_smul, hnorm1, mul_one, Real.norm_eq_abs]
  rw [hg, mxk_inv_sq_eq hs]
  calc |mxkAp χ τ r ‖y‖| ≤ (4 * M + 1) / ‖y‖ ^ 2 := mxk_mxkAp_bound hχ hM0 hbd hτ hr hs
    _ = (4 * M + 1) * (1 / ‖y‖ ^ 2) := by ring

end RieszChaos.ProofsB.Mxw
