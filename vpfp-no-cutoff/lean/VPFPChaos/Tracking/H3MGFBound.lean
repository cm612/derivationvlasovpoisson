module

public import VPFPChaos.Tracking.H3InitialMGFMain
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block H3: the single-particle exponential-moment hypothesis from moments

`H3InitialMGFMain.trkH3_initial_alpha_q4_of_mgf` proves the H3 initial bound at
`α = ± a²` under the single-particle exponential-moment hypothesis
`∫ exp (α (u 0 - m_t)) f_in ≤ exp (C α² / a)`.  This file discharges that hypothesis
from the three centred moment estimates used in the paper (TeX lines 308--311):
the centred mean vanishes, the second moment is at most `L2`, and the first moment
is uniformly controlled.  The remaining analytic input is precisely the identity
`∫ (u 0 - m_t) f_in = 0` and the second-moment bound, i.e. the backward estimate
of block A4.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Elementary exponential bound: for `|t| ≤ K` with `K ≥ 0`,
`exp t ≤ 1 + t + t² exp K`. -/
lemma trkH3_exp_le_one_add_add_sq_mul_exp {t K : ℝ} (hK : 0 ≤ K) (ht : |t| ≤ K) :
    Real.exp t ≤ 1 + t + t ^ 2 * Real.exp K := by
  have hExpK : (1 : ℝ) ≤ Real.exp K := by
    have h := Real.add_one_le_exp K
    linarith
  let g : ℝ → ℝ := fun x => 1 + x + x ^ 2 * Real.exp K - Real.exp x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (1 + 2 * x * Real.exp K - Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      have h := (hasDerivAt_const (x := x) (1 : ℝ)).add (hasDerivAt_id' (x := x))
      have hfeq : (fun y : ℝ => 1 + y) = ((fun _ => (1 : ℝ)) + fun y : ℝ => y) := by
        funext y
        simp
      rw [hfeq]
      exact h.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 * Real.exp K) (2 * x * Real.exp K) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact hsq.mul_const (Real.exp K)
    have h3 := h1.add h2
    have h4 : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    exact h3.sub h4
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  -- On `[0, K]` the derivative is nonnegative.
  have hmono : MonotoneOn g (Icc (0 : ℝ) K) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) K) hg_cont.continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) K := interior_subset hx
    obtain ⟨hx0, hxK⟩ := hxI
    have hsec : Real.exp x - 1 ≤ x * Real.exp K := by
      let h : ℝ → ℝ := fun y => Real.exp y - (1 + y * Real.exp K)
      have hh_deriv : ∀ y : ℝ, HasDerivAt h (Real.exp y - Real.exp K) y := by
        intro y
        have h1 : HasDerivAt (fun z : ℝ => Real.exp z) (Real.exp y) y := Real.hasDerivAt_exp y
        have h2 : HasDerivAt (fun z : ℝ => 1 + z * Real.exp K) (Real.exp K) y := by
          have hlin0 := (hasDerivAt_id' (x := y)).mul_const (Real.exp K)
          have hlin : HasDerivAt (fun z : ℝ => z * Real.exp K) (Real.exp K) y := by
            exact hlin0.congr_deriv (by ring)
          have h := (hasDerivAt_const (x := y) (1 : ℝ)).add hlin
          have hfeq : (fun z : ℝ => 1 + z * Real.exp K) =
              ((fun _ => (1 : ℝ)) + fun z : ℝ => z * Real.exp K) := by
            funext z
            simp
          rw [hfeq]
          exact h.congr_deriv (by ring)
        exact h1.sub h2
      have hh_cont : Continuous h := by unfold h; fun_prop
      have hanti : AntitoneOn h (Icc (0 : ℝ) K) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) K) hh_cont.continuousOn
          (fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        have hyI : y ∈ Icc (0 : ℝ) K := interior_subset hy
        obtain ⟨hy0, hyK⟩ := hyI
        have hexp_le : Real.exp y ≤ Real.exp K := Real.exp_le_exp.mpr hyK
        have hder := (hh_deriv y).deriv
        rw [hder]
        linarith [hh_deriv y]
      have hxle : h x ≤ h 0 := hanti ⟨le_rfl, hK⟩ ⟨hx0, hxK⟩ hx0
      have hh0 : h 0 = 0 := by simp [h]
      linarith
    have hderiv_nn : 0 ≤ 1 + 2 * x * Real.exp K - Real.exp x := by
      have hxK_nn : 0 ≤ x * Real.exp K := mul_nonneg hx0 (by linarith)
      linarith [hsec]
    rw [(hg_deriv x).deriv]
    exact hderiv_nn
  -- On `[-K, 0]` the derivative is nonpositive.
  have hanti : AntitoneOn g (Icc (-K) (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-K) (0 : ℝ)) hg_cont.continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxI : x ∈ Icc (-K) (0 : ℝ) := interior_subset hx
    obtain ⟨hxK, hx0⟩ := hxI
    have hexp_ge : 1 + x ≤ Real.exp x := by
      have h := Real.add_one_le_exp x
      linarith
    have h2 : (0 : ℝ) ≤ 2 * Real.exp K - 1 := by nlinarith
    have hxmul : x * (2 * Real.exp K - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx0 h2
    rw [(hg_deriv x).deriv]
    have hle : 1 + 2 * x * Real.exp K - Real.exp x ≤
        x * (2 * Real.exp K - 1) := by linarith [hexp_ge]
    linarith [hxmul, hle]
  have hg0 : g 0 = 0 := by simp [g]
  have hgoal : 0 ≤ g t := by
    rcases le_total 0 t with ht0 | ht0
    · have htmem : t ∈ Icc (0 : ℝ) K := ⟨ht0, (abs_le.mp ht).2⟩
      have := hmono ⟨le_rfl, hK⟩ htmem ht0
      simp only [hg0] at this
      exact this
    · have htmem : t ∈ Icc (-K) (0 : ℝ) := ⟨(abs_le.mp ht).1, ht0⟩
      have := hanti htmem ⟨by linarith, le_rfl⟩ ht0
      simp only [hg0] at this
      exact this
  unfold g at hgoal
  linarith

/-- From a vanishing centred mean, a second-moment bound `C`, and a uniform bound
`|α X| ≤ K`, the exponential moment of `α X` against a probability density `f` is at
most `exp (exp K * C * α²)`. -/
theorem trkH3_mgf_of_moments {α K C : ℝ} {f X : Phase → ℝ}
    (hf_intble : Integrable f volume) (hf_nn : ∀ z, 0 ≤ f z)
    (hmass : ∫⁻ z, ENNReal.ofReal (f z) = 1)
    (hX_int : Integrable (fun z => X z * f z) volume)
    (hX2_int : Integrable (fun z => (X z) ^ 2 * f z) volume)
    (hmean : ∫ z, X z * f z = 0)
    (hL2 : ∫ z, (X z) ^ 2 * f z ≤ C)
    (hK : 0 ≤ K) (hKα : 0 ≤ Real.exp K * C * α ^ 2)
    (hsup : ∀ z, |α * X z| ≤ K) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (α * X z)) * ENNReal.ofReal (f z) ∂volume
      ≤ ENNReal.ofReal (Real.exp (Real.exp K * C * α ^ 2)) := by
  classical
  have hf_int : ∫ z, f z = 1 := by
    have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_intble
      (ae_of_all _ hf_nn)
    rw [hmass] at hEq
    exact ENNReal.ofReal_eq_one.mp hEq
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (Real.exp (α * X z)) * ENNReal.ofReal (f z) ≤
        ENNReal.ofReal ((1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z) := by
    intro z
    have hExp := trkH3_exp_le_one_add_add_sq_mul_exp hK (hsup z)
    have hmul : Real.exp (α * X z) * f z ≤
        (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z :=
      mul_le_mul_of_nonneg_right hExp (hf_nn z)
    calc ENNReal.ofReal (Real.exp (α * X z)) * ENNReal.ofReal (f z)
        = ENNReal.ofReal (Real.exp (α * X z) * f z) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal ((1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z) :=
          ENNReal.ofReal_le_ofReal hmul
  have hdom_int : Integrable
      (fun z : Phase => (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z) volume := by
    have h1 : Integrable (fun z : Phase => (1 : ℝ) * f z) volume := by simpa using hf_intble
    have h2 : Integrable (fun z : Phase => (α * X z) * f z) volume := by
      have h := hX_int.const_mul α
      refine h.congr (ae_of_all _ fun z => ?_)
      ring
    have h3 : Integrable (fun z : Phase => ((α * X z) ^ 2 * Real.exp K) * f z) volume := by
      have := hX2_int.const_mul (α ^ 2 * Real.exp K)
      refine this.congr (ae_of_all _ fun z => ?_)
      ring
    have hsum := (h1.add h2).add h3
    refine hsum.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    ring
  have hdom_nn : ∀ z : Phase,
      0 ≤ (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z := by
    intro z
    have hExp := trkH3_exp_le_one_add_add_sq_mul_exp hK (hsup z)
    exact mul_nonneg (le_trans (Real.exp_pos _).le hExp) (hf_nn z)
  have hdom_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdom_int
    (ae_of_all _ hdom_nn)
  have hIntegral : ∫ z : Phase,
      (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z =
      1 + (α ^ 2 * Real.exp K) * ∫ z : Phase, (X z) ^ 2 * f z := by
    have hsumInt : ∫ z : Phase,
        (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z =
        ∫ z : Phase, (f z + α * (X z * f z) + (α ^ 2 * Real.exp K) * ((X z) ^ 2 * f z)) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      ring
    rw [hsumInt]
    have hInt1 : Integrable (fun z : Phase => f z + α * (X z * f z)) volume := by
      have h := hf_intble.add (hX_int.const_mul α)
      refine h.congr (ae_of_all _ fun z => ?_)
      simp only [Pi.add_apply]
    have hInt2 : Integrable
        (fun z : Phase => (α ^ 2 * Real.exp K) * ((X z) ^ 2 * f z)) volume :=
      hX2_int.const_mul (α ^ 2 * Real.exp K)
    have hsplit1 : ∫ z : Phase,
        (f z + α * (X z * f z) + (α ^ 2 * Real.exp K) * ((X z) ^ 2 * f z)) =
        (∫ z : Phase, (f z + α * (X z * f z))) +
          ∫ z : Phase, (α ^ 2 * Real.exp K) * ((X z) ^ 2 * f z) := by
      simpa only [Pi.add_apply] using integral_add hInt1 hInt2
    rw [hsplit1]
    have hsplit2 : ∫ z : Phase, (f z + α * (X z * f z)) =
        (∫ z : Phase, f z) + ∫ z : Phase, α * (X z * f z) := by
      simpa only [Pi.add_apply] using integral_add hf_intble (hX_int.const_mul α)
    rw [hsplit2]
    rw [integral_const_mul, integral_const_mul, hmean, hf_int]
    ring
  have hbound : ∫ z : Phase,
      (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z ≤
      1 + (α ^ 2 * Real.exp K) * C := by
    rw [hIntegral]
    have hcoef : 0 ≤ α ^ 2 * Real.exp K := by positivity
    have := mul_le_mul_of_nonneg_left hL2 hcoef
    linarith
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (α * X z)) * ENNReal.ofReal (f z) ∂volume
      ≤ ∫⁻ z, ENNReal.ofReal
          ((1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z) ∂volume :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ z, (1 + α * X z + (α * X z) ^ 2 * Real.exp K) * f z) :=
        hdom_eq.symm
    _ ≤ ENNReal.ofReal (1 + (α ^ 2 * Real.exp K) * C) :=
        ENNReal.ofReal_le_ofReal hbound
    _ ≤ ENNReal.ofReal (Real.exp (Real.exp K * C * α ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hx : 0 ≤ Real.exp K * C * α ^ 2 := hKα
        have h1 : 1 + (α ^ 2 * Real.exp K) * C = 1 + Real.exp K * C * α ^ 2 := by ring
        rw [h1]
        linarith [Real.add_one_le_exp (Real.exp K * C * α ^ 2)]

end VPFPChaos.Tracking.H3
