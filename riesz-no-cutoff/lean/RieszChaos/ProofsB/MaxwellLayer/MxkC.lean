module

public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.MaxwellLayer.MxkK2
public import RieszChaos.ProofsB.MaxwellLayer.MxkC1

/-! # Step C: the kernel `⟪c(x) - c(x'), K(x - x')⟫` has uniformly bounded pair averages -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The position-level kernel `⟪c(x) - c(x'), K(x - x')⟫` on phase space. -/
noncomputable def mxkKerC (c : Pos → Pos) (z w : Phase) : ℝ :=
  ⟪c z.1 - c w.1, rieszKernel 2 (z.1 - w.1)⟫_ℝ

lemma mxkKerC_eq (c : Pos → Pos) :
    ker (fun z : Phase => c (position z)) (rieszKernel 2) = mxkKerC c := rfl

lemma mxkKerC_symm (c : Pos → Pos) : IsPointwiseSymmetricKernel (mxkKerC c) := by
  intro x y
  unfold mxkKerC
  have e1 : c y.1 - c x.1 = -(c x.1 - c y.1) := (neg_sub _ _).symm
  have e2 : y.1 - x.1 = -(x.1 - y.1) := (neg_sub _ _).symm
  rw [e1, e2, rieszKernel_neg, inner_neg_neg]

lemma mxkKerC_measurable {c : Pos → Pos} (hc : Continuous c) :
    Measurable (Function.uncurry (mxkKerC c)) := by
  have hG : Measurable (fun p : Phase × Phase => c p.1.1 - c p.2.1) :=
    (hc.measurable.comp (measurable_fst.comp measurable_fst)).sub
      (hc.measurable.comp (measurable_fst.comp measurable_snd))
  have hR : Measurable (fun p : Phase × Phase => rieszKernel 2 (p.1.1 - p.2.1)) :=
    (RieszChaos.Geometry.measurable_rieszKernel_geometry 2).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  exact hG.inner hR

/-- The pointwise square bound in `ENNReal` form. -/
lemma mxkKerC_sq_le_ennreal {c : Pos → Pos} (hc : ContDiff ℝ 1 c) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x : Pos, ‖c x‖ + ‖fderiv ℝ c x‖ ≤ C * (1 + ‖x‖) ^ k) (z w : Phase) :
    ENNReal.ofReal (mxkKerC c z w ^ 2) ≤ ENNReal.ofReal (C ^ 2) *
      (ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) *
        (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))) := by
  have h1 := mxk_kernel_sq_le hc hC hbd z.1 w.1
  have hw : (1 + ‖z.1‖ + ‖w.1‖) ^ (2 * k) ≤ (1 + ‖z.1‖) ^ (2 * k) * (1 + ‖w.1‖) ^ (2 * k) := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [norm_nonneg z.1, norm_nonneg w.1, mul_nonneg (norm_nonneg z.1) (norm_nonneg w.1)]
  have hreal : mxkKerC c z w ^ 2 ≤ C ^ 2 * ((1 + ‖z.1‖) ^ (2 * k) *
      ((1 + ‖w.1‖) ^ (2 * k) * ‖z.1 - w.1‖ ^ (-(2 : ℝ)))) := by
    unfold mxkKerC
    calc _ ≤ C ^ 2 * (1 + ‖z.1‖ + ‖w.1‖) ^ (2 * k) * ‖z.1 - w.1‖ ^ (-(2 : ℝ)) := h1
      _ ≤ C ^ 2 * ((1 + ‖z.1‖) ^ (2 * k) * (1 + ‖w.1‖) ^ (2 * k)) * ‖z.1 - w.1‖ ^ (-(2 : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hpos : (0 : ℝ) ≤ C ^ 2 := by positivity
  calc ENNReal.ofReal (mxkKerC c z w ^ 2)
      ≤ ENNReal.ofReal (C ^ 2 * ((1 + ‖z.1‖) ^ (2 * k) *
          ((1 + ‖w.1‖) ^ (2 * k) * ‖z.1 - w.1‖ ^ (-(2 : ℝ))))) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (C ^ 2) * (ENNReal.ofReal ((1 + ‖z.1‖) ^ (2 * k)) *
        (ENNReal.ofReal ((1 + ‖w.1‖) ^ (2 * k)) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))) := by
        rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]

end RieszChaos.ProofsB.Mxw
