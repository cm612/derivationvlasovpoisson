module

public import RieszChaos.ProofsB.ZeroSub.Zsp6B2

/-! # zsp_6, part B3: integrability of the products `P(z,·) · ℓ(·,z')` against the phase measure -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Integrability from a finite nonnegative lower integral. -/
theorem zsp6_integrable_nonneg {μ : Measure Phase} {φ : Phase → ℝ} (hm : Measurable φ)
    (hnn : ∀ u, 0 ≤ φ u) (h : ∫⁻ u, ENNReal.ofReal (φ u) ∂μ < ⊤) : Integrable φ μ :=
  ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 h⟩

/-- Exponent arithmetic for the power weights (also at zeros of the density). -/
theorem zsp6_rpow_neg_add {x a b : ℝ} (hx : 0 ≤ x) (ha : a + b ≠ 0) :
    x ^ (-a) * x ^ (-b) = x ^ (-(a + b)) := by
  rw [← Real.rpow_add' hx (by intro h; apply ha; linarith)]
  congr 1
  ring

/-- The Riesz kernel has the same norm at `a - b` and `b - a`. -/
theorem zsp6_norm_rieszKernel_sub_comm {α : ℝ} (a b : Pos) :
    ‖rieszKernel α (a - b)‖ = ‖rieszKernel α (b - a)‖ := by
  by_cases h : a - b = 0
  · have h2 : b - a = 0 := by rw [sub_eq_zero] at h ⊢; exact h.symm
    simp [rieszKernel, h, h2]
  · have h2 : b - a ≠ 0 := by
      intro h3; apply h; rw [sub_eq_zero] at h3 ⊢; exact h3.symm
    rw [norm_rieszKernel α h, norm_rieszKernel α h2, norm_sub_rev]

/-- Integrability of `P(·) ℓ(·)` for a power-bounded kernel `P` and a linear kernel `ℓ` whose
bound is a power weight times the Riesz kernel plus a constant. The exponent of the weight is
`2l + λ`, and the lower integrals are finite by the weight bound of `ZspBasic`. -/
theorem zsp6_integrable_pair {α l lam : ℝ} {μ : Measure Phase} {g : Phase → ℝ}
    (hl : 0 < l) (hlam : 0 < lam)
    (hgm : Measurable g) (hgnn : ∀ z, 0 ≤ g z)
    (hw1 : ∫⁻ w, ENNReal.ofReal (g w ^ (-(2 * l + lam))) ∂μ < ⊤)
    (hwK : ∀ x : Pos, ∫⁻ w, ENNReal.ofReal (g w ^ (-(2 * l + lam))) *
      ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂μ < ⊤)
    (Pz lin : Phase → ℝ) {C0 Cs Ce : ℝ} (hC0 : 0 ≤ C0) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hPzm : Measurable Pz) (hlinm : Measurable lin)
    (hPz : ∀ u, |Pz u| ≤ C0 * g u ^ (-(2 * l)))
    (z' : Phase)
    (hlin : ∀ u, ‖lin u‖ ≤ Cs * g u ^ (-lam) * (‖rieszKernel α (z'.1 - u.1)‖ + Ce)) :
    Integrable (fun u => Pz u * lin u) μ := by
  have hp0 : 2 * l + lam ≠ 0 := by intro h; linarith
  set φ1 : Phase → ℝ := fun u => g u ^ (-(2 * l + lam)) * ‖rieszKernel α (z'.1 - u.1)‖ with hφ1
  set φ2 : Phase → ℝ := fun u => g u ^ (-(2 * l + lam)) with hφ2
  have hKm : Measurable (fun u : Phase => ‖rieszKernel α (z'.1 - u.1)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  have hgp : Measurable (fun u : Phase => g u ^ (-(2 * l + lam))) := hgm.pow_const _
  have hφ1m : Measurable φ1 := hgp.mul hKm
  have hφ2m : Measurable φ2 := hgp
  have hφ1nn : ∀ u, 0 ≤ φ1 u := fun u => mul_nonneg (Real.rpow_nonneg (hgnn u) _) (norm_nonneg _)
  have hφ2nn : ∀ u, 0 ≤ φ2 u := fun u => Real.rpow_nonneg (hgnn u) _
  have hI1 : Integrable φ1 μ := by
    refine zsp6_integrable_nonneg hφ1m hφ1nn ?_
    calc ∫⁻ u, ENNReal.ofReal (φ1 u) ∂μ
        = ∫⁻ u, ENNReal.ofReal (g u ^ (-(2 * l + lam))) *
            ENNReal.ofReal ‖rieszKernel α (z'.1 - u.1)‖ ∂μ :=
          lintegral_congr fun u => ENNReal.ofReal_mul (Real.rpow_nonneg (hgnn u) _)
      _ < ⊤ := hwK z'.1
  have hI2 : Integrable φ2 μ :=
    zsp6_integrable_nonneg hφ2m hφ2nn hw1
  have hdom : Integrable (fun u => C0 * Cs * (φ1 u + Ce * φ2 u)) μ :=
    ((hI1.add (hI2.const_mul Ce)).const_mul (C0 * Cs))
  refine hdom.mono' (hPzm.mul hlinm).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  have key : g u ^ (-(2 * l)) * g u ^ (-lam) = g u ^ (-(2 * l + lam)) :=
    zsp6_rpow_neg_add (hgnn u) (by
      intro h; apply hp0; linarith [show (2 * l + lam) = 2 * l + lam from rfl])
  have hA : 0 ≤ g u ^ (-(2 * l)) := Real.rpow_nonneg (hgnn u) _
  have hB : 0 ≤ g u ^ (-lam) := Real.rpow_nonneg (hgnn u) _
  calc ‖Pz u * lin u‖ = |Pz u| * ‖lin u‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ (C0 * g u ^ (-(2 * l))) * (Cs * g u ^ (-lam) * (‖rieszKernel α (z'.1 - u.1)‖ + Ce)) :=
        mul_le_mul (hPz u) (hlin u) (norm_nonneg _) (mul_nonneg hC0 hA)
    _ = C0 * Cs * (φ1 u + Ce * φ2 u) := by
        rw [show C0 * g u ^ (-(2 * l)) * (Cs * g u ^ (-lam) * (‖rieszKernel α (z'.1 - u.1)‖ + Ce))
            = C0 * Cs * ((g u ^ (-(2 * l)) * g u ^ (-lam)) * ‖rieszKernel α (z'.1 - u.1)‖
              + Ce * (g u ^ (-(2 * l)) * g u ^ (-lam))) by ring, key]

end RieszChaos.ProofsB
