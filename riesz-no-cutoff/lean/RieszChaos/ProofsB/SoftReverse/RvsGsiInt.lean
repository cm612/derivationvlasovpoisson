module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiLaw
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Integrability of `y ↦ H(a w + b y)^k` (with `H = exp(−rvsM h − rvsQuad h ·)`) for `1 ≤ k ≤ 4`,
`b² ≤ 1`, and an eigenbasis with `|λᵢ| ≤ 1/4`. -/
theorem rvs_gsi_integrable_pow {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 5)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (a bb : ℝ) (hbb : bb ^ 2 ≤ 1) (w : RvsV m) :
    Integrable (fun y : RvsV m => (rexp (-rvsM h - rvsQuad h (a • w + bb • y))) ^ k)
      (stdGaussian (RvsV m)) := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam i)).1]
  have hpos : ∀ i, 0 < 1 + lam i := fun i => by linarith [hl i]
  have hsym : ∀ x y, ⟪h x, y⟫ = ⟪x, h y⟫ := fun x y => hh x y
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk4' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hkb0 : (0 : ℝ) ≤ (k : ℝ) * bb ^ 2 := by positivity
  have hkb4 : (k : ℝ) * bb ^ 2 ≤ 4 := by nlinarith
  set T : RvsV m →L[ℝ] RvsV m := ((k : ℝ) * bb ^ 2) • h with hTdef
  have hT : ∀ i, T.toLinearMap (b i) = (((k : ℝ) * bb ^ 2) * lam i) • b i := by
    intro i
    simp [hTdef, hb, smul_smul]
  have hl' : ∀ i, -1 < ((k : ℝ) * bb ^ 2) * lam i := by
    intro i
    have h1 := (abs_le.mp (hlam i)).1
    have := mul_le_mul_of_nonneg_left h1 hkb0
    linarith
  set c : RvsV m := (-((k : ℝ) * a * bb)) • h w with hcdef
  have key := rvs_integrable_quad_core b T.toLinearMap (fun i => ((k : ℝ) * bb ^ 2) * lam i)
    hT hl' c
  have hfun : (fun y : RvsV m => (rexp (-rvsM h - rvsQuad h (a • w + bb • y))) ^ k)
      = fun y : RvsV m => (∏ i, (1 + lam i) ^ (1 / 2 : ℝ)) ^ k
          * rexp (-((k : ℝ) * a ^ 2 / 2) * ⟪w, h w⟫)
          * rexp (-(1 / 2) * ⟪y, T.toLinearMap y⟫ + ⟪c, y⟫) := by
    funext y
    rw [rvs_integrand_eq h b lam hb hpos (a • w + bb • y), mul_pow, ← Real.exp_natCast_mul]
    have hexp : rexp ((k : ℕ) * (-(1 / 2) * ⟪a • w + bb • y, h (a • w + bb • y)⟫))
        = rexp (-((k : ℝ) * a ^ 2 / 2) * ⟪w, h w⟫)
          * rexp (-(1 / 2) * ⟪y, T.toLinearMap y⟫ + ⟪c, y⟫) := by
      rw [← Real.exp_add]
      congr 1
      have e1 : ⟪w, h y⟫ = ⟪h w, y⟫ := (hsym w y).symm
      have e2 : ⟪y, h w⟫ = ⟪h w, y⟫ := real_inner_comm _ _
      rw [show T.toLinearMap y = ((k : ℝ) * bb ^ 2) • h y from rfl,
        show c = (-((k : ℝ) * a * bb)) • h w from rfl]
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [e1, e2]
      push_cast
      ring
    rw [hexp]
    ring
  rw [hfun]
  exact key.const_mul _

/-- `H^k` is integrable under the standard Gaussian (case `a = 0`, `b = 1`). -/
theorem rvs_integrable_H {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 5)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    Integrable (fun y : RvsV m => (rexp (-rvsM h - rvsQuad h y)) ^ k) (stdGaussian (RvsV m)) := by
  have := rvs_gsi_integrable_pow h hh b lam hb hlam k hk1 hk4 0 1 (by norm_num) 0
  simpa only [zero_smul, zero_add, one_smul] using this

/-- Jensen for the second moment on a probability space: `(∫ g)² ≤ ∫ g²`. -/
lemma rvs_jensen_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ with hc
  have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (g x - c) ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ - c ^ 2 := by
    have e : (fun x => (g x - c) ^ 2) = fun x => (g x ^ 2 - 2 * c * g x) + c ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => g x ^ 2 - 2 * c * g x) μ := hg2.sub (hg.const_mul (2 * c))
    rw [e, integral_add i1 (integrable_const _), integral_sub hg2 (hg.const_mul _),
      integral_const_mul, integral_const]
    simp [hc]
    ring
  nlinarith

end RieszChaos.ProofsB
