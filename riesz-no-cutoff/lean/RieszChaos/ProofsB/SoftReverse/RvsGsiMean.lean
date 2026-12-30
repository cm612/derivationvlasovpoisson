module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiInt
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

lemma rvsHS_nonneg {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) : 0 ≤ rvsHS h := by
  unfold rvsHS
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Mean bound: `|E V_A − 1| ≤ A⁻¹ exp(50 B)` when `‖h‖²_HS ≤ B`. -/
theorem rvs_gsi_mean {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) (B : ℝ) (hB : rvsHS h ≤ B)
    (A : ℝ) (hA : 1 ≤ A) :
    |∫ y, rvsVh h A y ∂(stdGaussian (RvsV m)) - 1| ≤ A⁻¹ * rexp (50 * B) := by
  obtain ⟨b, lam, hb, -⟩ := rvs_spec h hh
  have hlam8 : ∀ i, |lam i| ≤ 1 / 8 := by
    intro i
    have h1 := hop (b i)
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    simp only [hb i, norm_smul, hbi, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have hlam5 : ∀ i, |lam i| ≤ 1 / 5 := fun i => (hlam8 i).trans (by norm_num)
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam8 i)).1]
  have hHint : Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y))
      (stdGaussian (RvsV m)) := by
    have := rvs_integrable_H h hh b lam hb hlam5 1 le_rfl (by norm_num)
    simpa only [pow_one] using this
  have hH2 : Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y) ^ 2)
      (stdGaussian (RvsV m)) := rvs_integrable_H h hh b lam hb hlam5 2 (by norm_num) (by norm_num)
  have hH4 : Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y) ^ 4)
      (stdGaussian (RvsV m)) := rvs_integrable_H h hh b lam hb hlam5 4 (by norm_num) le_rfl
  have hV : Integrable (fun y : RvsV m => rvsVh h A y) (stdGaussian (RvsV m)) :=
    rvs_integrable_of_cont_bdd _ (rvsVh_continuous h hA) (2 * A) (fun y => rvsVh_bound h hA y)
  have hmean1 : ∫ y, rexp (-rvsM h - rvsQuad h y) ∂(stdGaussian (RvsV m)) = 1 :=
    rvs_gauss_one h b lam hb hl
  have hrnn : ∀ y : RvsV m, 0 ≤ rexp (-rvsM h - rvsQuad h y) - rvsVh h A y :=
    fun y => (rvs_remainder_sq hA _).1
  have hrle : ∀ y : RvsV m, rexp (-rvsM h - rvsQuad h y) - rvsVh h A y
      ≤ A⁻¹ * rexp (-rvsM h - rvsQuad h y) ^ 2 :=
    fun y => (rvs_remainder_sq hA _).2
  have hr : Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y) - rvsVh h A y)
      (stdGaussian (RvsV m)) := hHint.sub hV
  have hR0 : 0 ≤ ∫ y, (rexp (-rvsM h - rvsQuad h y) - rvsVh h A y) ∂(stdGaussian (RvsV m)) :=
    integral_nonneg hrnn
  have hRle : ∫ y, (rexp (-rvsM h - rvsQuad h y) - rvsVh h A y) ∂(stdGaussian (RvsV m))
      ≤ A⁻¹ * ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 2 ∂(stdGaussian (RvsV m)) := by
    calc _ ≤ ∫ y, A⁻¹ * rexp (-rvsM h - rvsQuad h y) ^ 2 ∂(stdGaussian (RvsV m)) :=
          integral_mono hr (hH2.const_mul _) hrle
      _ = _ := integral_const_mul _ _
  -- pointwise `H² ≤ (1 + H⁴)/2`
  have hpt : ∀ y : RvsV m, rexp (-rvsM h - rvsQuad h y) ^ 2
      ≤ (1 + rexp (-rvsM h - rvsQuad h y) ^ 4) / 2 := fun y => by
    nlinarith [sq_nonneg (rexp (-rvsM h - rvsQuad h y) ^ 2 - 1)]
  have hH2le : ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 2 ∂(stdGaussian (RvsV m))
      ≤ (1 + ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 4 ∂(stdGaussian (RvsV m))) / 2 := by
    calc _ ≤ ∫ y, (1 + rexp (-rvsM h - rvsQuad h y) ^ 4) / 2 ∂(stdGaussian (RvsV m)) :=
          integral_mono hH2 (((integrable_const 1).add hH4).div_const 2) hpt
      _ = _ := by
          rw [integral_div, integral_add (integrable_const 1) hH4, integral_const]
          simp
  have hfour : ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 4 ∂(stdGaussian (RvsV m))
      ≤ rexp (25 * rvsHS h) := rvs_gauss_four h hh hop
  have hB0 : 0 ≤ B := (rvsHS_nonneg h).trans hB
  have hexpB : rexp (25 * rvsHS h) ≤ rexp (50 * B) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1le : 1 ≤ rexp (50 * B) := Real.one_le_exp (by linarith)
  have hH2bound : ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 2 ∂(stdGaussian (RvsV m))
      ≤ rexp (50 * B) := by
    have := hH2le.trans (show (1 + ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 4
        ∂(stdGaussian (RvsV m))) / 2 ≤ rexp (50 * B) by linarith)
    exact this
  have e : ∫ y, rvsVh h A y ∂(stdGaussian (RvsV m)) - 1
      = -(∫ y, (rexp (-rvsM h - rvsQuad h y) - rvsVh h A y) ∂(stdGaussian (RvsV m))) := by
    rw [integral_sub hHint hV, hmean1]
    ring
  rw [e, abs_neg, abs_of_nonneg hR0]
  calc _ ≤ A⁻¹ * ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 2 ∂(stdGaussian (RvsV m)) := hRle
    _ ≤ A⁻¹ * rexp (50 * B) :=
        mul_le_mul_of_nonneg_left hH2bound (by positivity)

end RieszChaos.ProofsB
