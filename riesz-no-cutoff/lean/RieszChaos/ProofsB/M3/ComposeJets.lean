module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace RieszChaos.ProofsB

open Function
open scoped Nat

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The two jet scales cancel under composition. Each inner jet supplies one
factor of `r`, while each argument of the outer derivative costs one such factor. -/
theorem mthree_norm_comp_jets {n : ℕ} {f : E → F} {g : F → G}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (q : E)
    {C B r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hfB : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f q‖ ≤ C * r * L ^ j)
    (hgB : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f q)‖ ≤ B * r ^ (-(j : ℝ))) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (g ∘ f) q‖ ≤ (n ! : ℝ) * (max 1 C) ^ n * B * L ^ k := by
  let a := max 1 C
  have ha : 1 ≤ a := le_max_left _ _
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hB : 0 ≤ B := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 0 g (f q))).trans (hgB 0 (Nat.zero_le _))
  let f₀ := fun x => r⁻¹ • f x
  let g₀ := fun y => g (r • y)
  have hf₀ : ContDiff ℝ n f₀ := (r⁻¹ • ContinuousLinearMap.id ℝ F).contDiff.comp hf
  have hg₀ : ContDiff ℝ n g₀ := hg.comp (r • ContinuousLinearMap.id ℝ F).contDiff
  have hscale (x : E) : r • f₀ x = f x := by
    simp [f₀, smul_smul, hr.ne']
  have hcomp : g₀ ∘ f₀ = g ∘ f := funext fun x => congrArg g (hscale x)
  intro k hk
  have hboundG (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j g₀ (f₀ q)‖ ≤ B := by
    have hjn := hj.trans hk
    change ‖iteratedFDeriv ℝ j (fun y => g (r • y)) (f₀ q)‖ ≤ B
    rw [iteratedFDeriv_comp_const_smul r (hg.of_le (by exact_mod_cast hjn))]
    change ‖r ^ j • iteratedFDeriv ℝ j g (r • f₀ q)‖ ≤ B
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.le _)]
    calc
      r ^ j * ‖iteratedFDeriv ℝ j g (f q)‖ ≤ r ^ j * (B * r ^ (-(j : ℝ))) :=
        mul_le_mul_of_nonneg_left (hgB j hjn) (pow_nonneg hr.le _)
      _ = B := by
        rw [Real.rpow_neg hr.le, Real.rpow_natCast, mul_left_comm,
          mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  have hboundF (j : ℕ) (hj₁ : 1 ≤ j) (hj : j ≤ k) :
      ‖iteratedFDeriv ℝ j f₀ q‖ ≤ (a * L) ^ j := by
    have hjn := hj.trans hk
    change ‖iteratedFDeriv ℝ j (fun x => r⁻¹ • f x) q‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast hjn)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      r⁻¹ * ‖iteratedFDeriv ℝ j f q‖ ≤ r⁻¹ * (C * r * L ^ j) :=
        mul_le_mul_of_nonneg_left (hfB j hj₁ hjn) (inv_nonneg.mpr hr.le)
      _ = C * L ^ j := by
        rw [← mul_assoc, mul_left_comm, inv_mul_cancel₀ hr.ne', mul_one]
      _ ≤ a ^ j * L ^ j := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL _)
        calc
          C ≤ a := le_max_right _ _
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ j := pow_le_pow_right₀ ha hj₁
      _ = (a * L) ^ j := (mul_pow _ _ _).symm
  rw [← hcomp]
  refine (norm_iteratedFDeriv_comp_le hg₀ hf₀ (by exact_mod_cast hk) q hboundG hboundF).trans ?_
  rw [mul_pow, show (k ! : ℝ) * B * (a ^ k * L ^ k) =
    (k ! : ℝ) * a ^ k * B * L ^ k by ring]
  gcongr

end RieszChaos.ProofsB
