module

public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S3Product.ForceAssembly

/-!
# The force defect in mean square (rev4 Remark 5, first claim)

Realises the first claim of Remark 5 (rev4 L755-761, R4.5.1; node A.S5.3): taking all labels in
`eq:force` and using the deterministic bound on the force on the exceptional set,
`E ∑_i |ΔF_i(t)|² ≲ 1/ε` for the interacting particles, `t ∈ [0, T]`.

Proof route (paper, made explicit): (i) `forceDefect_norm_le`: `|ΔF_i| ≤ ε⁻² + ‖E_t‖_∞` always
(`|K_ε| ≤ ε⁻²`); (ii) `eq:force` (A.S3.6, `force_sq_sum_le` with `I = Fin N`, the product-law
estimate for the sum of `|C_ik|²` with the exact normalisation `N/(N-1)` difference
absorbed in `C`) with parameter `A` large, transferred to `Z(t)` by A.S5.1
(`transfer_fixed_time_estimates`): off a set of probability `≤ e^{-(A-C)p} + C_D N^{-D}`
the sum is `≲ ε⁻¹`; (iii) on that set the sum is at most `N (ε⁻² + C)²`, a power of `N`,
killed by taking `A`, `D` large.
Differs from the paper: the expectation is a `lintegral` of `ENNReal.ofReal` (no integrability
claimed); the bound is for every `N ≥ 2` with enlarged constant (D6); the time `t` is any
`t ∈ [0, T]`, no integration in time.

Main declarations: `forceDefect_norm_le`, `E_forceDefect_sq_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Deterministic bound (R4.5.1, used on the exceptional set; A.S5.3): if `‖E_t‖ ≤ C` then
`|ΔF_i| ≤ ε⁻² + C`, `ε = N^{-51/100}`, since `|K_ε(x)| ≤ ε⁻²`. -/
theorem forceDefect_norm_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ} {t C : ℝ}
    (hE : ∀ x, ‖selfField ω f t x‖ ≤ C) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (i : Fin N) :
    ‖forceDefect ω f t Z i‖ ≤ ((shortCutoff N) ^ 2)⁻¹ + C := by
  have hε : 0 < shortCutoff N := shortCutoff_pos (by omega)
  have hω1 : |ω| = 1 := by rcases hω with rfl | rfl <;> simp
  have hK : ∀ x, ‖maxCutoffKernel ω (shortCutoff N) x‖ ≤ ((shortCutoff N) ^ 2)⁻¹ := fun x => by
    have hm : 0 < max ‖x‖ (shortCutoff N) := lt_of_lt_of_le hε (le_max_right _ _)
    unfold maxCutoffKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
    calc (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * ‖x‖
        ≤ (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * max ‖x‖ (shortCutoff N) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = ((max ‖x‖ (shortCutoff N)) ^ 2)⁻¹ := by field_simp
      _ ≤ ((shortCutoff N) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold forceDefect particleForce
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hE _))
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ((shortCutoff N) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => hK _)) (by positivity)
    _ = ((N : ℝ)⁻¹ * ((N - 1 : ℕ) : ℝ)) * ((shortCutoff N) ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ((shortCutoff N) ^ 2)⁻¹ := by
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [inv_mul_le_iff₀ hN0, mul_one]
        exact_mod_cast Nat.sub_le N 1
/-- **Remark 5, first claim** (rev4 L755-761; R4.5.1; A.S5.3): `E ∑_i |ΔF_i(t)|² ≲ 1/ε`.
The constant `C` depends only on `ω, T, c, M, B`; for all `N ≥ 2`, `t ∈ [0, T]`. -/
theorem E_forceDefect_sq_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            ∫⁻ Z₀, ENNReal.ofReal (∑ i, ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) ∂(initialLaw fin N) ≤
              ENNReal.ofReal (C * (shortCutoff N)⁻¹) := by
  sorry

end CoulombCutoff
