module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `main_core_work`, K3 (prefix `crw`): the sum of the pair counts at the scale `eps`.

From `TrjSmallStmt` (the small-scale pair counts, all `r` with `eps <= r <= 2 N^{-1/2}`) at `r = eps`: the sum over the
inner steps of `[0, te]` of the pair counts is `<= C N^2 eps^2`. The condition `eps <= 2 N^{-1/2}` holds since
`eps = N^{-beta}` with `beta >= 7/10`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- K3 (`crw_sum_steps`): the pair counts on the inner steps at the scale `eps`, in `Tested` form. -/
theorem crw_sum_steps (ζ : ℝ → ℝ) (T pad Cf cf a : ℝ) (hSmall : TrjSmallStmt ζ T pad Cf cf a) :
    ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te =>
        ∑ j ∈ Finset.range (nSteps (innerLen T N) te),
          (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) (E.ε N) : ℝ) ≤
          C * (N : ℝ) ^ 2 * (E.ε N) ^ 2 := by
  obtain ⟨C, hC, mt, N₀, hT⟩ := hSmall
  refine ⟨C, hC, mt, N₀, fun E hE hEζ hET N hN hN2 => ?_⟩
  obtain ⟨𝒯, G, hcard, hG, hQ⟩ := hT E hE hEζ hET N hN hN2
  refine ⟨𝒯, G, hcard, hG, fun te hte Z hZ hGZ => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hβ : 7 / 10 ≤ E.β := hE.beta.1
  have hεle : E.ε N ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : E.ε N = (N : ℝ) ^ (-E.β) := rfl
    have h2 : (N : ℝ) ^ (-E.β) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [h1]
    linarith
  exact hQ te hte Z hZ hGZ (E.ε N) le_rfl hεle

end ChaosF.Proofs
