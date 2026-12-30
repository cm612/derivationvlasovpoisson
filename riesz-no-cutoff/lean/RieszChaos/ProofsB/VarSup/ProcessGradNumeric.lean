module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Numerical bound for the shell gradient (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem varSup_grad_numeric {α r u A D K E F L I X : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (hk : 0 ≤ K) (he : 0 ≤ E) (hf : 0 ≤ F) (hl : 0 ≤ L)
    (hi : 0 ≤ I) (hx : 0 ≤ X) :
    ((D * (2 * X)) * (L * r ^ (-α) * I) + (A + A) * (K * r ^ (-1 - α) * I * (2 * u * X))) +
        ((D * (2 * X)) * (E * r ^ (3 - α)) + A * (F * r ^ (2 - α) * (2 * u * X))) ≤
      (2 * D * L + 4 * A * K + 2 * D * E + 2 * A * F) * (r + u) *
        (r ^ (-1 - α) * I + r ^ (2 - α)) * X := by
  have h₁ : r ^ (-α) = r * r ^ (-1 - α) := by
    rw [show -α = 1 + (-1 - α) by ring, Real.rpow_add hr, Real.rpow_one]
  have h₂ : r ^ (3 - α) = r * r ^ (2 - α) := by
    rw [show 3 - α = 1 + (2 - α) by ring, Real.rpow_add hr, Real.rpow_one]
  rw [h₁, h₂]
  apply sub_nonneg.mp
  have hgap :
      (2 * D * L + 4 * A * K + 2 * D * E + 2 * A * F) * (r + u) *
          (r ^ (-1 - α) * I + r ^ (2 - α)) * X -
        (((D * (2 * X)) * (L * (r * r ^ (-1 - α)) * I) +
          (A + A) * (K * r ^ (-1 - α) * I * (2 * u * X))) +
          ((D * (2 * X)) * (E * (r * r ^ (2 - α))) + A * (F * r ^ (2 - α) * (2 * u * X)))) =
      ((2 * D * L * u + 4 * A * K * r + (2 * D * E + 2 * A * F) * (r + u)) * r ^ (-1 - α) * I +
        ((2 * D * L + 4 * A * K) * (r + u) + 2 * D * E * u + 2 * A * F * r) * r ^ (2 - α)) * X := by
    ring
  rw [hgap]
  positivity

end RieszChaos.ProofsB
