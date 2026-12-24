import Mathlib
import RepulsiveChaos.Blocks.Impulse
open MeasureTheory ProbabilityTheory Set Metric
open RepulsiveChaos

/-- counterexample to mean_bias_bound with ℓ < 0 -/
example : ¬ (∀ {ε q CΔ CK ℓ : ℝ} (hε : 0 < ε) (Kε Δ : Pos → Pos) (ρ : Pos → ℝ)
    (hΔint : Integrable (fun u => ‖Δ u‖ * ‖u‖)) (hΔs : ∀ u, ε < ‖u‖ → Δ u = 0) (hΔodd : ∀ u, Δ (-u) = -Δ u)
    (hΔm : ∫ u, ‖Δ u‖ * ‖u‖ ≤ CΔ * ε ^ 2) (hρ : LipschitzWith (Real.toNNReal ℓ) ρ)
    (hKint : ∀ x, Integrable (fun u => ρ (x - u) • Kε u)) (hΔint' : ∀ x, Integrable (fun u => ρ (x - u) • Δ u))
    (hK : ∀ x, ‖∫ u, ρ (x - u) • Kε u‖ ≤ CK) (x : Pos),
    ‖(∫ u, ρ (x - u) • (Kε u + Δ u)) - (1 - q) • ∫ u, ρ (x - u) • Kε u‖ ≤ |q| * CK + CΔ * ε ^ 2 * ℓ) := by
  intro h
  have := @h 1 0 1 0 (-1) one_pos (fun _ => 0) (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp)
    (by simp) (by
      have : Real.toNNReal (-1) = 0 := by simp
      rw [this]; intro x y; simp) (by simp) (by simp) (by simp) 0
  simp at this
  norm_num at this
