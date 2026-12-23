import VPFPChaos.Limit.Dual
import VPFPChaos.Setting.Limit
/-! Statement added for the dual Duhamel formula (LIMIT, section 7). -/
open VPFPChaos CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
namespace VPFPChaos

/-- The backward free equation for a test function, with everything needed to insert `P_{t-s} φ` in the weak form. -/
theorem Pfree_backward_full (I : Interaction) {φ : Phase → ℝ} (hφ : IsPhaseTest I.geom φ) :
    (∀ τ > 0, ∀ z : Phase, HasDerivAt (fun s => Pfree I.σ s φ z) (pdeOp I (fun _ => 0) (Pfree I.σ τ φ) z) τ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ContDiff ℝ (⊤ : ℕ∞) (Pfree I.σ τ φ) ∧ IsPeriodicPhase I.geom (Pfree I.σ τ φ)) ∧
    (∃ C c : ℝ, 0 < c ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |Pfree I.σ τ φ z| + ‖gradient (fun x => Pfree I.σ τ φ (x, z.2)) z.1‖ + ‖gradient (fun v => Pfree I.σ τ φ (z.1, v)) z.2‖
        + |Laplacian.laplacian (fun v => Pfree I.σ τ φ (z.1, v)) z.2| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2)) ∧
    ContinuousOn (fun p : ℝ × Phase => Pfree I.σ p.1 φ p.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => gradient (fun x => Pfree I.σ p.1 φ (x, p.2.2)) p.2.1) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => gradient (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Phase => Laplacian.laplacian (fun v => Pfree I.σ p.1 φ (p.2.1, v)) p.2.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by sorry

end VPFPChaos
