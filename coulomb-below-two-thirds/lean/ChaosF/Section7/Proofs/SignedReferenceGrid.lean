module

public import ChaosF.Gen.DensBasicF
public import ChaosF.Section7.Proofs.SignedTubeGrid
public import RepulsiveChaos.Restart.Shell.Taylor.FlowLip

@[expose] public section
namespace ChaosF.S7
open Set

/-- A phase grid for the actual short Vlasov flights. The dependence of
the enlargement on the flow is a fixed factor, not an additional
inverse power of the small radii. -/
theorem signed_reference_tube_grid {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {a h δ X V : ℝ}
    (ha : a ∈ paddedWindow T pad) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hcov : Icc a (a+h) ⊆ paddedWindow T pad)
    (hδ : 0 < δ) (z : Phase) (hX : ‖z.1‖ ≤ X) (hV : ‖z.2‖ ≤ V) :
    let M := Real.exp (1+C)
    ∃ g ∈ signedPhaseGrid δ X V, ∀ y u : ℝ,
      {w | ∃ t∈Icc a (a+h), ‖(φ t a z).1-(φ t a w).1‖ ≤ y ∧ ‖(φ t a z).2-(φ t a w).2‖ ≤ u} ⊆
      {w | ∃ t∈Icc a (a+h), ‖(φ t a g).1-(φ t a w).1‖ ≤ y+M*δ ∧ ‖(φ t a g).2-(φ t a w).2‖ ≤ u+M*δ} := by
  apply signed_tube_discretize δ X V (Real.exp (1+C)) hδ (Real.exp_pos _).le
    (fun t z => φ t a z) (Icc a (a+h)) _ z hX hV
  intro t ht z w
  have hLag : t-a ∈ Icc (0:ℝ) h := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have he := dns_shell_flow_lip hf hφ ha hcov hh₀ z w (t-a) hLag
  rw [show a+(t-a)=t by ring] at he
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  have hC : 0 ≤ 1+C := by linarith [hf.C_pos]
  simpa using mul_le_mul_of_nonneg_left (hLag.2.trans hh₁) hC

end ChaosF.S7
