module

public import RieszChaos.ProofsB.M3.SpatialScaleShell
public import RieszChaos.ProofsB.M3.FlowPosition

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- Fixed-time spatial and mixed jets of a Vlasov-transported shell. -/
theorem mthree_spatial_flow_shell {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r h s u : ℝ, 0 < r → r ≤ h → h ≤ 1 →
      s ∈ Icc (0 : ℝ) T → u ∈ Icc (0 : ℝ) h → ∀ x y : Phase,
      let p := fun z => shellSymmetrisedKernel α χ r f (s + u) (Φ (s + u) s z) (Φ (s + u) s y)
      let g := fun v : Pos => fderiv ℝ (fun a : Pos => p (a, v)) x.1
      ContDiff ℝ 3 p ∧
      ‖p x‖ ≤ r * mthree_spatial_bound α B r Φ s x y u ∧
      ‖g x.2‖ ≤ mthree_spatial_bound α B r Φ s x y u ∧
      ‖fderiv ℝ g x.2‖ ≤ (2 * (h / r)) * mthree_spatial_bound α B r Φ s x y u := by
  obtain ⟨hc, C, hC, hjet⟩ := mthree_flow_jets hα hf hΦ
  exact mthree_spatial_flow_shell_of_jets hf hχ hC
    (fun s hs u hu => (hc s hs u hu).of_le (by norm_num))
    (fun s hs u hu k hk₁ hk₃ z => (hjet s hs u hu k hk₁ hk₃ z.1 z.2).1)
    (fun s hs u hu k hk₁ hk₃ x v => (hjet s hs u hu k hk₁ hk₃ x v).2)

end RieszChaos.ProofsB
