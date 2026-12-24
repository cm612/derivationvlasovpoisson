module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Set Classical

/-- (GB3-7) Real bootstrap (no first hit of `M`): `f` continuous on `[0,t]`, `M > 0`, `θ < 1`, `f 0 ≤ θ M`, and `f u ≤ M → f u ≤ θ M` on `[0,t]` imply `f u ≤ θ M` on `[0,t]`. -/
theorem real_bootstrap (f : ℝ → ℝ) (t M θ : ℝ) (hf : ContinuousOn f (Icc 0 t)) (hM : 0 < M) (hθ : θ < 1)
    (h0 : f 0 ≤ θ * M) (hstep : ∀ u ∈ Icc 0 t, f u ≤ M → f u ≤ θ * M) : ∀ u ∈ Icc 0 t, f u ≤ θ * M := by
  intro u₁ hu₁
  by_contra hcon
  have hgt : θ * M < f u₁ := not_le.1 hcon
  have hθM : θ * M < M := by
    have := mul_lt_mul_of_pos_right hθ hM
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (f u₁) ((θ * M + M) / 2) := ⟨_, rfl⟩
  have hc1 : θ * M < c := by
    rw [hc]; exact lt_min hgt (by linarith)
  have hc2 : c ≤ M := by
    rw [hc]; exact le_trans (min_le_right _ _) (by linarith)
  have hc3 : c ≤ f u₁ := by
    rw [hc]; exact min_le_left _ _
  have hcont : ContinuousOn f (Icc 0 u₁) :=
    hf.mono (Icc_subset_Icc le_rfl hu₁.2)
  have hmem : c ∈ Icc (f 0) (f u₁) := ⟨by linarith, hc3⟩
  obtain ⟨u₂, hu₂, hfu₂⟩ := intermediate_value_Icc hu₁.1 hcont hmem
  have hu₂t : u₂ ∈ Icc 0 t := ⟨hu₂.1, le_trans hu₂.2 hu₁.2⟩
  have hstep' := hstep u₂ hu₂t (by rw [hfu₂]; exact hc2)
  rw [hfu₂] at hstep'
  linarith

end RepulsiveChaos.BlockTestSplit
