module

public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: a cell test restarted from the recipient is hit by a partner (prefix `dph_`)

`dph_hit`: the test whose path is the reference path of the recipient `j` (through the mark `z`, restarted at the
beginning of a cell), with width `B` and speed `U`, is hit by the mark `zi` of a partner `i` at a time `u` of the cell,
when the actual positions of `i` and `j` at time `u` are within `e₁ + R + e₃` and their velocities within `e₂ + V + e₄`
of the reference positions. The inputs are the restart bounds (`rr_restart` for `j`, `rh_shift` and `rb_Hyp` for `i`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- The restarted test `u ↦ ref φ t₀ u z` on the cell `[start, start + len]`. -/
noncomputable def dphTest (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (z : Phase) (start len B U : ℝ) : VisitTest :=
  ⟨fun v => ref φ t₀ v z, start, len, B, U⟩

lemma dph_norm_chain {a b c d : Pos} :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - d‖ + ‖d - c‖ := by
  have e : a - c = (a - b) + (b - d) + (d - c) := by abel
  rw [e]
  have h1 := norm_add_le (a - b + (b - d)) (d - c)
  have h2 := norm_add_le (a - b) (b - d)
  linarith

/-- **Hit of a restarted test by a partner** (`dph_hit`). -/
theorem dph_hit (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ) (z zi γj γi : Phase) (u start len B U e₁ e₂ e₃ e₄ R V : ℝ)
    (hu : u ∈ Icc start (start + len))
    (hj1 : ‖γj.1 - (ref φ t₀ u z).1‖ ≤ e₁) (hj2 : ‖γj.2 - (ref φ t₀ u z).2‖ ≤ e₂)
    (hi1 : ‖γi.1 - (ref φ t₀ u zi).1‖ ≤ e₃) (hi2 : ‖γi.2 - (ref φ t₀ u zi).2‖ ≤ e₄)
    (hr : ‖γi.1 - γj.1‖ ≤ R) (hv : ‖γi.2 - γj.2‖ ≤ V)
    (hB : e₁ + R + e₃ ≤ B) (hK : e₂ + V + e₄ ≤ K * U) :
    (dphTest φ t₀ z start len B U).Hit φ t₀ K u zi := by
  refine ⟨hu, ?_, ?_⟩
  · -- position: the chain `ref z → γj → γi → ref zi`
    have h1 := dph_norm_chain (a := (ref φ t₀ u z).1) (b := γj.1) (d := γi.1) (c := (ref φ t₀ u zi).1)
    have h2 : ‖(ref φ t₀ u z).1 - γj.1‖ ≤ e₁ := by rw [norm_sub_rev]; exact hj1
    have h3 : ‖γj.1 - γi.1‖ ≤ R := by rw [norm_sub_rev]; exact hr
    have h4 : ‖γi.1 - (ref φ t₀ u zi).1‖ ≤ e₃ := hi1
    show ‖(ref φ t₀ u z).1 - (ref φ t₀ u zi).1‖ ≤ B
    linarith
  · have h1 := dph_norm_chain (a := (ref φ t₀ u z).2) (b := γj.2) (d := γi.2) (c := (ref φ t₀ u zi).2)
    have h2 : ‖(ref φ t₀ u z).2 - γj.2‖ ≤ e₂ := by rw [norm_sub_rev]; exact hj2
    have h3 : ‖γj.2 - γi.2‖ ≤ V := by rw [norm_sub_rev]; exact hv
    have h4 : ‖γi.2 - (ref φ t₀ u zi).2‖ ≤ e₄ := hi2
    show ‖(ref φ t₀ u z).2 - (ref φ t₀ u zi).2‖ ≤ K * U
    linarith

/-- The restarted test is an `Ok` test when its box and mesh conditions hold (`dph_ok`). -/
lemma dph_ok (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (z : Phase) (start len B U : ℝ)
    (hz : ‖z‖ ≤ (N : ℝ) ^ m) (hslab : 0 ≤ start ∧ start + len ≤ 3 * sc eH N)
    (hmesh : B / U ≤ len) (hB : (N : ℝ) ^ (-(m : ℝ)) ≤ B ∧ B ≤ (N : ℝ) ^ m)
    (hU : (N : ℝ) ^ (-(m : ℝ)) ≤ U ∧ U ≤ (N : ℝ) ^ m) :
    (dphTest φ t₀ z start len B U).Ok φ t₀ N m := by
  refine ⟨⟨z, hz, Or.inl rfl⟩, hslab, hmesh, ?_⟩
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact hB
  · exact hU

end ChaosF.Proofs

end
