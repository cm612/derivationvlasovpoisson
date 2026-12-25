module

public import ChaosF.Final.Proofs.AdjDefs
public import RepulsiveChaos.Final.Example.Velocity
public import RepulsiveChaos.Final.Example.Kernel

/-! # ADJ-OP (A): window membership, smoothness and decay of the test functions

For `u ∈ adj_I T pad` (with `0 < pad`) the slice `z ↦ f u z` is smooth, and its derivatives of order `≤ 5`
are bounded by `C · expW c z`. Also the splitting `expW c (y,v) ≤ expW (c/2) y · expW (c/2) v`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_op_Ioo_of_mem {T pad : ℝ} (hpad : 0 < pad) {u : ℝ} (hu : u ∈ adj_I T pad) :
    u ∈ Ioo (-pad) (T + pad) := by
  obtain ⟨h1, h2⟩ := hu
  exact ⟨by linarith, by linarith⟩

theorem adj_op_contDiff {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad)
    {u : ℝ} (hu : u ∈ adj_I T pad) : ContDiff ℝ ∞ (f u) := by
  have hU : IsOpen (Ioo (-pad) (T + pad) ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hmem : ∀ z : Phase, (u, z) ∈ Ioo (-pad) (T + pad) ×ˢ (univ : Set Phase) := fun z =>
    ⟨adj_op_Ioo_of_mem hpad hu, mem_univ z⟩
  have hS : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2)
      (Ioo (-pad) (T + pad) ×ˢ (univ : Set Phase)) := hD.smooth
  rw [contDiff_iff_contDiffAt]
  intro z
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (u, z) :=
    hS.contDiffAt (hU.mem_nhds (hmem z))
  have h2 : ContDiffAt ℝ ∞ (fun w : Phase => (u, w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h1.comp z h2

theorem adj_op_decay {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u ∈ adj_I T pad, ∀ (z : Phase) (j : ℕ), j ≤ 5 →
      ‖iteratedFDeriv ℝ j (f u) z‖ ≤ C * expW c z := by
  obtain ⟨⟨C, c, hC, hc, hb⟩, _⟩ := hD.extra
  refine ⟨C, c, hC, hc, fun u hu z j hj => ?_⟩
  have hw : u ∈ paddedWindow T pad := adj_op_Ioo_of_mem hpad hu
  refine (hb u hw z j hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold expW
  apply Real.exp_le_exp.2
  have hn : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  nlinarith

theorem adj_op_expW_split {c : ℝ} (hc : 0 < c) (y v : Pos) :
    expW c ((y, v) : Phase) ≤ expW (c / 2) y * expW (c / 2) v := by
  unfold expW
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hn : ‖((y, v) : Phase)‖ = max ‖y‖ ‖v‖ := Prod.norm_def (y, v)
  rw [hn]
  nlinarith [mul_nonneg hc.le (sub_nonneg.2 (le_max_left ‖y‖ ‖v‖)),
    mul_nonneg hc.le (sub_nonneg.2 (le_max_right ‖y‖ ‖v‖))]

end ChaosF.Proofs
