module

public import ChaosF.Final.Proofs.AdjDefs

/-! # ADJ-OP (T1): unpacking `JetH` families (unit weight)

Facts extracted from `JetH unitW β m W g`: slice-wise `C^m`, derivative bounds of orders `1..m`,
joint continuity of `fderiv` in the parameter. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem adj_opT_jet_cont {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → ℝ) (β : ℝ) (m : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ι → V → W}
    (h : JetH w β m W g) : Continuous (fun p : ι × V => g p.1 p.2) := by
  cases m with
  | zero => rw [JetH] at h; exact h.1
  | succ m => rw [JetH] at h; exact h.1

theorem adj_opT_jet_contDiff {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → ℝ) (β : ℝ) (m : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ι → V → W}, JetH w β m W g → ∀ i : ι, ContDiff ℝ m (g i) := by
  induction m with
  | zero =>
    intro W _ _ g h i
    rw [JetH] at h
    exact contDiff_zero.2 (h.1.comp (continuous_const.prodMk continuous_id))
  | succ m ih =>
    intro W _ _ g h i
    rw [JetH] at h
    obtain ⟨_, hd, _, hf⟩ := h
    have hfd := ih hf i
    exact contDiff_succ_iff_fderiv.2 ⟨hd i, fun hm => absurd hm (by simp), hfd⟩

theorem adj_opT_jet_bound {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : ℝ) (m : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ι → V → W},
    JetH unitW β m W g → ∃ K : ℝ, ∀ i : ι, ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ y : V,
      ‖iteratedFDeriv ℝ j (g i) y‖ ≤ K := by
  induction m with
  | zero => intro W _ _ g _; exact ⟨0, fun i j h1 h2 => absurd h1 (by omega)⟩
  | succ m ih =>
    intro W _ _ g h
    rw [JetH] at h
    obtain ⟨_, _, ⟨K, hK⟩, hf⟩ := h
    obtain ⟨K', hK'⟩ := ih hf
    refine ⟨max K K', fun i j h1 h2 y => ?_⟩
    rcases Nat.lt_or_ge j 2 with hj | hj
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [norm_iteratedFDeriv_one]
      have h0 := hK i y
      simp only [unitW, mul_one] at h0
      exact h0.trans (le_max_left _ _)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      exact (hK' i j' (by omega) (by omega) y).trans (le_max_right _ _)

/-- Summary of a `JetH` of order `m+1`: slice differentiability, derivative bound and continuity of the
first derivative in the parameter. -/
theorem adj_opT_jet_succ {ι V : Type} [TopologicalSpace ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : ℝ) (m : ℕ) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ι → V → W}
    (h : JetH unitW β (m + 1) W g) :
    (∀ i, Differentiable ℝ (g i)) ∧ Continuous (fun p : ι × V => fderiv ℝ (g p.1) p.2) := by
  rw [JetH] at h
  exact ⟨h.2.1, adj_opT_jet_cont unitW β m h.2.2.2⟩

end ChaosF.Proofs
