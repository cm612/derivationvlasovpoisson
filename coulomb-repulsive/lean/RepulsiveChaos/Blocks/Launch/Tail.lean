module
public import RepulsiveChaos.Blocks.Launch.Large
public import RepulsiveChaos.Blocks.Launch.Grid

/-! Tail estimates for the grid batches and the omitted set (LG8 ingredients). Upstream of
`Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- The grid choices: one grid point for each batch of `F`. -/
lemma piFinset_grid_card {n : ℕ} (G : Finset (ℝ × Pos)) (g0 : ℝ × Pos) (F : Finset (Finset (Fin n))) :
    (Fintype.piFinset (fun S : Finset (Fin n) => if S ∈ F then G else {g0})).card =
      G.card ^ F.card := by
  rw [Fintype.card_piFinset]
  have h1 : ∀ S : Finset (Fin n), (if S ∈ F then G else ({g0} : Finset (ℝ × Pos))).card =
      if S ∈ F then G.card else 1 := by
    intro S; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun S _ => h1 S), Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

/-- A box with one grid point per batch: the labels of the batches of `F` lie in the sets `E (φ S)`.
The probability is at most `P0^(s m)` when the batches are disjoint of size `s`, `m` of them. -/
lemma box_prob_le {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (E : ℝ × Pos → Set Phase)
    (P0 : ℝ≥0∞) (hE : ∀ g, μ (E g) ≤ P0) (s m : ℕ) (F : Finset (Finset (Fin n)))
    (φ : Finset (Fin n) → ℝ × Pos) (hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hcard : ∀ S ∈ F, S.card = s) (hm : F.card = m) :
    Measure.pi (fun _ : Fin n => μ) {Z : Config n | ∀ S ∈ F, ∀ i ∈ S, Z i ∈ E (φ S)} ≤
      P0 ^ (s * m) := by
  have hset : {Z : Config n | ∀ S ∈ F, ∀ i ∈ S, Z i ∈ E (φ S)} =
      Set.univ.pi (fun i => ⋂ S ∈ F, if i ∈ S then E (φ S) else univ) := by
    ext Z
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_iInter₂, mem_setOf_eq]
    constructor
    · intro h i S hS
      by_cases hi : i ∈ S
      · simp only [hi, if_true]; exact h S hS i hi
      · simp only [hi, if_false]; exact trivial
    · intro h S hS i hi
      have := h i S hS
      simpa [hi] using this
  rw [hset, Measure.pi_pi]
  have hle : ∀ i : Fin n, μ (⋂ S ∈ F, if i ∈ S then E (φ S) else univ) ≤
      if i ∈ F.biUnion id then P0 else 1 := by
    intro i
    by_cases hi : i ∈ F.biUnion id
    · rw [if_pos hi]
      obtain ⟨S, hS, hiS⟩ := Finset.mem_biUnion.1 hi
      refine le_trans (measure_mono ?_) (hE (φ S))
      intro Z hZ
      have := Set.mem_iInter₂.1 hZ S hS
      simpa [show i ∈ S from hiS] using this
    · rw [if_neg hi]
      exact prob_le_one
  have hU : (F.biUnion id).card = s * m := by
    rw [Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl (fun S hS => (show (id S).card = s from hcard S hS))]
    rw [Finset.sum_const, hm, smul_eq_mul, mul_comm]
  calc ∏ i : Fin n, μ (⋂ S ∈ F, if i ∈ S then E (φ S) else univ)
      ≤ ∏ i : Fin n, (if i ∈ F.biUnion id then P0 else 1) :=
        Finset.prod_le_prod' (fun i _ => hle i)
    _ = P0 ^ (F.biUnion id).card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ = P0 ^ (s * m) := by rw [hU]

end RepulsiveChaos
