module

public import RepulsiveChaos.Step.Exterior.Sep

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory

/-- **Covering (E6, abstract).** If no separated `q`-tuple of labels lies in `Bad`, then a
maximal separated subfamily `M ⊆ Bad` has fewer than `q` members and every label of `Bad` lies
within distance `ρs` of some member of `M`. -/
lemma bad_cover {N q : ℕ} (ρs : ℝ) (hρs : 0 < ρs) (Z : Fin N → Phase) (Bad : Finset (Fin N))
    (hno : ∀ i : Fin q → Fin N, SepTuple i ρs Z → (∀ k, i k ∈ Bad) → False) :
    ∃ M ⊆ Bad, M.card < q ∧ ∀ k ∈ Bad, ∃ a ∈ M, ‖(Z k).1 - (Z a).1‖ ≤ ρs := by
  classical
  let P : Finset (Finset (Fin N)) := Bad.powerset.filter
    (fun A => ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρs < ‖(Z a).1 - (Z b).1‖)
  have hP : (∅ : Finset (Fin N)) ∈ P := by
    simp [P]
  obtain ⟨M, hMP, hmax⟩ := Finset.exists_max_image P Finset.card ⟨∅, hP⟩
  have hMsub : M ⊆ Bad := Finset.mem_powerset.mp (Finset.mem_filter.mp hMP).1
  have hMsep := (Finset.mem_filter.mp hMP).2
  refine ⟨M, hMsub, ?_, ?_⟩
  · by_contra hlt
    rw [not_lt] at hlt
    obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hlt
    have hmemT : ∀ k : Fin q, T.orderEmbOfFin hTcard k ∈ T :=
      fun k => Finset.orderEmbOfFin_mem T hTcard k
    have hinj : Function.Injective (T.orderEmbOfFin hTcard) := (T.orderEmbOfFin hTcard).injective
    apply hno (T.orderEmbOfFin hTcard)
    · intro k l hkl
      exact hMsep _ (hTM (hmemT k)) _ (hTM (hmemT l)) (fun h => hkl (hinj h))
    · intro k
      exact hMsub (hTM (hmemT k))
  · intro k hk
    by_contra hcon
    push_neg at hcon
    have hkM : k ∉ M := by
      intro hkM
      have := hcon k hkM
      simp only [sub_self, norm_zero] at this
      linarith
    have hM'P : insert k M ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hk hMsub), ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hcon b hb
      · rw [norm_sub_rev]
        exact hcon a ha
      · exact hMsep a ha b hb hab
    have hcard := hmax (insert k M) hM'P
    rw [Finset.card_insert_of_notMem hkM] at hcard
    omega

/-- Deterministic count: the labels within `ρs` of `a` are `a` together with the omission
neighbours of `{a}` at radius `R > ρs`. -/
lemma close_card_le {N : ℕ} {ρs R : ℝ} (hR : ρs < R) (Z : Fin N → Phase) (a : Fin N)
    (B : ℝ) (hB : ((omissionNeighbours (ballInd R) Z 1 {a}).card : ℝ) ≤ B) :
    ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤ 1 + B := by
  classical
  have hsub : Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs) ⊆
      insert a (omissionNeighbours (ballInd R) Z 1 {a}) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_cases hka : k = a
    · rw [hka]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      unfold omissionNeighbours
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, a, Finset.mem_singleton_self a, hka, ?_⟩
      unfold ballInd
      rw [if_pos (lt_of_le_of_lt (by rw [norm_sub_rev]; exact hk.2) hR)]
  have hc := Finset.card_le_card hsub
  have hc2 := (Finset.card_insert_le a (omissionNeighbours (ballInd R) Z 1 {a}))
  have hc' : ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤
      ((insert a (omissionNeighbours (ballInd R) Z 1 {a})).card : ℝ) := by exact_mod_cast hc
  have hc2' : ((insert a (omissionNeighbours (ballInd R) Z 1 {a})).card : ℝ) ≤
      ((omissionNeighbours (ballInd R) Z 1 {a}).card : ℝ) + 1 := by exact_mod_cast hc2
  linarith

/-- Covering bound: `|Bad| ≤ q · Cnt` when `Bad` is covered by `< q` balls each containing at
most `Cnt` labels. -/
lemma bad_card_le {N q : ℕ} (ρs : ℝ) (Z : Fin N → Phase) (Bad M : Finset (Fin N))
    (hM : M.card ≤ q) (hcov : ∀ k ∈ Bad, ∃ a ∈ M, ‖(Z k).1 - (Z a).1‖ ≤ ρs)
    {Cnt : ℝ} (hCnt0 : 0 ≤ Cnt)
    (hcnt : ∀ a, ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤ Cnt) :
    (Bad.card : ℝ) ≤ (q : ℝ) * Cnt := by
  classical
  have hsub : Bad ⊆ M.biUnion (fun a => Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)) := by
    intro k hk
    obtain ⟨a, ha, hka⟩ := hcov k hk
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := M)
    (t := fun a => Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs))
  have h3 : ((M.biUnion (fun a => Finset.univ.filter
      (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs))).card : ℝ) ≤ (M.card : ℝ) * Cnt := by
    have h4 : ∑ a ∈ M, ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤
        ∑ _a ∈ M, Cnt := Finset.sum_le_sum fun a _ => hcnt a
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : ((M.biUnion (fun a => Finset.univ.filter
        (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs))).card : ℝ) ≤
        ∑ a ∈ M, ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) := by
      exact_mod_cast h2
    linarith
  have h6 : (Bad.card : ℝ) ≤ (M.card : ℝ) * Cnt := by
    have h1' : (Bad.card : ℝ) ≤ ((M.biUnion (fun a => Finset.univ.filter
        (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs))).card : ℝ) := by exact_mod_cast h1
    linarith
  have hM' : (M.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hM
  nlinarith

end RepulsiveChaos
