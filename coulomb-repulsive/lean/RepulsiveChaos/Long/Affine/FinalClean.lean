module
public import RepulsiveChaos.Long.GroupDefs

@[expose] public section
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- (LF3) Regrouping: every centre belongs to exactly one triple `(i,j,e)`. -/
theorem centres_regroup {n : ℕ} (fam : CentreFamily n) (X : Fin fam.count → ℝ≥0∞) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q) ≤ ∑ q, X q := by
  have hA : ∀ i j : Fin n, ∑' e : ℝ × ℝ,
      (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q) =
      ∑ q, (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) := by
    intro i j
    simp only [Finset.sum_filter]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : (fam.centre q).anchor = i ∧ (fam.centre q).companion = j
    · simp only [samePassage, h, true_and, ite_true]
      simp only [eq_comm, tsum_ite_eq]
    · have h0 : ∀ e : ℝ × ℝ, (if samePassage (fam.centre q) i j e then X q else 0) = 0 := by
        intro e
        rw [ite_eq_right (fun hs => h ⟨hs.1, hs.2.1⟩)]
      rw [ite_eq_right h]
      simp only [h0, tsum_zero]
  have hcount : ∀ q, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) ≤ X q := by
    intro q
    have hi : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i,
        (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) ≤
        (if (fam.centre q).anchor = i then X q else 0) := by
      intro i
      by_cases h : (fam.centre q).anchor = i
      · simp only [h, true_and, ite_true]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      · simp [h]
    calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0)
        ≤ ∑ i : Fin n, (if (fam.centre q).anchor = i then X q else 0) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = X q := by simp
  calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e), X q)
      = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ q,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hA i j
    _ = ∑ i : Fin n, ∑ q, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          (if (fam.centre q).anchor = i ∧ (fam.centre q).companion = j then X q else 0) :=
        Finset.sum_comm
    _ ≤ ∑ q, X q := Finset.sum_le_sum fun q _ => hcount q

end RepulsiveChaos.LongFinal
