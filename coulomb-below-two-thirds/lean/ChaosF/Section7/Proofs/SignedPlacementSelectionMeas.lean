module
public import ChaosF.Section7.Proofs.SignedTubeSelectionMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- The explicit uncoloured receiver mass and dyadic incidence tests
are measurable for a prescribed placement and cut. -/
theorem signed_placement_selection_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s∈paddedWindow T pad) (hle : a ≤ b)
    (hab : Icc a b ⊆ paddedWindow T pad)
    {N m : ℕ} {ι : Type*} (J : Finset ι) (R W : ℝ) (y u B : ι → ℝ)
    (w : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, Measurable (w t)) (hw₀ : ∀ t z, 0 ≤ w t z) :
    open Classical in
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun (Z : Fin N → Phase) i => ∑ t∈I, if t 0=i then w t (Z ∘ t) else 0
    MeasurableSet {Z : Fin N → Phase | (∀ i, ‖Z i‖≤R) ∧ (∑ i, π Z i)≤W ∧
        (∀ j∈J, ∀ z : Phase, ‖z‖≤R →
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc a b,
            ‖(φ t s (Z i)).1-(φ t s z).1‖≤y j ∧
            ‖(φ t s (Z i)).2-(φ t s z).2‖≤u j), π Z i ≤ B j)} := by
  classical
  let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let π := fun (Z : Fin N → Phase) i => ∑ t∈I, if t 0=i then w t (Z ∘ t) else 0
  have hπ (i) : Measurable (fun Z => π Z i) := by
    apply Finset.measurable_sum
    intro t _
    by_cases h : t 0=i
    · simp only [if_pos h]
      exact (hw t).comp (measurable_pi_lambda (fun j => measurable_pi_apply (t j)))
    · simp only [if_neg h]
      exact measurable_const
  have hπ₀ Z i : 0≤π Z i := by
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> simp [hw₀]
  have hQ : MeasurableSet {Z : Fin N → Phase | ∀ i, ‖Z i‖≤R} := by
    have he : {Z : Fin N → Phase | ∀ i, ‖Z i‖≤R} =
        ⋂ i : Fin N, {Z : Fin N → Phase | ‖Z i‖≤R} := by ext Z; simp
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have hMass : MeasurableSet {Z : Fin N → Phase | (∑ i, π Z i)≤W} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => hπ i) measurable_const
  have hTube := signed_box_tube_selection_measurable hφ hs hle hab J R y u B π hπ hπ₀
    (fun _ => ∅) (fun i => by simpa using (MeasurableSet.empty : MeasurableSet (∅ : Set (Fin N → Phase))))
  simp only [Finset.sdiff_empty] at hTube
  exact hQ.inter (hMass.inter hTube)

end ChaosF.S7
