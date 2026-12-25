module

public import RepulsiveChaos.Stress.Rest.Removable.Packing
public import RepulsiveChaos.Stress.Rest.Removable.JumpCount

/-! # Removable work: slice score bounds (blueprint `R2`, helper lemmas). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric Finset Filter Topology

/-- Only the labels with the free coordinate within distance `20` of their centre contribute. -/
theorem active_count_le {m : ℕ} (T t : ℝ) (center : Fin m → Phase)
    (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (center i - center j)) (z : Phase) :
    ((univ.filter (fun i => ‖freeCoordinate T t z - center i‖ ≤ 20)).card : ℝ) ≤ (4 * 21 + 1 : ℝ) ^ 6 := by
  have h := phase_card_le m center hsep (freeCoordinate T t z) 21 (by norm_num)
  have hsub : univ.filter (fun i => ‖freeCoordinate T t z - center i‖ ≤ 20) ⊆
      univ.filter (fun i => ‖freeCoordinate T t z - center i‖ < 21) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by linarith [hi.2]⟩
  have h2 : ((univ.filter (fun i => ‖freeCoordinate T t z - center i‖ ≤ 20)).card : ℝ) ≤
      ((univ.filter (fun i => ‖freeCoordinate T t z - center i‖ < 21)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- The removable test function is, near a non-removal time, a finite sum over the labels still alive. -/
theorem removableTest_eventuallyEq {n : ℕ} (p : StressParams) (b : RemovableBumps) (t : ℝ) (z : Phase)
    (ht : ∀ α, t ≠ b.removal α) :
    ∀ᶠ y in 𝓝 (t, z), removableTest p b y =
      ∑ i ∈ univ.filter (fun i => t < b.removal i), b.bump i (freeCoordinate p.T y.1 y.2 - b.center i) := by
  have hev : ∀ i, ∀ᶠ y in 𝓝 (t, z), (y.1 < b.removal i ↔ t < b.removal i) := by
    intro i
    rcases lt_or_gt_of_ne (ht i) with h | h
    · -- removal i > t: both sides are true near t
      have hE : ∀ᶠ y : ℝ × Phase in 𝓝 (t, z), y.1 < b.removal i :=
        (continuous_fst.continuousAt.eventually_lt continuousAt_const h)
      filter_upwards [hE] with y hy
      exact ⟨fun _ => h, fun _ => hy⟩
    · have hE : ∀ᶠ y : ℝ × Phase in 𝓝 (t, z), b.removal i < y.1 :=
        (continuousAt_const.eventually_lt continuous_fst.continuousAt h)
      filter_upwards [hE] with y hy
      exact ⟨fun hy' => absurd hy (not_lt.2 hy'.le), fun hh => absurd hh (not_lt.2 h.le)⟩
  have hall := Filter.eventually_all.2 hev
  filter_upwards [hall] with y hy
  unfold removableTest
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t < b.removal i
  · rw [if_pos ((hy i).2 h), if_pos h]
  · rw [if_neg (fun hh => h ((hy i).1 hh)), if_neg h]

end RepulsiveChaos
