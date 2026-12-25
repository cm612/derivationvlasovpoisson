module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionInterval

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- The half-open complete-excursion intervals are disjoint too: their
interiors are disjoint, and a common right-closed point would permit a
common interior point just to its left. -/
theorem complete_Ioc_disjoint {r : ℝ → ℝ} {T ρ : ℝ} {e f : ℝ × ℝ}
    (he : CompleteExcursion r T ρ e) (hf : CompleteExcursion r T ρ f) (hne : e ≠ f) :
    Disjoint (Ioc e.1 e.2) (Ioc f.1 f.2) := by
  rw [Set.disjoint_left]
  intro t ht hs
  have hmax : max e.1 f.1 < t := max_lt ht.1 hs.1
  let s := (max e.1 f.1 + t)/2
  have hs1 : s ∈ Ioo e.1 e.2 := by
    have h := le_max_left e.1 f.1
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith [ht.2]⟩
  have hs2 : s ∈ Ioo f.1 f.2 := by
    have h := le_max_right e.1 f.1
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith [hs.2]⟩
  exact Set.disjoint_left.mp (complete_interiors_disjoint he hf hne) hs1 hs2

/-- At any regular level, a removal lies in at most one complete excursion
after the membership start. Such a removal lies at radius at most that
level, including if the removal equals the right endpoint. -/
theorem suffix_jump_count_le {m : ℕ} {r : ℝ → ℝ} {l T : ℝ}
    (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r) (τ : Fin m → ℝ) (w : Fin m → ℝ≥0∞) :
    ∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
      (∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then
        ∑ α, if e.1 < τ α ∧ τ α ≤ e.2 then w α else 0 else 0) ≤
      ∑ α, if l < τ α ∧ r (τ α) ≤ 1 then w α else 0 := by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,
    ae_mono Measure.restrict_le_self (complete_ae_finite r hT hr)] with ρ hρ hfin
  obtain ⟨es,hes⟩ := hfin
  let S := es.filter (fun e => l ≤ e.1)
  have hS (e : ℝ × ℝ) : e ∈ S ↔ CompleteExcursion r T ρ e ∧ l ≤ e.1 := by simp [S,hes]
  have hsum : (∑' e : ℝ × ℝ, if CompleteExcursion r T ρ e ∧ l ≤ e.1 then
        ∑ α, if e.1 < τ α ∧ τ α ≤ e.2 then w α else 0 else 0) =
      ∑ e ∈ S, ∑ α, if e.1 < τ α ∧ τ α ≤ e.2 then w α else 0 := by
    rw [tsum_eq_sum (s:=S)]
    · exact Finset.sum_congr rfl (fun e he => if_pos ((hS e).mp he))
    · intro e hne
      rw [if_neg (fun h => hne ((hS e).mpr h))]
  rw [hsum,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro α _
  by_cases h : ∃ e ∈ S, e.1 < τ α ∧ τ α ≤ e.2
  · obtain ⟨e,he,hte⟩ := h
    have hc := ((hS e).mp he).1
    have hlt : l < τ α := ((hS e).mp he).2.trans_lt hte.1
    have hrad : r (τ α) ≤ 1 := by
      rcases lt_or_eq_of_le hte.2 with ht|ht
      · exact (hc.2.2.2.2.2 _ ⟨hte.1,ht⟩).le.trans hρ.2
      · rw [ht,hc.2.2.2.2.1]
        exact hρ.2
    rw [if_pos ⟨hlt,hrad⟩]
    rw [Finset.sum_eq_single e]
    · rw [if_pos hte]
    · intro f hf hne
      rw [if_neg]
      intro htf
      exact Set.disjoint_left.mp (complete_Ioc_disjoint ((hS f).mp hf).1 hc hne)
        (show τ α ∈ Ioc f.1 f.2 from htf) (show τ α ∈ Ioc e.1 e.2 from hte)
    · intro hn
      exact (hn he).elim
  · have hz : ∑ e ∈ S, (if e.1 < τ α ∧ τ α ≤ e.2 then w α else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      exact if_neg (fun he' => h ⟨e,he,he'⟩)
    rw [hz]
    exact bot_le

end RepulsiveChaos.StressRest
