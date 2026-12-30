module

public import RieszChaos.Setting.Linearised

@[expose] public section
namespace RieszChaos.ProofsB

open Set

set_option maxHeartbeats 100000 in
/-- A grid of encounter times in the middle half of the time interval. -/
theorem varSup_encounter_times {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∃ S : Finset ℝ, t / (40 * r) ≤ (S.card : ℝ) ∧
      (∀ σ ∈ S, σ ∈ Icc (t / 4) (3 * t / 4)) ∧
      ∀ σ ∈ S, ∀ σ' ∈ S, σ ≠ σ' → 20 * r ≤ |σ - σ'| := by
  let n := ⌊t / (40 * r)⌋₊
  let time (i : ℕ) : ℝ := t / 4 + (i : ℝ) * (20 * r)
  have hstep : 0 < 20 * r := by positivity
  have hmono : StrictMono time := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep) _
  let f : ℕ ↪ ℝ := ⟨time, hmono.injective⟩
  have hgap {i j : ℕ} (hij : i < j) : 20 * r ≤ time j - time i := by
    have hindex : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hdiff : 1 ≤ (j : ℝ) - (i : ℝ) := by linarith only [hindex]
    simpa [time, sub_mul] using mul_le_mul_of_nonneg_right hdiff hstep.le
  refine ⟨(Finset.range (n + 1)).map f, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (t / (40 * r))).le
  · intro σ hσ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hσ
    change time i ∈ Icc (t / 4) (3 * t / 4)
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfloor : (n : ℝ) ≤ t / (40 * r) := Nat.floor_le (by positivity)
    have hbound : (i : ℝ) * (40 * r) ≤ t :=
      (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr hin).trans hfloor)
    exact ⟨le_add_of_nonneg_right (by positivity), by
      dsimp [time]
      linarith only [hbound]⟩
  · intro σ hσ σ' hσ' hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hσ
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hσ'
    change 20 * r ≤ |time i - time j|
    have hij : i ≠ j := fun h => hne (congrArg f h)
    rcases lt_or_gt_of_ne hij with hij | hji
    · rw [abs_sub_comm]
      exact (hgap hij).trans (le_abs_self _)
    · exact (hgap hji).trans (le_abs_self _)

end RieszChaos.ProofsB
