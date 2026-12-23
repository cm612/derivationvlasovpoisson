module
public import RepulsiveChaos.Step.Shapes.Defs

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical

/-- Two grid cells are coordinatewise at distance at most one. -/
def near (c c' : GridCell) : Prop := ∀ k : Fin 3, |c k - c' k| ≤ 1

lemma near_symm {c c' : GridCell} (h : near c c') : near c' c := by
  intro k; have := h k; rw [abs_sub_comm]; exact this

/-- S1: for `d > 0`, two closed cubes meet iff their labels are coordinatewise at distance
at most one. -/
lemma cube_meet_iff {d : ℝ} (hd : 0 < d) (c c' : GridCell) :
    (closedCube d c ∩ closedCube d c').Nonempty ↔ near c c' := by
  constructor
  · rintro ⟨p, hp1, hp2⟩ k
    have h1 : d * (c k : ℝ) ≤ p k ∧ p k ≤ d * ((c k : ℝ) + 1) := hp1 k
    have h2 : d * (c' k : ℝ) ≤ p k ∧ p k ≤ d * ((c' k : ℝ) + 1) := hp2 k
    have e1 : (c k : ℝ) ≤ c' k + 1 := le_of_mul_le_mul_left (h1.1.trans h2.2) hd
    have e2 : (c' k : ℝ) ≤ c k + 1 := le_of_mul_le_mul_left (h2.1.trans h1.2) hd
    have f1 : c k ≤ c' k + 1 := by exact_mod_cast e1
    have f2 : c' k ≤ c k + 1 := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · intro h
    have key : ∀ k : Fin 3, (c k : ℝ) ≤ c' k + 1 ∧ (c' k : ℝ) ≤ c k + 1 := by
      intro k
      have hk := abs_le.1 (h k)
      constructor
      · have : c k ≤ c' k + 1 := by omega
        exact_mod_cast this
      · have : c' k ≤ c k + 1 := by omega
        exact_mod_cast this
    refine ⟨WithLp.toLp 2 (fun k => d * max (c k : ℝ) (c' k)), ?_⟩
    constructor
    · intro k
      simp only [PiLp.toLp_apply]
      have hk := key k
      exact ⟨mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le,
        mul_le_mul_of_nonneg_left (max_le (by linarith [hk.1]) (by linarith [hk.2])) hd.le⟩
    · intro k
      simp only [PiLp.toLp_apply]
      have hk := key k
      exact ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le,
        mul_le_mul_of_nonneg_left (max_le (by linarith [hk.1]) (by linarith [hk.2])) hd.le⟩

end RepulsiveChaos
