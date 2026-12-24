module
public import RepulsiveChaos.Restart.Assembly

@[expose] public section
namespace RepulsiveChaos
open Finset

/-- Telescoping of the `min`-grid: `min t (x+c) - min t x ≤ c` for `x, c ≥ 0`, `0 ≤ t`-free form. -/
theorem min_sub_min_le_step (t x c : ℝ) (hc : 0 ≤ c) :
    min t (x+c) - min t x ≤ c := by
  rcases le_total t x with h | h
  · rw [min_eq_left h]
    have : min t (x+c) ≤ t := min_le_left _ _
    linarith [le_trans this h]
  · rw [min_eq_right h]
    have : min t (x+c) ≤ x + c := min_le_right _ _
    linarith

/-- (IP0) Facts on `shortIntervals` (pure): for `0 ≤ t`, `c = stepLength tuning N > 0`: consecutive (`(l[k]).2 = (l[k+1]).1`), `(l.head).1 = 0`, `(l.last).2 = t`, each `ab` has `0 ≤ ab.1 ≤ ab.2 ≤ t` and
`ab.2 - ab.1 ≤ c`, and `l.length = ⌈t/c⌉₊ ≤ t/c + 1`.  (Straight from the `List.range`/`min` formula; `Nat.ceil_lt_add_one`.) -/
theorem shortIntervals_facts (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (∀ ab ∈ shortIntervals tuning N t, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ t ∧ ab.2-ab.1 ≤ stepLength tuning N) ∧
    ((shortIntervals tuning N t).length:ℝ) ≤ t/stepLength tuning N+1 ∧
    (∀ F : ℝ → ℝ, ((shortIntervals tuning N t).map (fun ab => F ab.2-F ab.1)).sum = F t-F 0) := by
  obtain ⟨hc0, -, hc1, -, -⟩ := ht
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hsp : 0 < spacingD N := Real.rpow_pos_of_pos hNpos _
  have hc : 0 < stepLength tuning N := by
    unfold stepLength stepSide
    exact mul_pos hc1 (mul_pos hc0 hsp)
  set c := stepLength tuning N with hc_def
  set n := ⌈t/c⌉₊ with hn_def
  have hlist : shortIntervals tuning N t = (List.range n).map
      (fun j : ℕ => (min t ((j:ℝ)*c), min t (((j:ℝ)+1)*c))) := by
    have hfm : ∀ l : List ℕ, l.flatMap (fun a : ℕ => (pure (a:ℝ) : List ℝ)) = l.map (fun a : ℕ => (a:ℝ)) :=
      fun l => List.flatMap_pure_eq_map (fun a : ℕ => (a:ℝ)) l
    unfold shortIntervals
    simp only [List.bind_eq_flatMap]
    rw [hfm, List.map_map]
    rfl
  have hn_ge : t ≤ (n:ℝ)*c := by
    have := Nat.le_ceil (t/c)
    rw [← hn_def] at this
    exact (div_le_iff₀ hc).1 this
  refine ⟨?_, ?_, ?_⟩
  · intro ab hab
    rw [hlist, List.mem_map] at hab
    obtain ⟨j, -, rfl⟩ := hab
    have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    refine ⟨le_min ht0 (mul_nonneg hj hc.le), ?_, min_le_left _ _, ?_⟩
    · exact min_le_min_left t (mul_le_mul_of_nonneg_right (by linarith) hc.le)
    · have := min_sub_min_le_step t ((j:ℝ)*c) c hc.le
      simpa [add_mul] using this
  · rw [hlist, List.length_map, List.length_range]
    have := Nat.ceil_lt_add_one (div_nonneg ht0 hc.le)
    rw [← hn_def] at this
    linarith
  · intro F
    rw [hlist, List.map_map]
    have key : ∀ m : ℕ, (((List.range m).map
        (fun j : ℕ => F (min t (((j:ℝ)+1)*c)) - F (min t ((j:ℝ)*c)))).sum)
          = F (min t ((m:ℝ)*c)) - F (min t (0*c)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        push_cast
        ring_nf
    have hmap : ((List.range n).map ((fun ab : ℝ × ℝ => F ab.2 - F ab.1) ∘
        (fun j : ℕ => (min t ((j:ℝ)*c), min t (((j:ℝ)+1)*c))))) =
        (List.range n).map (fun j : ℕ => F (min t (((j:ℝ)+1)*c)) - F (min t ((j:ℝ)*c))) := rfl
    rw [hmap, key n, zero_mul, min_eq_right ht0, min_eq_left hn_ge]

end RepulsiveChaos
