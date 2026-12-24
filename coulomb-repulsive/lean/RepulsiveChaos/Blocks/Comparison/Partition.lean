module
public import RepulsiveChaos.Restart.Defs

/-! Block partition of the deterministic short intervals (plan `BlockEndSplit.lean`, Section L):
LE1 (`block_partition`), LE2 (`shortIntervals_chain_bounds`), LE3 (`chain_head_le_last`),
LE4 (`block_steps_mem`).  Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set

theorem stepLength_pos_valid (tuning : StepTuning) (ht : tuning.Valid) {N : ℕ} (hN : 1 ≤ N) :
    0 < stepLength tuning N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold stepLength stepSide spacingD
  exact mul_pos ht.2.2.1 (mul_pos ht.1 (Real.rpow_pos_of_pos hN0 _))

/-- `shortIntervals` as a map over the natural indices (the definition goes through a list bind). -/
theorem shortIntervals_eq (tuning : StepTuning) (N : ℕ) (t : ℝ) :
    shortIntervals tuning N t = (List.range ⌈t/stepLength tuning N⌉₊).map
      (fun j : ℕ => (min t ((j:ℝ)*stepLength tuning N), min t (((j:ℝ)+1)*stepLength tuning N))) := by
  unfold shortIntervals
  show List.map _ (List.flatMap (pure ∘ (Nat.cast : ℕ → ℝ)) _) = _
  rw [List.flatMap_pure_eq_map, List.map_map]
  rfl

/-- The `j`-th clipped step of `shortIntervals`. -/
theorem mem_shortIntervals_iff (tuning : StepTuning) (N : ℕ) (t : ℝ) (ab : ℝ × ℝ) :
    ab ∈ shortIntervals tuning N t ↔ ∃ j : ℕ, j < ⌈t/stepLength tuning N⌉₊ ∧
      ab = (min t ((j:ℝ)*stepLength tuning N), min t (((j:ℝ)+1)*stepLength tuning N)) := by
  rw [shortIntervals_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.2 hj, rfl⟩

/-- LE2 (chain part). -/
theorem shortIntervals_chain (tuning : StepTuning) (N : ℕ) (t : ℝ) :
    (shortIntervals tuning N t).IsChain (fun p q => p.2 = q.1) := by
  rw [shortIntervals_eq, List.isChain_map, List.isChain_range]
  intro m _
  show min t (((m:ℝ)+1)*stepLength tuning N) = min t (((m.succ:ℕ):ℝ)*stepLength tuning N)
  rw [Nat.cast_succ]

/-- LE2 (bounds part). -/
theorem shortIntervals_bounds (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N)
    (t : ℝ) (ht0 : 0 ≤ t) :
    ∀ ab ∈ shortIntervals tuning N t, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ t := by
  intro ab hab
  obtain ⟨j, _, rfl⟩ := (mem_shortIntervals_iff tuning N t ab).1 hab
  have hℓ := (stepLength_pos_valid tuning ht hN).le
  have hj : (0:ℝ) ≤ (j:ℝ) * stepLength tuning N := mul_nonneg (Nat.cast_nonneg j) hℓ
  have hj1 : (j:ℝ) * stepLength tuning N ≤ ((j:ℝ)+1) * stepLength tuning N := by nlinarith
  exact ⟨le_min ht0 hj, min_le_min_left t hj1, min_le_left _ _⟩

/-- LE2: the steps of `shortIntervals` are consecutive and well ordered in `[0,t]`. -/
theorem shortIntervals_chain_bounds (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (shortIntervals tuning N t).IsChain (fun p q => p.2 = q.1) ∧
    ∀ ab ∈ shortIntervals tuning N t, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ t :=
  ⟨shortIntervals_chain tuning N t, shortIntervals_bounds tuning ht N hN t ht0⟩

/-- A clipped step has length at most `stepLength`. -/
theorem min_add_sub_min_le (t x ℓ : ℝ) (hℓ : 0 ≤ ℓ) : min t (x+ℓ) - min t x ≤ ℓ := by
  rcases le_total t x with h | h
  · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right hℓ))]
    linarith
  · rw [min_eq_right h]
    linarith [min_le_right t (x+ℓ)]

theorem shortIntervals_step_le (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N)
    (t : ℝ) : ∀ ab ∈ shortIntervals tuning N t, ab.2 - ab.1 ≤ stepLength tuning N := by
  intro ab hab
  obtain ⟨j, _, rfl⟩ := (mem_shortIntervals_iff tuning N t ab).1 hab
  have hℓ := (stepLength_pos_valid tuning ht hN).le
  have hx : (j:ℝ) * stepLength tuning N + stepLength tuning N
      = ((j:ℝ)+1) * stepLength tuning N := by ring
  have := min_add_sub_min_le t ((j:ℝ) * stepLength tuning N) (stepLength tuning N) hℓ
  rw [hx] at this
  exact this

/-- LE3 helper: the last end is at least every end of a chain of nonnegative-length steps. -/
theorem chain_last_ge : ∀ (β : List (ℝ × ℝ)), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
    (∀ ab ∈ β, ab.1 ≤ ab.2) → ∀ ab ∈ β, ab.2 ≤ (β.getLast?.getD (0,0)).2
  | [], h, _, _, _, _ => absurd rfl h
  | [a], _, _, hab, x, hx => by
      rw [List.mem_singleton] at hx
      subst hx
      simp
  | a :: b :: rest, _, hc, hab, x, hx => by
      rw [List.isChain_cons_cons] at hc
      have ih := chain_last_ge (b :: rest) (by simp) hc.2
        (fun ab h => hab ab (List.mem_cons_of_mem _ h))
      have hl : (a :: b :: rest).getLast?.getD (0,0) = (b :: rest).getLast?.getD (0,0) := by
        simp
      rw [hl]
      rcases List.mem_cons.1 hx with h | h
      · subst h
        have h1 := hab x (by simp)
        have h2 := ih b (by simp)
        have h3 := hab b (by simp)
        linarith [hc.1]
      · exact ih x h

/-- LE3: a nonempty chain of steps with `ab.1 ≤ ab.2` starts before it ends. -/
theorem chain_head_le_last (β : List (ℝ × ℝ)) (hβ : β ≠ []) (hc : β.IsChain (fun p q => p.2 = q.1))
    (hab : ∀ ab ∈ β, ab.1 ≤ ab.2) : (β.head?.getD (0,0)).1 ≤ (β.getLast?.getD (0,0)).2 := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hβ
  have h1 := chain_last_ge (a :: rest) hβ hc hab a (by simp)
  have h2 := hab a (by simp)
  simp only [List.head?_cons, Option.getD_some]
  linarith

/-- Telescoping: the total length of a chain of steps, each of length `≤ ℓ`, is `≤ (number of steps) * ℓ`. -/
theorem chain_span_le (ℓ : ℝ) : ∀ (β : List (ℝ × ℝ)), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
    (∀ ab ∈ β, ab.2 - ab.1 ≤ ℓ) →
    (β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1 ≤ (β.length:ℝ) * ℓ
  | [], h, _, _ => absurd rfl h
  | [a], _, _, hab => by
      have h1 := hab a (by simp)
      simp only [List.getLast?_singleton, List.head?_cons, Option.getD_some, List.length_singleton]
      push_cast
      linarith
  | a :: b :: rest, _, hc, hab => by
      rw [List.isChain_cons_cons] at hc
      have ih := chain_span_le ℓ (b :: rest) (by simp) hc.2
        (fun ab h => hab ab (List.mem_cons_of_mem _ h))
      have hl : (a :: b :: rest).getLast?.getD (0,0) = (b :: rest).getLast?.getD (0,0) := by
        simp
      have h1 := hab a (by simp)
      rw [hl]
      simp only [List.head?_cons, Option.getD_some] at ih ⊢
      rw [List.length_cons]
      push_cast at ih ⊢
      linarith [hc.1]

/-- Splitting a list into consecutive chunks of at most `s` elements. -/
theorem chunk_list {α : Type*} (s : ℕ) (hs : 1 ≤ s) : ∀ (n : ℕ) (L : List α), L.length ≤ n →
    ∃ blocks : List (List α), blocks.flatten = L ∧ (∀ β ∈ blocks, β ≠ [] ∧ β.length ≤ s) ∧
      s * blocks.length ≤ L.length + s
  | 0, L, hL => by
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨[], by simp [hL0], by simp, by simp⟩
  | n+1, L, hL => by
      by_cases h : L.length ≤ s
      · by_cases hne : L = []
        · exact ⟨[], by simp [hne], by simp, by simp [hne]⟩
        · refine ⟨[L], by simp, ?_, ?_⟩
          · intro β hβ
            rw [List.mem_singleton] at hβ
            subst hβ
            exact ⟨hne, h⟩
          · simp
      · obtain ⟨blocks, h1, h2, h3⟩ := chunk_list s hs n (L.drop s) (by simp; omega)
        refine ⟨L.take s :: blocks, ?_, ?_, ?_⟩
        · rw [List.flatten_cons, h1, List.take_append_drop]
        · intro β hβ
          rcases List.mem_cons.1 hβ with h0 | h0
          · subst h0
            refine ⟨?_, ?_⟩
            · intro h0
              have hlen : (L.take s).length = s := by rw [List.length_take]; omega
              rw [h0, List.length_nil] at hlen
              omega
            · simp
          · exact h2 β h0
        · have hd : (L.drop s).length = L.length - s := List.length_drop ..
          rw [hd] at h3
          rw [List.length_cons, Nat.mul_succ]
          omega

/-- `blockH² = spacingD`. -/
theorem blockH_sq_eq (N : ℕ) : blockH N ^ 2 = spacingD N := by
  unfold blockH
  rw [Real.sq_sqrt]
  unfold spacingD
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- For `N ≥ 64`, `blockH N ≤ 1/2` (`N^{1/3} ≥ 4`). -/
theorem blockH_le_half (N : ℕ) (hN : 64 ≤ N) : blockH N ≤ 1/2 := by
  have hN0 : (64:ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (4:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
    have h64 : (4:ℝ) = (64:ℝ)^(1/3:ℝ) := by
      rw [show (64:ℝ) = (4:ℝ)^((3:ℕ):ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h64]
    exact Real.rpow_le_rpow (by norm_num) hN0 (by norm_num)
  have hD : spacingD N ≤ 1/4 := by
    unfold spacingD
    rw [show (-1/3:ℝ) = -(1/3) by norm_num, Real.rpow_neg (Nat.cast_nonneg N)]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  unfold blockH
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  norm_num
  linarith

/-- The step length is at most `blockH²`, hence at most `blockH/2` for `blockH ≤ 1/2`. -/
theorem stepLength_le_blockH_sq (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) :
    stepLength tuning N ≤ blockH N ^ 2 := by
  rw [blockH_sq_eq]
  have hD : 0 ≤ spacingD N := by
    unfold spacingD
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  unfold stepLength stepSide
  calc tuning.c₁ * (tuning.c₀ * spacingD N) ≤ tuning.c₀ * spacingD N :=
        mul_le_of_le_one_left (mul_nonneg ht.1.le hD) ht.2.2.2.1
    _ ≤ spacingD N := mul_le_of_le_one_left hD ht.2.1

theorem min_eq_of_le_le {t s x : ℝ} (h1 : min t x ≤ s) (h2 : s ≤ t) : min s x = min t x := by
  by_cases hxs : x ≤ s
  · rw [min_eq_right hxs, min_eq_right (hxs.trans h2)]
  · push Not at hxs
    have hmt : min t x = t := by
      rcases le_total t x with h' | h'
      · exact min_eq_left h'
      · rw [min_eq_right h'] at h1
        linarith
    rw [hmt] at h1 ⊢
    rw [min_eq_left hxs.le]
    exact (le_antisymm h1 h2).symm

/-- LE4 (finding S2): a block of consecutive steps of `shortIntervals tuning N t` consists of steps
of `shortIntervals tuning N s` for `s` the end of the block. -/
theorem block_steps_mem (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t)
    (β : List (ℝ × ℝ)) (hβ : β ≠ []) (hinf : β <:+: shortIntervals tuning N t) :
    (β.getLast?.getD (0,0)).2 ≤ t ∧ ∀ ab ∈ β, ab ∈ shortIntervals tuning N (β.getLast?.getD (0,0)).2 := by
  have hbnd := shortIntervals_bounds tuning ht N hN t ht0
  have hsub : ∀ ab ∈ β, ab ∈ shortIntervals tuning N t := fun ab h => hinf.subset h
  have hlast : (β.getLast?.getD (0,0)) ∈ β := by
    rw [List.getLast?_eq_some_getLast hβ, Option.getD_some]
    exact List.getLast_mem hβ
  have hab : ∀ ab ∈ β, ab.1 ≤ ab.2 := fun ab h => (hbnd ab (hsub ab h)).2.1
  have hmono := chain_last_ge β hβ ((shortIntervals_chain tuning N t).infix hinf) hab
  have hst : (β.getLast?.getD (0,0)).2 ≤ t := (hbnd _ (hsub _ hlast)).2.2
  set s := (β.getLast?.getD (0,0)).2 with hs
  refine ⟨hst, fun ab hab_mem => ?_⟩
  have hend : ab.2 ≤ s := hmono ab hab_mem
  obtain ⟨j, hj, hab_eq⟩ := (mem_shortIntervals_iff tuning N t ab).1 (hsub ab hab_mem)
  have hℓ : 0 < stepLength tuning N := stepLength_pos_valid tuning ht hN
  set ℓ := stepLength tuning N with hℓdef
  have hjt : (j:ℝ) < t/ℓ := Nat.lt_ceil.1 hj
  have hjℓ : (j:ℝ)*ℓ < t := (lt_div_iff₀ hℓ).1 hjt
  have hlt : (j:ℝ)*ℓ < ((j:ℝ)+1)*ℓ := by nlinarith
  have hend' : min t (((j:ℝ)+1)*ℓ) ≤ s := by
    have h := hend
    rw [hab_eq] at h
    exact h
  have hmin2 : (j:ℝ)*ℓ < min t (((j:ℝ)+1)*ℓ) := lt_min hjℓ hlt
  have hjs : (j:ℝ)*ℓ < s := lt_of_lt_of_le hmin2 hend'
  have hjs' : j < ⌈s/ℓ⌉₊ := Nat.lt_ceil.2 ((lt_div_iff₀ hℓ).2 hjs)
  rw [mem_shortIntervals_iff]
  refine ⟨j, hjs', ?_⟩
  have e1 : min s ((j:ℝ)*ℓ) = min t ((j:ℝ)*ℓ) := by
    rw [min_eq_right hjs.le, min_eq_right hjℓ.le]
  have e2 : min s (((j:ℝ)+1)*ℓ) = min t (((j:ℝ)+1)*ℓ) := min_eq_of_le_le hend' hst
  rw [hab_eq, e1, e2]

/-- LE1 (`block_partition`, corrected count (S1)). -/
theorem block_partition (tuning : StepTuning) (ht : tuning.Valid) (T : ℝ) (hT : 0 ≤ T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T, ∃ blocks : List (List (ℝ × ℝ)),
      blocks.flatten = shortIntervals tuning N t ∧ (blocks.length:ℝ) ≤ (2*T+2)/blockH N ∧
      ∀ β ∈ blocks, β ≠ [] ∧ (β.getLast?.getD (0,0)).2-(β.head?.getD (0,0)).1 ≤ blockH N := by
  refine ⟨64, fun N hN t ht_mem => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hHpos : 0 < blockH N := by
    unfold blockH
    refine Real.sqrt_pos.2 ?_
    unfold spacingD
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hHle : blockH N ≤ 1/2 := blockH_le_half N hN
  have hℓ : 0 < stepLength tuning N := stepLength_pos_valid tuning ht hN1
  have hℓH2 : stepLength tuning N ≤ blockH N ^ 2 := stepLength_le_blockH_sq tuning ht N
  have hℓH : stepLength tuning N ≤ blockH N / 2 := by nlinarith
  have ht0 : 0 ≤ t := ht_mem.1
  have hTt : t ≤ T := ht_mem.2
  set H := blockH N with hHdef
  set ℓ := stepLength tuning N with hℓdef
  have hH2 : 2 ≤ H/ℓ := by rw [le_div_iff₀ hℓ]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ⌊H/ℓ⌋₊ = s := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [← hs]
    exact Nat.le_floor (by norm_num; linarith)
  have hsH : (s:ℝ) ≤ H/ℓ := by
    rw [← hs]
    exact Nat.floor_le (div_pos hHpos hℓ).le
  have hsℓ : (s:ℝ) * ℓ ≤ H := by
    have h := hsH
    rwa [le_div_iff₀ hℓ] at h
  have hsl : H ≤ 2*s*ℓ := by
    have h1 : H/ℓ < (s:ℝ) + 1 := by
      have := Nat.lt_floor_add_one (H/ℓ)
      rw [hs] at this
      exact this
    have h2 : H/ℓ ≤ 2*s := by linarith
    have h3 := (div_le_iff₀ hℓ).1 h2
    linarith
  have hLlen : (shortIntervals tuning N t).length = ⌈t/ℓ⌉₊ := by
    rw [shortIntervals_eq, List.length_map, List.length_range]
  obtain ⟨blocks, hflat, hblk, hcnt⟩ := chunk_list s hs1 _ (shortIntervals tuning N t) le_rfl
  rw [hLlen] at hcnt
  refine ⟨blocks, hflat, ?_, ?_⟩
  · have hc : (blocks.length:ℝ) * s ≤ (⌈t/ℓ⌉₊:ℝ) + s := by
      have h' : ((s * blocks.length : ℕ):ℝ) ≤ ((⌈t/ℓ⌉₊ + s : ℕ):ℝ) := by exact_mod_cast hcnt
      push_cast at h'
      linarith [h']
    have hm : (⌈t/ℓ⌉₊:ℝ) * ℓ < t + ℓ := by
      have h := Nat.ceil_lt_add_one (div_nonneg ht0 hℓ.le)
      calc (⌈t/ℓ⌉₊:ℝ) * ℓ < (t/ℓ+1)*ℓ := mul_lt_mul_of_pos_right h hℓ
        _ = t + ℓ := by field_simp
    have e1 : (blocks.length:ℝ) * H ≤ (blocks.length:ℝ) * (2*s*ℓ) :=
      mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg _)
    have e2 : 2*ℓ*((blocks.length:ℝ)*s) ≤ 2*ℓ*((⌈t/ℓ⌉₊:ℝ) + s) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have hk : (blocks.length:ℝ) * H ≤ 2*T+2 := by nlinarith
    rw [le_div_iff₀ hHpos]
    linarith
  · intro β hβ
    obtain ⟨hne, hlen⟩ := hblk β hβ
    have hinf : β <:+: shortIntervals tuning N t := by
      have := List.infix_of_mem_flatten hβ
      rw [hflat] at this
      exact this
    refine ⟨hne, ?_⟩
    have hc := (shortIntervals_chain tuning N t).infix hinf
    have hsp := chain_span_le ℓ β hne hc
      (fun ab hab => shortIntervals_step_le tuning ht N hN1 t ab (hinf.subset hab))
    have hl : (β.length:ℝ) ≤ s := by exact_mod_cast hlen
    calc (β.getLast?.getD (0,0)).2-(β.head?.getD (0,0)).1 ≤ (β.length:ℝ) * ℓ := hsp
      _ ≤ s * ℓ := mul_le_mul_of_nonneg_right hl hℓ.le
      _ ≤ H := hsℓ

end RepulsiveChaos.BlockTestSplit
