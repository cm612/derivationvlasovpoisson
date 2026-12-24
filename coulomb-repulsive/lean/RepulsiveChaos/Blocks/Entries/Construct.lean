module
public import RepulsiveChaos.Blocks.Entries.Extend

/-! Proof of the frozen `construct_entries` (blueprint BLOCKS-PROOFS, EN8 and EN10): a prefix trace of
maximal length is terminal, and a terminal prefix trace is a complete `EntryTraceValid`.
Upstream of `Blocks/Selection.lean`, which states `construct_entries` and applies `construct_entries_proof`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

/-- (EN8) A valid prefix with no trigger on `[lastEntryTime es, len)` is a complete `EntryTraceValid`.
The hypothesis `0 < C₀` (as in the frozen `construct_entries`) is needed for the guard at time `0`. -/
theorem entryTraceValid_of_terminal {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hC₀ : 0 < b.C₀) (es : List (GroupEntry N))
    (h : PrefixTrace b es)
    (hterm : ∀ u ∈ Ico (lastEntryTime es) b.len, ∀ cause, ¬ entryTriggered b (activePrefix b es) u cause) :
    EntryTraceValid b es := by
  have hsorted := prefixTrace_sorted b es h
  have hcont : ∀ j, Continuous fun u => (blockPath b u j).2 := fun j =>
    continuous_snd.comp ((continuous_apply j).comp (blockPath_regular b hg).1)
  have hC : 0 ≤ b.C₀ * blockH N := mul_nonneg hC₀.le (Real.sqrt_nonneg _)
  -- no trigger strictly before the end of the block
  have hc3 : ∀ u ∈ Ico 0 b.len, ∀ cause, ¬ entryTriggered b (blockActive b es u) u cause := by
    intro u hu cause hc
    obtain ⟨k, hk, h1, h2, hfilt⟩ := time_split_filter u es hsorted
    have hB : blockActive b es u = activePrefix b (es.take k) := by
      unfold blockActive
      rw [hfilt]
    rw [hB] at hc
    rcases hk.lt_or_eq with hlt | heq
    · obtain ⟨-, -, -, -, -, c6⟩ := (prefixTrace_iff_steps b es).1 h k hlt
      have hk_mem : es[k] ∈ es.drop k := by
        rw [List.drop_eq_getElem_cons hlt]
        exact List.mem_cons_self
      have hlt_u : u < es[k].time := h2 _ hk_mem
      have hle_u : lastEntryTime (es.take k) ≤ u :=
        lastEntryTime_le_of_mem _ hu.1 h1
      exact c6 u ⟨hle_u, hlt_u⟩ cause hc
    · have h1' : ∀ e ∈ es, e.time ≤ u := by
        intro e he
        apply h1
        rw [heq, List.take_length]
        exact he
      rw [heq, List.take_length] at hc
      exact hterm u ⟨lastEntryTime_le_of_mem es hu.1 h1', hu.2⟩ cause hc
  -- guard before the end of the block
  have hg_lt : ∀ u ∈ Ico 0 b.len, ∀ j, j ∉ blockActive b es u →
      ‖(blockPath b u j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N := by
    intro u hu j hj
    by_contra hcon
    have hnt := hc3 u hu (.velocity j)
    simp only [entryTriggered] at hnt
    exact hnt ⟨hj, (not_le.1 hcon).le⟩
  have hclause2 : ∀ u ∈ Icc 0 b.len, ∀ j, j ∉ blockActive b es u →
      ‖(blockPath b u j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N := by
    intro u hu j hj
    rcases hu.2.lt_or_eq with hlt | heq
    · exact hg_lt u ⟨hu.1, hlt⟩ j hj
    · rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]
        simp [blockInitial, hC]
      · rw [heq] at hj ⊢
        have hlim : Tendsto (fun w => ‖(blockPath b w j).2 - (blockInitial b j).2‖)
            (𝓝[<] b.len) (𝓝 ‖(blockPath b b.len j).2 - (blockInitial b j).2‖) :=
          (((hcont j).sub continuous_const).norm.tendsto b.len).mono_left nhdsWithin_le_nhds
        apply le_of_tendsto hlim
        filter_upwards [Ioo_mem_nhdsLT (heq ▸ h0 : (0:ℝ) < b.len)] with w hw
        apply hg_lt w ⟨hw.1.le, hw.2⟩ j
        intro hmem
        exact hj ((blockActive_monotone_measurable b es h).2 w b.len hw.2.le hmem)
  unfold EntryTraceValid
  exact ⟨h, hclause2, hc3⟩

/-- Assembly of `construct_entries` (statement copied from `Blocks/Selection.lean`): a prefix trace of
maximal length (bounded by `N`, EN7) is terminal (EN6), hence complete (EN8); measurability and
monotonicity by EN9. -/
theorem construct_entries_proof {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) := by
  have hbdd : ∀ es : List (GroupEntry N), PrefixTrace b es → es.length ≤ N :=
    fun es h => prefixTrace_length_le b es h
  let M : Set ℕ := {n | ∃ es : List (GroupEntry N), PrefixTrace b es ∧ es.length = n}
  have hne : M.Nonempty := ⟨0, [], fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
  have hbd : BddAbove M := ⟨N, by
    rintro n ⟨es, h, rfl⟩
    exact hbdd es h⟩
  obtain ⟨es, hes, hlen_eq⟩ := Nat.sSup_mem hne hbd
  have hterm : ∀ u ∈ Ico (lastEntryTime es) b.len, ∀ cause,
      ¬ entryTriggered b (activePrefix b es) u cause := by
    rcases extend_trace b hg hlen es hes with hT | ⟨e, he⟩
    · exact hT
    · exfalso
      have hmem : (es ++ [e]).length ∈ M := ⟨es ++ [e], he, rfl⟩
      have hle := le_csSup hbd hmem
      simp only [List.length_append, List.length_singleton] at hle
      omega
  exact ⟨es, entryTraceValid_of_terminal b hg hC₀ es hes hterm, hbdd es hes,
    (blockActive_monotone_measurable b es hes).1, (blockActive_monotone_measurable b es hes).2⟩

end RepulsiveChaos
