module
public import RepulsiveChaos.Blocks.Bumps.Family
public import RepulsiveChaos.Blocks.Entries.Prefix

/-! # Part BE, activation times (BS4). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

theorem mem_blockActive_iff' (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i : Fin N) :
    i ∈ blockActive b es u ↔ i ∈ initialBlockSet b ∨ ∃ e ∈ es, e.time ≤ u ∧ i ∈ e.labels := by
  unfold blockActive
  rw [mem_activePrefix_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨e, ⟨he, hu⟩, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hu, hi⟩
  · rintro (h | ⟨e, he, hu, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, ⟨he, hu⟩, hi⟩

theorem mono_blockActive {u v : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N)) {i : Fin N}
    (h : i ∈ blockActive b es u) (huv : u ≤ v) : i ∈ blockActive b es v := by
  rw [mem_blockActive_iff'] at h ⊢
  rcases h with h | ⟨e, he, hue, hi⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, he, hue.trans huv, hi⟩

/-- (BS4) Activation: for `u ∈ [0,len]`, `i ∈ B u ↔ i ∈ B len ∧ a_i ≤ u`, and `a_i ∈ [0,len]`. -/
theorem mem_blockActive_iff_enterMoment' (b : PhysicalBlock N) (es : List (GroupEntry N)) (hv : EntryTraceValid b es)
    (hlen : 0 ≤ b.len) (i : Fin N) :
    enterMoment b es i ∈ Icc 0 b.len ∧
    ∀ u ∈ Icc 0 b.len, (i ∈ blockActive b es u ↔ i ∈ blockActive b es b.len ∧ enterMoment b es i ≤ u) := by
  set ts : Set ℝ := {b.len} ∪ {t | (t = 0 ∧ i ∈ initialBlockSet b) ∨ ∃ e ∈ es, t = e.time ∧ i ∈ e.labels} with hts
  have hE : {t : ℝ | ∃ e ∈ es, t = e.time ∧ i ∈ e.labels}.Finite := by
    apply Set.Finite.subset ((es.toFinset.finite_toSet).image (fun e : GroupEntry N => e.time))
    rintro t ⟨e, he, rfl, -⟩
    exact ⟨e, by simpa using he, rfl⟩
  have h2 : {t : ℝ | (t = 0 ∧ i ∈ initialBlockSet b) ∨ ∃ e ∈ es, t = e.time ∧ i ∈ e.labels}.Finite := by
    refine ((Set.finite_singleton (0:ℝ)).union hE).subset ?_
    rintro t (⟨h0, -⟩ | h)
    · exact Or.inl h0
    · exact Or.inr h
  have hfin : ts.Finite := (Set.finite_singleton _).union h2
  have hne : ts.Nonempty := ⟨b.len, Or.inl rfl⟩
  have ht₀ : sInf ts ∈ ts := hne.csInf_mem hfin
  have hle : ∀ t ∈ ts, sInf ts ≤ t := fun t ht => csInf_le hfin.bddBelow ht
  have hIcc : sInf ts ∈ Icc 0 b.len := by
    rcases ht₀ with h | h
    · rw [Set.mem_singleton_iff] at h
      rw [h]; exact ⟨hlen, le_refl _⟩
    · rcases h with ⟨h0, -⟩ | ⟨e, he, het, -⟩
      · rw [h0]; exact ⟨le_refl _, hlen⟩
      · rw [het]; exact entry_time_mem b es hv e he
  have hB : ∀ t₀ : ℝ, t₀ ∈ ts → t₀ ≠ b.len → i ∈ blockActive b es t₀ := by
    intro t₀ h hne'
    rcases h with h | h
    · exact absurd h hne'
    · rcases h with ⟨h0, hi⟩ | ⟨e, he, het, hi⟩
      · exact (mem_blockActive_iff' b es t₀ i).2 (Or.inl hi)
      · exact (mem_blockActive_iff' b es t₀ i).2 (Or.inr ⟨e, he, het.symm.le, hi⟩)
  have hlow : ∀ x ∈ ({b.len} ∪ {u ∈ Icc 0 b.len | i ∈ blockActive b es u} : Set ℝ), sInf ts ≤ x := by
    intro x hx
    rcases hx with hx | ⟨hx, hi⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hle _ (Or.inl rfl)
    · rcases (mem_blockActive_iff' b es x i).1 hi with h | ⟨e, he, hex, hie⟩
      · exact (hle 0 (Or.inr (Or.inl ⟨rfl, h⟩))).trans hx.1
      · exact (hle e.time (Or.inr (Or.inr ⟨e, he, rfl, hie⟩))).trans hex
  have hEM : enterMoment b es i = sInf ts := by
    unfold enterMoment
    apply IsLeast.csInf_eq
    constructor
    · by_cases hl : sInf ts = b.len
      · exact Or.inl hl
      · exact Or.inr ⟨hIcc, hB _ ht₀ hl⟩
    · intro x hx
      exact hlow x hx
  have hEMI : enterMoment b es i ∈ Icc 0 b.len := by rw [hEM]; exact hIcc
  refine ⟨hEMI, fun u hu => ⟨fun hi => ?_, fun ⟨hl2, hle'⟩ => ?_⟩⟩
  · refine ⟨mono_blockActive b es hi hu.2, ?_⟩
    rw [hEM]
    exact hlow u (Or.inr ⟨hu, hi⟩)
  · rw [hEM] at hle'
    have hBt : i ∈ blockActive b es (sInf ts) := by
      by_cases hl : sInf ts = b.len
      · rw [hl]; exact hl2
      · exact hB _ ht₀ hl
    exact mono_blockActive b es hBt hle'

end RepulsiveChaos.BlockTestSplit
