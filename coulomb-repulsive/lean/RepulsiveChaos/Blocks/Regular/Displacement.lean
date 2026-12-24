module
public import RepulsiveChaos.Blocks.Regular.Scale

/-! Displacement of regular labels (RG1). Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

lemma mem_foldl_union_iff {α : Type*} [DecidableEq α] (l : List (Finset α)) (I : Finset α) (x : α) :
    x ∈ l.foldl (· ∪ ·) I ↔ x ∈ I ∨ ∃ S ∈ l, x ∈ S := by
  induction l generalizing I with
  | nil => simp
  | cons S l ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro (h | ⟨T, hT, h⟩)
      · rcases Finset.mem_union.1 h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨S, List.mem_cons_self, h⟩
      · exact Or.inr ⟨T, List.mem_cons_of_mem _ hT, h⟩
    · rintro (h | ⟨T, hT, h⟩)
      · exact Or.inl (Finset.mem_union_left _ h)
      · rcases List.mem_cons.1 hT with rfl | hT'
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr ⟨T, hT', h⟩

/-- Active labels are monotone in time (for any entry list). -/
lemma blockActive_mono {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) {s u : ℝ}
    (hsu : s ≤ u) : blockActive b es s ⊆ blockActive b es u := by
  intro x hx
  unfold blockActive activePrefix at hx ⊢
  rw [mem_foldl_union_iff] at hx ⊢
  rcases hx with h | ⟨S, hS, hxS⟩
  · exact Or.inl h
  · right
    rw [List.mem_map] at hS
    obtain ⟨e, he, rfl⟩ := hS
    rw [List.mem_filter] at he
    refine ⟨e.labels, ?_, hxS⟩
    rw [List.mem_map]
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨he.1, ?_⟩
    have h2 : e.time ≤ s := of_decide_eq_true he.2
    exact decide_eq_true (le_trans h2 hsu)

/-- (RG1) Displacement of a regular label (deterministic): if `j ∉ blockActive b es u`, `EntryTraceValid b es`, `0 ≤ u ≤ len`, then `j ∉ blockActive b es s` for `s ≤ u` (monotone), so `‖v_j(s)-v_j(0)‖ ≤ C₀ H`
and `‖x_j(u) - freePosition (blockInitial b) u j‖ = ‖∫_0^u (v_j(s) - v_j(0)) ds‖ ≤ C₀ H u ≤ C₀ H²` (`blockPath_regular`: `HasDerivAt` of the position is the velocity). -/
theorem regular_displacement {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (u : ℝ) (hu : u ∈ Icc 0 b.len) (j : Fin N)
    (hj : j ∉ blockActive b es u) :
    ‖(blockPath b u j).1-freePosition (blockInitial b) u j‖ ≤ b.C₀*blockH N*u := by
  obtain ⟨hu0, hul⟩ := hu
  have hg' : ∃ γ : ℝ → Config N, IsEntireTrajectory b.δ b.σ b.initial γ := hg
  have hpf : ∀ s : ℝ, blockPath b s = (Classical.choose hg') (b.t₀ + s) := by
    intro s
    unfold blockPath
    simp only [particleFlow, dif_pos hg]
  have hd := (Classical.choose_spec hg').2.2
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s => (blockPath b s j).1) ((blockPath b s j).2) s := by
    intro s
    have h1 : HasDerivAt (Classical.choose hg')
        (field b.δ b.σ ((Classical.choose hg') (b.t₀ + s))) (b.t₀ + s) := hd (b.t₀ + s)
    have h2 : HasDerivAt (fun s => (Classical.choose hg') (b.t₀ + s))
        (field b.δ b.σ ((Classical.choose hg') (b.t₀ + s))) s :=
      h1.comp_const_add b.t₀ s
    have h3 := hasDerivAt_pi.1 h2 j
    have h4 := (hasFDerivAt_fst).comp_hasDerivAt s h3
    have hfun : (fun s => (blockPath b s j).1) = fun s => (Classical.choose hg' (b.t₀ + s) j).1 := by
      funext s'
      rw [hpf s']
    rw [hfun, hpf s]
    exact h4
  have hvel : ∀ s ∈ Icc 0 u, ‖(blockPath b s j).2 - (blockInitial b j).2‖ ≤ b.C₀*blockH N := by
    intro s hs
    have hsj : j ∉ blockActive b es s := fun h => hj (blockActive_mono b es hs.2 h)
    exact hes.2.1 s ⟨hs.1, le_trans hs.2 hul⟩ j hsj
  let F : ℝ → Pos := fun s => (blockPath b s j).1 - s • (blockInitial b j).2
  have hF : ∀ s ∈ Icc 0 u, HasDerivWithinAt F ((blockPath b s j).2 - (blockInitial b j).2)
      (Icc 0 u) s := by
    intro s _
    have h1 := (hderiv s).sub ((hasDerivAt_id s).smul_const (blockInitial b j).2)
    have h2 : HasDerivAt F ((blockPath b s j).2 - (1:ℝ) • (blockInitial b j).2) s := h1
    convert h2.hasDerivWithinAt using 1
    simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F)
    (f' := fun s => (blockPath b s j).2 - (blockInitial b j).2) (s := Icc 0 u) (x := 0) (y := u)
    hF (fun s hs => hvel s hs) (convex_Icc 0 u) ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩
  have hdiff : (blockPath b u j).1 - freePosition (blockInitial b) u j = F u - F 0 := by
    have h0 : blockPath b 0 j = blockInitial b j := rfl
    simp only [F, freePosition, zero_smul, sub_zero, h0]
    abel
  rw [hdiff]
  calc ‖F u - F 0‖ ≤ b.C₀*blockH N * ‖u - 0‖ := hmv
    _ = b.C₀*blockH N*u := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu0]

end RepulsiveChaos
