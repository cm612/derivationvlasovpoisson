module
public import RepulsiveChaos.Blocks.Bumps.Separation
public import RepulsiveChaos.Blocks.Bumps.SumActive
public import RepulsiveChaos.Blocks.Bumps.SumPath
public import RepulsiveChaos.Blocks.Exterior

/-! # Part BE, triggers: entering labels miss the bumps (BS5) and the trigger is strictly inside and on the plateau (BS6).
Helper facts about the trace (launch groups of entries, active sets of prefixes, velocity guard of entering labels) and
the scale comparison `groupRadius N ≤ 100 H W` for large `N`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- The label set of a trace entry is the launch group of its cause label. -/
theorem labels_eq_launch (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (e : GroupEntry N) (he : e ∈ es) :
    e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  exact (hes.1 k hk).2.2.1

/-- Prefix active sets are unions of launch groups. -/
theorem prefix_closed (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (L : List (GroupEntry N)) (hL : ∀ e ∈ L, e ∈ es) (i j : Fin N)
    (hi : i ∈ activePrefix b L) (h : sameLaunchGroup b.δ (blockInitial b) i j) : j ∈ activePrefix b L := by
  rw [mem_activePrefix_iff] at hi ⊢
  rcases hi with hI | ⟨e, he, hie⟩
  · left
    unfold initialBlockSet initialExceptional at hI ⊢
    rw [Finset.mem_filter] at hI ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [launchGroup_eq_of_sameLaunch b.δ (blockInitial b) h]
    exact hI.2
  · right
    refine ⟨e, he, ?_⟩
    rw [labels_eq_launch b es hes e (hL e he)] at hie ⊢
    have hc : sameLaunchGroup b.δ (blockInitial b) (causeLabel e.cause) i := by
      unfold launchGroup at hie
      exact (Finset.mem_filter.1 hie).2
    have hcj := sameLaunchGroup_trans b.δ (blockInitial b) hc h
    unfold launchGroup
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩

/-- A prefix whose entries all occur by time `T` is contained in the active set at `T`. -/
theorem prefix_sub_active (b : PhysicalBlock N) (es : List (GroupEntry N)) (L : List (GroupEntry N))
    (hL : ∀ e ∈ L, e ∈ es) (T : ℝ) (hT : ∀ e ∈ L, e.time ≤ T) (x : Fin N)
    (hx : x ∈ activePrefix b L) : x ∈ blockActive b es T := by
  unfold blockActive
  rw [mem_activePrefix_iff] at hx ⊢
  rcases hx with hI | ⟨e, he, hxe⟩
  · exact Or.inl hI
  · exact Or.inr ⟨e, List.mem_filter.2 ⟨hL e he, decide_eq_true (hT e he)⟩, hxe⟩

/-- Entries before the `k`-th one have times at most the time of the `k`-th one. -/
theorem take_time_le (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (k : ℕ) (hk : k < es.length) : ∀ e ∈ es.take k, e.time ≤ (es[k]).time := by
  intro e he
  obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.1 he
  have hmk : m < k := by
    simp only [List.length_take] at hm
    omega
  have hmes : m < es.length := by omega
  rw [List.getElem_take] at hme
  have hs := (hes.1 k hk).2.2.2.2.1 m hmk hmes
  rw [← hme]
  exact hs

/-- Velocity guard of an entering label: before its entry time, `‖Δv‖ ≤ C₀ H` on the whole interval. -/
theorem guard_before (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hlen : 0 ≤ b.len) (l : Fin N) (u : ℝ) (hu : u < enterMoment b es l) :
    ∀ s ∈ Icc 0 u, ‖(blockPath b s l).2 - (blockInitial b l).2‖ ≤ b.C₀ * blockH N := by
  intro s hs
  have hA := mem_blockActive_iff_enterMoment' b es hes hlen l
  have hsl : s ∈ Icc 0 b.len := ⟨hs.1, le_trans (hs.2.trans hu.le) hA.1.2⟩
  apply hes.2.1 s hsl l
  intro hmem
  have h2 := ((hA.2 s hsl).1 hmem).2
  exact absurd (h2.trans hs.2) (not_le.2 hu)

/-- Continuity of the guard function along a block path. -/
theorem guard_closed {f : ℝ → ℝ} (hf : Continuous f) (a C : ℝ) (ha : 0 ≤ a) (h0 : f 0 ≤ C)
    (h : ∀ s ∈ Ico 0 a, f s ≤ C) : ∀ s ∈ Icc 0 a, f s ≤ C := by
  intro s hs
  rcases eq_or_lt_of_le ha with h0a | hpos
  · have hs0 : s = 0 := le_antisymm (by linarith [hs.2]) hs.1
    rw [hs0]
    exact h0
  · have hcl : closure (Ico 0 a) ⊆ {x | f x ≤ C} :=
      (isClosed_le hf continuous_const).closure_subset_iff.2 h
    rw [closure_Ico hpos.ne] at hcl
    exact hcl ⟨hs.1, hs.2⟩

/-- At time `0` the guard quantity vanishes. -/
theorem guard_at_zero (b : PhysicalBlock N) (l : Fin N) :
    ‖(blockPath b 0 l).2 - (blockInitial b l).2‖ = 0 := by
  simp [blockInitial]

/-- Encounter bump of a single entry (before its time). -/
theorem encounterBump_single (ψ : Pos → ℝ) (b : PhysicalBlock N) (e : GroupEntry N) (i j : Fin N)
    (hc : e.cause = EntryCause.encounter i j) (u : ℝ) (z : Phase) (hu : u < e.time) :
    encounterBump ψ b [e] u z = (bumpW b.δ N)^2 * bumpAt ψ b j u z := by
  simp [encounterBump, bumpAt, hc, hu]

/-- Continuity in time of the ungated bump along a block path. -/
theorem bumpAt_path_cont (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (j i : Fin N) :
    Continuous (fun u : ℝ => bumpAt ψ b j u (blockPath b u i)) := by
  have hsc := hψ.1.continuous
  have hcont := (blockPath_regular b hg).1
  have hx : Continuous (fun u => (blockPath b u i).1) := continuous_fst.comp ((continuous_apply i).comp hcont)
  have hv : Continuous (fun u => (blockPath b u i).2) := continuous_snd.comp ((continuous_apply i).comp hcont)
  have hxv : Continuous (fun u : ℝ => u • (blockPath b u i).2) := by fun_prop
  have h1 : Continuous (fun u : ℝ => ((blockH N * bumpW b.δ N)⁻¹) •
      ((blockPath b u i).1 - u • (blockPath b u i).2 - (blockInitial b j).1)) := by fun_prop
  have h2 : Continuous (fun u : ℝ => ((bumpW b.δ N)⁻¹) • ((blockPath b u i).2 - (blockInitial b j).2)) := by
    fun_prop
  unfold bumpAt
  exact Continuous.mul (hsc.comp h1) (hsc.comp h2)

/-- `blockH N = N^(-1/6)`. -/
theorem blockH_eq_rpow (N : ℕ) : blockH N = (N:ℝ)^(-1/6:ℝ) := by
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- The ratio `H / W` is the scale `N^{-(1/12 - δ/100)}`. -/
theorem blockH_div_bumpW (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    blockH N / bumpW δ N = (N:ℝ)^(-(1/12-δ/100)) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold bumpW
  rw [blockH_eq_rpow, ← Real.rpow_sub hNpos]
  congr 1
  ring

/-- The group radius is at most `100 H W` once `log(2N) (H/W) ≤ 100`. -/
theorem groupRadius_le_scale (δ : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (h : logScale N * (N:ℝ)^(-(1/12-δ/100)) ≤ 100) :
    groupRadius N ≤ 100 * blockH N * bumpW δ N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hWp : 0 < bumpW δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hWne : bumpW δ N ≠ 0 := hWp.ne'
  have hratio := blockH_div_bumpW δ N hN
  have hHn : 0 ≤ blockH N := by unfold blockH; exact Real.sqrt_nonneg _
  have hLH : logScale N * blockH N ≤ 100 * bumpW δ N := by
    have e1 : logScale N * blockH N = (logScale N * (blockH N / bumpW δ N)) * bumpW δ N := by
      rw [mul_assoc, div_mul_cancel₀ _ hWne]
    rw [e1, hratio]
    have := mul_le_mul_of_nonneg_right h hWp.le
    linarith
  unfold groupRadius
  rw [spacingD_eq_blockH_sq]
  calc logScale N * blockH N ^ 2 = (logScale N * blockH N) * blockH N := by ring
    _ ≤ (100 * bumpW δ N) * blockH N := mul_le_mul_of_nonneg_right hLH hHn
    _ = 100 * blockH N * bumpW δ N := by ring

/-- (BS5) Entering labels miss the remaining bumps: an encounter entry `e = (i,j)` with `l ∈ B len`, `l ∉ e.labels`,
`a_l < e.time` has `bumpAt ψ b j a_l (z_l a_l) = 0`. Route: the velocity guard on `[0, a_l]` (`guard_before`, closed by
`guard_closed`), the plateau identity (BE3(a)) for the one-entry list `[e]`, and `encounterBump_single`. -/
theorem bump_zero_at_entry (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ →
      0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        ∀ l ∈ blockActive b es b.len, l ∉ e.labels → enterMoment b es l < e.time →
          bumpAt ψ b j (enterMoment b es l) (blockPath b (enterMoment b es l) l) = 0 := by
  obtain ⟨N₁, hN₁⟩ := bump_separation_plateau δ C₀ hδ hδ' ψ hψ
  refine ⟨max N₁ 1, fun N hN b hδb hC0b hg hlen0 hlen es hes e he i j hc l hl hnot hlt => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hWp := (bump_scales_pos b hN1).1
  have hH0 : 0 ≤ b.C₀ * blockH N := by
    rw [hC0b]
    exact mul_nonneg hC₀.le (bump_scales_pos b hN1).2.le
  have hA := mem_blockActive_iff_enterMoment' b es hes hlen0 l
  have ha := hA.1
  have hguard : ∀ s ∈ Icc 0 (enterMoment b es l),
      ‖(blockPath b s l).2 - (blockInitial b l).2‖ ≤ b.C₀ * blockH N := by
    refine guard_closed (f := fun s => ‖(blockPath b s l).2 - (blockInitial b l).2‖)
      (((blockPath_snd_cont b hg l).sub continuous_const).norm) _ _ ha.1 ?_ ?_
    · rw [guard_at_zero b l]
      exact hH0
    · intro s hs
      exact guard_before b es hes hlen0 l s hs.2 s ⟨hs.1, le_rfl⟩
  have hpl := (hN₁ N hNN b hδb hC0b hg hlen es hes).1
  have hnsl : ¬ sameLaunchGroup b.δ (blockInitial b) l (causeLabel e.cause) := by
    rw [hc]
    show ¬ sameLaunchGroup b.δ (blockInitial b) l j
    intro hs
    apply hnot
    rw [trace_group hes e he i j hc]
    unfold launchGroup
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (sameLaunchGroup_equivalence b.δ (blockInitial b)).symm hs⟩
  have hsep := hpl e he (enterMoment b es l) ha l hguard hnsl
  rw [encounterBump_single ψ b e i j hc _ _ hlt] at hsep
  exact (mul_eq_zero.1 hsep).resolve_left (pow_ne_zero 2 hWp.ne')

/-- (BS6) The trigger lies strictly inside and on the plateau: for an encounter entry `e = (i,j)`: `0 < e.time`,
`a_i < e.time` and `bumpAt ψ b j e.time (z_i e.time) = 1`. Route: plateau (BE3(b)); `0 < e.time` by the launch edge at
time `0` (scale `groupRadius_le_scale`) and closure of prefixes under launch groups; `a_i < e.time` by the guard of the
label before its entry, the plateau vanishing (BE3(a)) and continuity. -/
theorem trigger_strict (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ →
      0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ e ∈ es, ∀ i j, e.cause = EntryCause.encounter i j →
        0 < e.time ∧ enterMoment b es i < e.time ∧ bumpAt ψ b j e.time (blockPath b e.time i) = 1 := by
  obtain ⟨N₁, hN₁⟩ := bump_separation_plateau δ C₀ hδ hδ' ψ hψ
  obtain ⟨N₂, hN₂⟩ := scale_small δ hδ hδ' 100 (by norm_num)
  refine ⟨max N₁ N₂, fun N hN b hδb hC0b hg hlen0 hlen es hes e he i j hc => ?_⟩
  have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hN1 : 1 ≤ N := hN2.1
  have hsc : logScale N * (N:ℝ)^(-(1/12-δ/100)) ≤ 100 := hN2.2.2
  have hWp := (bump_scales_pos b hN1).1
  have hpl := hN₁ N hNN b hδb hC0b hg hlen es hes
  have hsc2 : groupRadius N ≤ 100 * blockH N * bumpW b.δ N := by
    rw [hδb]
    exact groupRadius_le_scale δ N hN1 hsc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  obtain ⟨htime, -, -, htrig, -, -⟩ := hes.1 k hk
  rw [hc] at htrig
  have htrig' : i ∈ activePrefix b (es.take k) ∧ j ∉ activePrefix b (es.take k) ∧
      pairDist (blockPath b (es[k]).time) i j ≤ groupRadius N ∧
      pairSpeed (blockPath b (es[k]).time) i j ≤ bumpW b.δ N := htrig
  obtain ⟨hi_act, hj_not, hdist, hspd⟩ := htrig'
  have hA := mem_blockActive_iff_enterMoment' b es hes hlen0 i
  have hact_T : i ∈ blockActive b es (es[k]).time :=
    prefix_sub_active b es (es.take k) (fun x hx => List.mem_of_mem_take hx) _
      (take_time_le b es hes k hk) i hi_act
  have hle : enterMoment b es i ≤ (es[k]).time := ((hA.2 _ htime).1 hact_T).2
  have hpos : 0 < (es[k]).time := by
    rcases htime.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hdist hspd
      have hedge : launchGroupEdge b.δ (blockInitial b) i j := by
        unfold launchGroupEdge
        exact ⟨le_trans hdist hsc2, le_trans hspd (by linarith)⟩
      have hsame : sameLaunchGroup b.δ (blockInitial b) i j := Relation.ReflTransGen.single hedge
      exact hj_not (prefix_closed b es hes (es.take k) (fun x hx => List.mem_of_mem_take hx) i j hi_act hsame)
  have hplateau : bumpAt ψ b j (es[k]).time (blockPath b (es[k]).time i) = 1 := by
    have hB := hpl.2 (es[k]) (List.getElem_mem hk) i j hc
    unfold bumpAt
    rw [hδb, hB.1, hB.2, one_mul]
  have hlt : enterMoment b es i < (es[k]).time := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hzero : ∀ u ∈ Ico 0 (es[k]).time, bumpAt ψ b j u (blockPath b u i) = 0 := by
      intro u hu
      have hub : u ∈ Icc 0 b.len := ⟨hu.1, le_trans hu.2.le htime.2⟩
      have hguard : ∀ s ∈ Icc 0 u, ‖(blockPath b s i).2 - (blockInitial b i).2‖ ≤ b.C₀ * blockH N :=
        guard_before b es hes hlen0 i u (by rw [heq]; exact hu.2)
      have hnsl : ¬ sameLaunchGroup b.δ (blockInitial b) i (causeLabel (es[k]).cause) := by
        rw [hc]
        show ¬ sameLaunchGroup b.δ (blockInitial b) i j
        intro hs
        exact hj_not (prefix_closed b es hes (es.take k) (fun x hx => List.mem_of_mem_take hx) i j hi_act hs)
      have hsep := hpl.1 (es[k]) (List.getElem_mem hk) u hub i hguard hnsl
      rw [encounterBump_single ψ b (es[k]) i j hc u _ hu.2] at hsep
      exact (mul_eq_zero.1 hsep).resolve_left (pow_ne_zero 2 hWp.ne')
    have hcont := bumpAt_path_cont ψ hψ b hg j i
    have hcl : (es[k]).time ∈ closure (Ico 0 (es[k]).time) := by
      rw [closure_Ico hpos.ne]
      exact right_mem_Icc.2 htime.1
    have hcl2 := (isClosed_eq hcont continuous_const).closure_subset_iff.2
      (fun u hu => hzero u hu) hcl
    have h3 : bumpAt ψ b j (es[k]).time (blockPath b (es[k]).time i) = 0 := hcl2
    rw [hplateau] at h3
    norm_num at h3
  exact ⟨hpos, hlt, hplateau⟩

end RepulsiveChaos.BlockTestSplit
