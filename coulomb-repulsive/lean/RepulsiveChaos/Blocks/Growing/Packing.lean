module
public import RepulsiveChaos.Blocks.Pair
public import RepulsiveChaos.Blocks.ImpulseDefs
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Step.Geometry
public import RepulsiveChaos.Setting.Law

/-! Continued packing of a capped prefix (GB3-1, GB3-2). Upstream of `Blocks/Endgame`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Set Classical Filter Topology

/-- Hypotheses on a block with a trace, common to all consumers (moved from the blueprint plan). -/
structure PrefixCtx (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) {N : ℕ}
    (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop where
  fields : b.δ = δ ∧ b.σ = σ ∧ b.tuning = tuning ∧ b.C₀ = C₀ ∧ b.Cstar = Cstar ∧ b.m₀ = m₀
  data : RepulsiveData T pad Cdata cdata b.f
  good : b.initial ∈ goodInitial δ σ
  time : b.t₀ ∈ Icc 0 T ∧ b.t₀ + b.len ≤ T ∧ 0 ≤ b.len ∧ b.len ≤ blockH N
  poly : ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖ + ‖(blockPath b u i).2‖ ≤ (N:ℝ)^3
  trace : EntryTraceValid b es
  initCard : ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N
  groups : ∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀
  balls : ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
    ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3

/-- (GB3-1) `omitted ⊆ initialBlockSet ⊆ blockActive b es u`. -/
theorem omitted_subset_active {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) :
    b.omitted ⊆ initialBlockSet b ∧ initialBlockSet b ⊆ blockActive b es u := by
  constructor
  · intro i hi
    unfold initialBlockSet initialExceptional
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Or.inr ⟨i, Finset.mem_inter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, hi⟩⟩⟩
  · intro i hi
    unfold blockActive activePrefix
    rw [mem_foldl_union_iff]
    exact Or.inl hi

/-- The entry moment of label `j` lies in `[0, len]`, and before it `j` is inactive. -/
lemma gb_enter_bounds {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (j : Fin N)
    (hlen : 0 ≤ b.len) :
    0 ≤ enterMoment b es j ∧ enterMoment b es j ≤ b.len ∧
      ∀ s, 0 ≤ s → s < enterMoment b es j → j ∉ blockActive b es s := by
  have hbdd : BddBelow ({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u} : Set ℝ) := by
    refine ⟨0, ?_⟩
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact hlen
    · exact hx.1.1
  have hne : (({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u} : Set ℝ)).Nonempty :=
    ⟨b.len, Or.inl (Set.mem_singleton _)⟩
  have hmemlen : b.len ∈ ({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u} : Set ℝ) :=
    Or.inl (Set.mem_singleton _)
  refine ⟨le_csInf hne (fun x hx => ?_), csInf_le hbdd hmemlen, fun s hs hse hj => ?_⟩
  · rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hlen
    · exact hx.1.1
  · have hsl : s ≤ b.len := le_of_lt (lt_of_lt_of_le hse (csInf_le hbdd hmemlen))
    have hmem : s ∈ ({b.len} ∪ {u ∈ Icc 0 b.len | j ∈ blockActive b es u} : Set ℝ) :=
      Or.inr ⟨⟨hs, hsl⟩, hj⟩
    exact absurd (csInf_le hbdd hmem) (not_le.2 hse)

/-- Displacement of label `j` up to its entry moment: `‖x_j(s) - freePosition s j‖ ≤ C₀ H s` for `0 ≤ s ≤ e_j`. -/
lemma gb_disp_entry {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hlen : 0 ≤ b.len) (j : Fin N) :
    ∀ s, 0 ≤ s → s ≤ enterMoment b es j →
      ‖(blockPath b s j).1 - freePosition (blockInitial b) s j‖ ≤ b.C₀*blockH N*s := by
  obtain ⟨he0, hele, hbef⟩ := gb_enter_bounds b es j hlen
  intro s hs0 hse
  rcases hse.lt_or_eq with hlt | heq
  · exact regular_displacement b hg es hes s ⟨hs0, by linarith⟩ j (hbef s hs0 hlt)
  · rw [heq]
    rcases he0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp [freePosition, blockInitial]
    · have hcont1 : Continuous (fun s => (blockPath b s j).1) :=
        continuous_iff_continuousAt.2 fun u => (blockPath_pos_hasDeriv b hg j u).continuousAt
      have hcont2 : Continuous (fun s => freePosition (blockInitial b) s j) := by
        unfold freePosition; fun_prop
      have hcontD : Continuous (fun s => ‖(blockPath b s j).1 - freePosition (blockInitial b) s j‖) :=
        (hcont1.sub hcont2).norm
      have hcontL : Continuous (fun s : ℝ => b.C₀*blockH N*s) := by fun_prop
      have hT1 : Tendsto (fun s => ‖(blockPath b s j).1 - freePosition (blockInitial b) s j‖)
          (𝓝[<] (enterMoment b es j))
          (𝓝 ‖(blockPath b (enterMoment b es j) j).1
            - freePosition (blockInitial b) (enterMoment b es j) j‖) :=
        tendsto_nhdsWithin_of_tendsto_nhds (hcontD.tendsto _)
      have hT2 : Tendsto (fun s : ℝ => b.C₀*blockH N*s) (𝓝[<] (enterMoment b es j))
          (𝓝 (b.C₀*blockH N*enterMoment b es j)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (hcontL.tendsto _)
      have hev : ∀ᶠ s in 𝓝[<] (enterMoment b es j),
          ‖(blockPath b s j).1 - freePosition (blockInitial b) s j‖ ≤ b.C₀*blockH N*s := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact regular_displacement b hg es hes s ⟨hs.1.le, by linarith [hs.2, hele]⟩ j
          (hbef s hs.1.le hs.2)
      exact le_of_tendsto_of_tendsto hT1 hT2 hev

/-- The continued position of label `j` stays within `C₀ H len` of its free position on `[0, len]`. -/
lemma gb_cont_disp {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hlen : 0 ≤ b.len)
    (hC₀ : 0 ≤ b.C₀) (j : Fin N) (u : ℝ) (hu : u ∈ Icc 0 b.len) :
    ‖continuedPosition b es u j - freePosition (blockInitial b) u j‖ ≤ b.C₀*blockH N*b.len := by
  obtain ⟨he0, hele, -⟩ := gb_enter_bounds b es j hlen
  have hHnn : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hCH : 0 ≤ b.C₀*blockH N := mul_nonneg hC₀ hHnn
  by_cases hue : u ≤ enterMoment b es j
  · unfold continuedPosition
    rw [if_pos hue]
    have h1 := gb_disp_entry b hg es hes hlen j u hu.1 hue
    exact le_trans h1 (mul_le_mul_of_nonneg_left hu.2 hCH)
  · unfold continuedPosition
    rw [if_neg hue]
    have heq : (blockPath b (enterMoment b es j) j).1 + (u - enterMoment b es j) • (blockInitial b j).2
        - freePosition (blockInitial b) u j
        = (blockPath b (enterMoment b es j) j).1 - freePosition (blockInitial b) (enterMoment b es j) j := by
      unfold freePosition
      rw [sub_smul]; abel
    rw [heq]
    have h1 := gb_disp_entry b hg es hes hlen j (enterMoment b es j) he0 le_rfl
    exact le_trans h1 (mul_le_mul_of_nonneg_left hele hCH)

/-- (GB3-2) Continued packing (input of `mixed_impulse_bound`). -/
theorem continued_packing (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCfar : 0 < Cfar) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) :
    ∃ Cocc : ℝ, 0 < Cocc ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
        ‖x - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3 := by
  refine ⟨Cfar, hCfar, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (C₀/8))
  refine ⟨N₀, fun N hN hN2 b es hc t ht u hu x => ?_⟩
  have hNR : Real.exp (C₀/8) ≤ (N:ℝ) := le_trans hN₀ (by exact_mod_cast hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hC8 : C₀ ≤ 8*logScale N := by
    unfold logScale
    have hpos : (0:ℝ) < 2*N := by linarith
    have hlog : C₀/8 ≤ Real.log (2*N) := by
      rw [Real.le_log_iff_exp_le hpos]; linarith
    linarith
  have hg : b.initial ∈ goodInitial b.δ b.σ := by
    rw [hc.fields.1, hc.fields.2.1]; exact hc.good
  have hCb : b.C₀ = C₀ := hc.fields.2.2.2.1
  have hC0 : 0 ≤ b.C₀ := by rw [hCb]; exact hC₀.le
  have hlen0 : 0 ≤ b.len := hc.time.2.2.1
  have hlenH : b.len ≤ blockH N := hc.time.2.2.2
  have hu' : u ∈ Icc 0 b.len := ⟨hu.1, le_trans hu.2 ht.2⟩
  have hsp : 0 ≤ spacingD N := by unfold spacingD; exact Real.rpow_nonneg hNpos.le _
  have hdisp : ∀ j, ‖continuedPosition b es u j - freePosition (blockInitial b) u j‖ ≤ 8*groupRadius N := by
    intro j
    refine le_trans (gb_cont_disp b hg es hc.trace hlen0 hC0 j u hu') ?_
    have hHH : blockH N * blockH N = spacingD N := Real.mul_self_sqrt hsp
    have hHnn : 0 ≤ blockH N := Real.sqrt_nonneg _
    calc b.C₀*blockH N*b.len ≤ b.C₀*blockH N*blockH N :=
          mul_le_mul_of_nonneg_left hlenH (mul_nonneg hC0 hHnn)
      _ = b.C₀*spacingD N := by rw [mul_assoc, hHH]
      _ ≤ 8*logScale N*spacingD N := by rw [hCb]; exact mul_le_mul_of_nonneg_right hC8 hsp
      _ = 8*groupRadius N := by unfold groupRadius; ring
  have hsub : Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
      ‖x - continuedPosition b es u j‖ ≤ 2*groupRadius N) ⊆
      Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, fun hom => hj.2.1 ((omitted_subset_active b es u).1 hom), ?_⟩
    have h1 : freePosition (blockInitial b) u j - x
        = (freePosition (blockInitial b) u j - continuedPosition b es u j)
          + (continuedPosition b es u j - x) := by abel
    have hx := hj.2.2
    rw [h1]
    calc _ ≤ ‖freePosition (blockInitial b) u j - continuedPosition b es u j‖
          + ‖continuedPosition b es u j - x‖ := norm_add_le _ _
      _ ≤ 8*groupRadius N + 2*groupRadius N := by
          apply add_le_add
          · rw [norm_sub_rev]; exact hdisp j
          · rw [norm_sub_rev]; exact hx
      _ = 10*groupRadius N := by ring
  have hcard : ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
      ‖x - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card : ℝ) ≤
      ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hcard (hc.balls u ⟨hu.1, le_trans hu.2 (le_trans ht.2 hlenH)⟩ x)
