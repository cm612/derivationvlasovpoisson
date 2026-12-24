module
public import RepulsiveChaos.Blocks.Growing.Induction
public import RepulsiveChaos.Blocks.Selection
public import RepulsiveChaos.Blocks.Entries.Induction
public import RepulsiveChaos.Blocks.Entries.Prefix
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Step.Rest.StepTransfer

/-! Glue of `growing_block_test` (plan `BlockEndSplit.lean`, Section G): launch event, deterministic block, full and projected statements.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- (GE1) Unfolding of the block of the statement. -/
theorem block_mk_facts {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (Z : Config N) (t₀ t₁ : ℝ) (tuning : StepTuning)
    (C₀ Cstar : ℝ) (m₀ : ℕ) (omitted : Finset (Fin N)) :
    let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
    blockInitial b = particleFlow δ σ t₀ Z ∧
    initialBlockSet b = initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted ∧
    (∀ u, blockPath b u = particleFlow δ σ (t₀+u) Z) ∧ b.len = t₁-t₀ ∧ t₀+b.len = t₁ ∧
    (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) := by
  dsimp only
  have hbI : blockInitial (⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩ : PhysicalBlock N)
      = particleFlow δ σ t₀ Z := by
    show particleFlow δ σ (t₀ + 0) Z = particleFlow δ σ t₀ Z
    rw [add_zero]
  refine ⟨hbI, ?_, fun u => rfl, rfl, by ring, ?_⟩
  · unfold initialBlockSet
    rw [hbI]
  · intro i hi
    have hi' := hi
    unfold initialBlockSet at hi'
    rw [hbI] at hi' ⊢
    simp only [initialExceptional, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
      Finset.not_nonempty_iff_eq_empty] at hi'
    exact hi'.1

/-- (GE2) Sizes of the entered groups: every entry of a valid trace has at most `m₀` labels. -/
theorem entry_labels_card_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hgroups : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀) :
    ∀ e ∈ es, e.labels.card ≤ b.m₀ := by
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨-, -, hlab, htrig, -, -⟩ := hes.1 l hl
  have hlab' : (es[l]).labels = launchGroup b.δ (blockInitial b) (causeLabel (es[l]).cause) := hlab
  have hnot : causeLabel (es[l]).cause ∉ initialBlockSet b := by
    intro hin
    apply causeLabel_not_mem_of_triggered b (activePrefix b (es.take l)) (es[l]).time (es[l]).cause htrig
    rw [mem_activePrefix_iff]
    exact Or.inl hin
  rw [hlab']
  exact hgroups _ hnot

/-- (GE3) The initial set is within the budget. -/
theorem init_card_le_budget {N : ℕ} (b : PhysicalBlock N) (hCs : (b.m₀:ℝ)+2 ≤ b.Cstar)
    (h : ((initialBlockSet b).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale b.δ N) :
    (initialBlockSet b).card ≤ blockBudget b := by
  have hp : 0 ≤ likelihoodScale b.δ N := by unfold likelihoodScale; positivity
  have h1 : ((1+b.m₀:ℕ):ℝ)*likelihoodScale b.δ N ≤ b.Cstar * likelihoodScale b.δ N := by
    push_cast
    have : (1 + (b.m₀:ℝ)) ≤ b.Cstar := by linarith
    exact mul_le_mul_of_nonneg_right this hp
  have h2 : ((initialBlockSet b).card:ℝ) ≤ ((blockBudget b : ℕ):ℝ) :=
    h.trans (h1.trans (Nat.le_ceil _))
  exact_mod_cast h2

/-- (GE4) Monotonicity of `SampleGood` in the constants. -/
theorem sampleGood_mono {N : ℕ} (δ c C c' C' : ℝ) (μ : Measure (Config N)) (G : Set (Config N))
    (hC : 0 ≤ C) (h : SampleGood δ c C μ G) (hc : c' ≤ c) (hCC : C ≤ C') : SampleGood δ c' C' μ G := by
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
  have h1 : Real.exp (-c * likelihoodScale δ N) ≤ Real.exp (-c' * likelihoodScale δ N) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hc hp
    linarith
  exact mul_le_mul hCC h1 (Real.exp_nonneg _) (hC.trans hCC)

/-- (GE5) Transfer of one deterministic-time test to the law at time `0` (from `transferred_tests`, `K = 0`, `times = {t₀}`). -/
theorem flow_transfer_single (δ σ T pad Cdata cdata B a : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (ha : B+3 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ G₀ : Set (Config N),
        SampleGood δ a 1 (productLaw f t₀ N) G₀ →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
          ∀ Z ∈ G, t₀ ≤ stopTime δ σ T B f Z → particleFlow δ σ t₀ Z ∈ G₀ := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨C, c, hC, hc, N₀, htt⟩ := transferred_tests δ σ T pad Cdata cdata B a 0 hδ hδ' hσ hσ1 hB ha
  refine ⟨C, c, hC, hc, N₀, ?_⟩
  intro f hf N hN hN2 t₀ ht₀ G₀ hG₀
  obtain ⟨A, hA⟩ : ∃ A : Set (ℝ × Config N), A = Prod.fst ⁻¹' {t₀} ∩ Prod.snd ⁻¹' G₀ᶜ := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact (measurable_fst (measurableSet_singleton t₀)).inter (measurable_snd hG₀.1.compl)
  have hslice : ∀ t ∈ Icc 0 T, productLaw f t N {Z | (t,Z) ∈ A} ≤
      ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
    intro t _
    by_cases htt0 : t = t₀
    · rw [htt0]
      have hset : {Z | (t₀, Z) ∈ A} = G₀ᶜ := by
        ext Z; simp [hA]
      rw [hset]
      simpa using hG₀.2
    · have hset : {Z | (t, Z) ∈ A} = ∅ := by
        ext Z; simp [hA, htt0]
      rw [hset, measure_empty]
      exact zero_le
  obtain ⟨G, hG, hGprop⟩ := htt f hf N hN hN2 {t₀}
    (by intro t ht; rw [Finset.mem_singleton.mp ht]; exact ht₀) (by simp) A hAm hslice
  refine ⟨G ∩ goodInitial δ σ, StepRest.sampleGood_inter_goodInitial (by omega) hσ hσ1 hf hG,
    Set.inter_subset_right, ?_⟩
  intro Z hZ hstop
  by_contra hn
  have hnot := (hGprop Z hZ.1).1 t₀ (Finset.mem_singleton_self t₀) hstop
  apply hnot
  rw [hA]
  exact ⟨rfl, hn⟩

/-- (GB1) `launch_event_transfer`: launch properties at deterministic times, transferred to the law at time `0`. -/
theorem launch_event_transfer (δ σ T pad Cdata cdata B : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∃ Cfar C c : ℝ, 0 < Cfar ∧ 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₀ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N),
            (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
            ((initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
            (∀ i, ‖(particleFlow δ σ t₀ Z i).1‖+‖(particleFlow δ σ t₀ Z i).2‖ ≤ N) ∧
            ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
              ((Finset.univ.filter (fun i => i ∉ omitted ∧
                ‖freePosition (particleFlow δ σ t₀ Z) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3 := by
  obtain ⟨m₀, hm₀, hL⟩ := launch_group_test δ T pad Cdata cdata hδ hδ'
  obtain ⟨Cfar, hCfar, N₁, hN₁⟩ := hL (B+4) (by linarith)
  obtain ⟨C, c, hC, hc, N₂, hT⟩ := flow_transfer_single δ σ T pad Cdata cdata B (B+4) hδ hδ' hσ hσ' hB (by linarith)
  refine ⟨m₀, hm₀, Cfar, C, c, hCfar, hC, hc, max N₁ N₂, ?_⟩
  intro f hf N hN hN2 t₀ ht₀
  obtain ⟨G₀, hG₀, hL'⟩ := hN₁ f hf N ((le_max_left _ _).trans hN) hN2 t₀ ht₀
  obtain ⟨G, hG, hGgood, hGstop⟩ := hT f hf N ((le_max_right _ _).trans hN) hN2 t₀ ht₀ G₀ hG₀
  refine ⟨G, hG, hGgood, fun Z hZ hstop => ?_⟩
  exact hL' _ (hGstop Z hZ hstop)

/-- (GE6) The cap on all times, from the induction step. -/
theorem cap_of_step {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hCs : (b.m₀:ℝ)+2 ≤ b.Cstar) (hinit : ((initialBlockSet b).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale b.δ N)
    (hgroups : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀)
    (hstep : ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
      (activePrefix b (es.take l)).card+b.m₀ ≤ blockBudget b) :
    ∀ t, (blockActive b es t).card ≤ blockBudget b :=
  cap_all_times b es hes (blockBudget b)
    (cap_induction b es b.m₀ (blockBudget b) (entry_labels_card_le b es hes hgroups)
      (init_card_le_budget b hCs hinit) hstep)

/-- (GB6') The deterministic block, given the launch properties of `particleFlow δ σ t₀ Z`. -/
theorem block_from_launch (δ σ T pad Cdata cdata B : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C γ C₀ Cstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ omitted : Finset (Fin N),
      ((initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N →
      (∀ i, ‖(particleFlow δ σ t₀ Z i).1‖+‖(particleFlow δ σ t₀ Z i).2‖ ≤ N) →
      (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
        ‖freePosition (particleFlow δ σ t₀ Z) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
      ∃ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
        EntryTraceValid b es ∧
        ∀ t ∈ Icc 0 b.len,
          (blockActive b es t).card ≤ blockBudget b ∧
          mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
            C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  obtain ⟨C, γ, C₀, Cstar, hC, hγ, hC₀, hCs, N₀, hcb⟩ :=
    capped_bounds δ σ T pad Cdata cdata B χ hχ tuning ht hδ hδ' hσ hσ' hB m₀ hm₀ Cfar hCfar
  have hCs0 : 0 < Cstar := by
    have : (0:ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith
  refine ⟨C, γ, C₀, Cstar, hC, hγ, hC₀, hCs0, N₀, ?_⟩
  intro f hf N hN hN2 t₀ t₁ ht₀ ht₁ hlenH Z hZ omitted hcardI hbound hballs
  set b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩ with hb
  obtain ⟨hbI, hIB, -, -, -, hgr⟩ := block_mk_facts δ σ f Z t₀ t₁ tuning C₀ Cstar m₀ omitted
  have hbI' : blockInitial b = particleFlow δ σ t₀ Z := hbI
  have hIB' : initialBlockSet b = initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted := hIB
  have hgr' : ∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀ := hgr
  have hcardI' : ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N := by
    rw [hIB']; exact hcardI
  have hlen0 : 0 ≤ b.len := by
    show 0 ≤ t₁ - t₀; linarith [ht₁.1]
  have hlenH' : b.len ≤ blockH N := by
    show t₁ - t₀ ≤ blockH N; exact hlenH
  have hcb' := hcb f hf N hN hN2 b rfl rfl rfl rfl rfl rfl rfl hZ ht₀
    (by show t₀ + (t₁ - t₀) ≤ T; linarith [ht₁.2]) hlen0 hlenH' hcardI' hgr'
    (by rw [hbI']; exact hbound) (by rw [hbI']; exact hballs)
  obtain ⟨es, hes, -⟩ := construct_entries b hN2 hZ (by show 0 < σ; exact hσ)
    (by show σ < 1; linarith) hC₀ hlen0 hlenH'
  obtain ⟨partI, partII⟩ := hcb' es hes
  have hcap := cap_of_step b es hes hCs hcardI' hgr' partI
  refine ⟨es, hes, fun t ht => ⟨hcap t, partII (fun s _ => hcap s) t ht⟩⟩

/-- (GB7) `growing_block_test_full`. -/
theorem growing_block_test_full (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar Cfar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧ 0 < Cfar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) ∧
            (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
              ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  obtain ⟨m₀, hm₀, Cfar, C₁, c, hCfar, hC₁, hc, N₁, hL⟩ :=
    launch_event_transfer δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB
  obtain ⟨C₂, γ, C₀, Cstar, hC₂, hγ, hC₀, hCs, N₂, hBF⟩ :=
    block_from_launch δ σ T pad Cdata cdata B χ hχ tuning ht hδ hδ' hσ hσ' hB m₀ hm₀ Cfar hCfar
  refine ⟨max C₁ C₂, c, γ, C₀, Cstar, Cfar, lt_max_of_lt_left hC₁, hc, hγ, hC₀, hCs, hCfar,
    m₀, max N₁ N₂, hm₀, ?_⟩
  intro f hf N hN hN2 t₀ t₁ ht₀ ht₁ hlenH
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨G, hG, hGgood, hGstop⟩ := hL f hf N hN₁ hN2 t₀ ht₀
  refine ⟨G, sampleGood_mono δ c C₁ c (max C₁ C₂) _ G hC₁.le hG le_rfl (le_max_left _ _),
    hGgood, fun Z hZ hstop => ?_⟩
  obtain ⟨omitted, -, h2, h3, h4⟩ := hGstop Z hZ ((ht₁.1).trans hstop)
  obtain ⟨es, hes, hcap⟩ := hBF f hf N hN₂ hN2 t₀ t₁ ht₀ ht₁ hlenH Z (hGgood hZ) omitted h2 h3 h4
  refine ⟨omitted, es, ?_⟩
  obtain ⟨hbI, -, -, -, -, hgr⟩ := block_mk_facts δ σ f Z t₀ t₁ tuning C₀ Cstar m₀ omitted
  have hbI' : blockInitial (⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩ : PhysicalBlock N)
      = particleFlow δ σ t₀ Z := hbI
  refine ⟨hes, hgr, ?_, ?_⟩
  · intro u hu x
    rw [hbI']
    exact h4 u hu x
  · intro t ht
    obtain ⟨c1, c2⟩ := hcap t ht
    refine ⟨c1, c2.trans ?_⟩
    have hp : 0 ≤ likelihoodScale δ N := by unfold likelihoodScale; positivity
    have hH : 0 ≤ blockH N := Real.sqrt_nonneg _
    have hθ : 0 ≤ (N:ℝ)^(-γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hp) hH) hθ

/-- (GB) `growing_block_test` (projection of `growing_block_test_full`). -/
theorem growing_block_test_from_full (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  obtain ⟨C, c, γ, C₀, Cstar, Cfar, hC, hc, hγ, hC₀, hCs, -, m₀, N₀, hm₀, hfull⟩ :=
    growing_block_test_full δ σ T pad Cdata cdata B χ hχ tuning ht hδ hδ' hσ hσ' hB
  refine ⟨C, c, γ, C₀, Cstar, hC, hc, hγ, hC₀, hCs, m₀, N₀, hm₀, ?_⟩
  intro f hf N hN hN2 t₀ t₁ ht₀ ht₁ hlenH
  obtain ⟨G, hG, hGg, hGs⟩ := hfull f hf N hN hN2 t₀ t₁ ht₀ ht₁ hlenH
  refine ⟨G, hG, hGg, fun Z hZ hstop => ?_⟩
  obtain ⟨omitted, es, hes, -, -, hcap⟩ := hGs Z hZ hstop
  exact ⟨omitted, es, hes, hcap⟩

end RepulsiveChaos.BlockTestSplit
