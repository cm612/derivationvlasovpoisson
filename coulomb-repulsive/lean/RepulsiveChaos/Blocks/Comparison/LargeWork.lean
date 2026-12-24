module
public import RepulsiveChaos.Blocks.Comparison.Glue
public import RepulsiveChaos.Blocks.Growing.Launch

/-! Final assembly `large_work_test_from_blocks` (plan `BlockEndSplit.lean`, LW3): the block
partition, the growing block event on every endpoint pair, the block comparison (hypothesis
`hLW2`, the plan statement of `block_work_comparison`) and the exponent arithmetic.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

theorem head_getD_mem {β : List (ℝ × ℝ)} (hβ : β ≠ []) : (β.head?.getD (0,0)) ∈ β := by
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hβ
  simp

theorem last_getD_mem {β : List (ℝ × ℝ)} (hβ : β ≠ []) : (β.getLast?.getD (0,0)) ∈ β := by
  rw [List.getLast?_eq_some_getLast hβ, Option.getD_some]
  exact List.getLast_mem hβ

/-- The growing block event at `(t₀, t₁)`: the conclusion of `growing_block_test_full` for `Z`. -/
def blockEvent {N : ℕ} (δ σ T B C₀ Cstar Cfar Cg γ : ℝ) (m₀ : ℕ) (tuning : StepTuning)
    (f : ℝ → Phase → ℝ) (Z : Config N) (t₀ t₁ : ℝ) : Prop :=
  t₁ ≤ stopTime δ σ T B f Z → ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
    let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
    EntryTraceValid b es ∧
    (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) ∧
    (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
      ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) ∧
    ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b ∧
      mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
        Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)

/-- Combination of `block_abs_le` with the block comparison in the form produced by
`block_work_comparison`. -/
theorem block_abs_le' (x s Y A W P Q : ℝ) (hW : 0 ≤ W) (hY : 0 ≤ Y) (h1 : Y+|s| ≤ A)
    (h2 : |x-s| ≤ W*(Y+P+Q)) : |x| ≤ A+W*(A+P+Q) := by
  calc |x| ≤ A+W*(A+(P+Q)) := block_abs_le x s Y A W (P+Q) hW hY h1
        (le_of_le_of_eq h2 (by ring))
    _ = A+W*(A+P+Q) := by ring

/-- (LW3) `large_work_test` (library statement of `Blocks/Endgame.lean`), assembled from the block
statement `hLW2` (`block_work_comparison`, taken as a hypothesis). -/
theorem large_work_test_from_blocks (δ σ T pad Cdata cdata B Csize : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (hsize : 0 < Csize)
    (hLW2 : ∀ (m₀ : ℕ), 1 ≤ m₀ → ∀ (C₀ Cstar : ℝ), 0 < C₀ → 0 < Cstar → ∀ (Cfar : ℝ), 0 < Cfar →
      ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ →
      ∀ (β : List (ℝ × ℝ)) (t₀ len : ℝ), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
      (β.head?.getD (0,0)).1 = t₀ → (β.getLast?.getD (0,0)).2 = t₀+len →
      t₀ ∈ Icc 0 T → t₀+len ≤ T → 0 ≤ len → len ≤ blockH N →
      (∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)) →
      ∀ omitted : Finset (Fin N), ∀ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
        (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        EntryTraceValid b es → (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
        (∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
          Csize*likelihoodScale δ N) →
        |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
            blockSigned b es len (fun u => score f (t₀+u))| ≤
          C*(logScale N)^K*(mixedImpulse b es len+(blockBudget b:ℝ)^2*spacingD N*blockH N+
            (blockH N/spacingD N)*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N+
              (scatterS δ N)^3/bumpW δ N))) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower → (∀ t ∈ mesh, t ∈ Icc 0 T) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
        (∀ ab ∈ shortIntervals tuning N t,
          ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
            Csize*likelihoodScale δ N) →
        |largeWork χ δ σ t tuning f φ Z| ≤ C*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  obtain ⟨Cg, cG, γg, C₀, Cstar, Cfar, hCg, hcG, hγg, hC₀, hCs, hCfar, m₀, N₁, hm₀, hGB⟩ :=
    growing_block_test_full δ σ T pad Cdata cdata B χ hχ tuning ht hδ hδ' hσ hσ' hB
  obtain ⟨Cw, hCw, K, N₂, hLW⟩ := hLW2 m₀ hm₀ C₀ Cstar hC₀ hCs Cfar hCfar
  obtain ⟨T', hT'def⟩ : ∃ T' : ℝ, T' = max T 0 := ⟨_, rfl⟩
  have hT' : 0 ≤ T' := by rw [hT'def]; exact le_max_right _ _
  have hTT' : T ≤ T' := by rw [hT'def]; exact le_max_left _ _
  obtain ⟨C', γ', hC', hγ', N₄, hsum⟩ :=
    block_sum_arith δ T' Cg γg Cw Cstar K hδ hδ' hT' hCg hγg hCw.le hCs
  obtain ⟨N₃, hN₃⟩ := block_partition tuning ht T' hT'
  obtain ⟨N₅, hN₅⟩ := block_index_card T' hT' meshPower
  obtain ⟨N₆, hN₆⟩ := union_block_events δ σ T pad Cdata cdata cG Cg (cG/2) (meshPower+1)
    hδ hδ' hσ hσ' hCg (by linarith) (by linarith)
  refine ⟨C' + Cg, cG/2, γ', by linarith, by linarith, hγ', max (max (max (max (max N₁ N₂) N₃) N₄)
    (max N₅ N₆)) 2, ?_⟩
  intro f hf φ hφ N hN hN2 mesh hmesh hmeshT
  have hN1 : 1 ≤ N := by omega
  have hNG : N₁ ≤ N := by omega
  have hNL : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN4 : N₄ ≤ N := by omega
  have hN5 : N₅ ≤ N := by omega
  have hN6 : N₆ ≤ N := by omega
  have hxpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hp1 : 1 ≤ likelihoodScale δ N := Real.one_le_rpow hx1 (by linarith)
  have hp0 : 0 ≤ likelihoodScale δ N := by linarith
  have hL0 : 0 ≤ logScale N := by unfold logScale; exact Real.log_nonneg (by linarith)
  have hF : ∀ t ∈ mesh, t ∈ Icc 0 T' := fun t htm => ⟨(hmeshT t htm).1, (hmeshT t htm).2.trans hTT'⟩
  have hpart : ∀ t ∈ Icc 0 T', ∃ blocks : List (List (ℝ × ℝ)),
      blocks.flatten = shortIntervals tuning N t ∧ (blocks.length:ℝ) ≤ (2*T'+2)/blockH N ∧
      ∀ β ∈ blocks, β ≠ [] ∧ (β.getLast?.getD (0,0)).2-(β.head?.getD (0,0)).1 ≤ blockH N :=
    fun t htI => hN₃ N hN3 t htI
  choose! bl hbl using hpart
  obtain ⟨I, hIcard, hImem⟩ := hN₅ N hN5 mesh hmesh bl (fun t htm => (hbl t (hF t htm)).2.1)
  set J : Finset (ℝ × ℝ) := I.filter (fun k => ∃ t ∈ mesh, ∃ β ∈ bl t,
    ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2) = k) with hJ
  have hJcard : J.card ≤ N^(meshPower+1) := le_trans (Finset.card_filter_le _ _) hIcard
  have hJmem : ∀ t ∈ mesh, ∀ β ∈ bl t,
      ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2) ∈ J :=
    fun t htm β hβ => Finset.mem_filter.2 ⟨hImem t htm β hβ, t, htm, β, hβ, rfl⟩
  have hside : ∀ t ∈ mesh, ∀ β ∈ bl t, β ≠ [] ∧ 0 ≤ (β.head?.getD (0,0)).1 ∧
      (β.head?.getD (0,0)).1 ≤ (β.getLast?.getD (0,0)).2 ∧
      (β.getLast?.getD (0,0)).2 ≤ t ∧
      (β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1 ≤ blockH N ∧
      β.IsChain (fun p q => p.2 = q.1) ∧
      (∀ ab ∈ β, ab ∈ shortIntervals tuning N t) ∧
      (∀ ab ∈ β, ab ∈ shortIntervals tuning N (β.getLast?.getD (0,0)).2) := by
    intro t htm β hβ
    obtain ⟨hfl, _, hβs⟩ := hbl t (hF t htm)
    obtain ⟨hne, hspan⟩ := hβs β hβ
    have hinf : β <:+: shortIntervals tuning N t := by
      have := List.infix_of_mem_flatten hβ
      rw [hfl] at this
      exact this
    have ht0 : 0 ≤ t := (hF t htm).1
    have hL := shortIntervals_bounds tuning ht N hN1 t ht0
    have hsteps := block_steps_mem tuning ht N hN1 t ht0 β hne hinf
    have hsub : ∀ ab ∈ β, ab ∈ shortIntervals tuning N t := fun ab h => hinf.subset h
    have hab : ∀ ab ∈ β, ab.1 ≤ ab.2 := fun ab h => (hL ab (hsub ab h)).2.1
    have hc := (shortIntervals_chain tuning N t).infix hinf
    have hhead := chain_head_le_last β hne hc hab
    have h0 := (hL _ (hsub _ (head_getD_mem hne))).1
    exact ⟨hne, h0, hhead, hsteps.1, hspan, hc, hsub, hsteps.2⟩
  have hfam : ∀ k ∈ J, ∃ G : Set (Config N), SampleGood δ cG Cg (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, blockEvent δ σ T B C₀ Cstar Cfar Cg γg m₀ tuning f Z k.1 k.2 := by
    intro k hk
    obtain ⟨_, t, htm, β, hβ, hkeq⟩ := Finset.mem_filter.1 hk
    obtain ⟨_, h0, hle, hlt, hspan, _, _, _⟩ := hside t htm β hβ
    subst hkeq
    exact hGB f hf N hNG hN2 _ _ ⟨h0, hle.trans (hlt.trans (hmeshT t htm).2)⟩
      ⟨hle, hlt.trans (hmeshT t htm).2⟩ hspan
  obtain ⟨G, hG, hGsub, hGQ⟩ := hN₆ f hf N hN6 hN2 J hJcard
    (fun k Z => blockEvent δ σ T B C₀ Cstar Cfar Cg γg m₀ tuning f Z k.1 k.2) hfam
  refine ⟨G, sampleGood_mono δ (cG/2) Cg (cG/2) (C'+Cg) (productLaw f 0 N) G hCg.le hG le_rfl
    (by linarith), hGsub, ?_⟩
  intro Z hZ t htm hstop hsz
  have hZg : Z ∈ goodInitial δ σ := hGsub hZ
  have hQ := hGQ Z hZ
  obtain ⟨kR, hkR⟩ : ∃ k : ℝ, k = ((⌈Cstar*likelihoodScale δ N⌉₊ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hkb : ∀ (t₀' len' : ℝ) (om : Finset (Fin N)),
      ((blockBudget (⟨δ,σ,f,Z,t₀',len',tuning,C₀,Cstar,m₀,om⟩ : PhysicalBlock N) : ℕ) : ℝ) = kR := by
    intro t₀' len' om; rw [hkR]; rfl
  have hCsL : 0 ≤ Cstar*likelihoodScale δ N := mul_nonneg hCs.le hp0
  have hk1 : Cstar*likelihoodScale δ N ≤ kR := by
    rw [hkR]; exact Nat.le_ceil _
  have hk2 : kR ≤ Cstar*likelihoodScale δ N + 1 := by
    rw [hkR]; exact (Nat.ceil_lt_add_one hCsL).le
  have hW : 0 ≤ Cw*(logScale N)^K := mul_nonneg hCw.le (pow_nonneg hL0 K)
  -- per-block bound
  have hblock : ∀ β ∈ bl t, |(β.map (fun ab => largeStepWork χ
      (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum| ≤
      Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γg)+Cw*(logScale N)^K*(Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γg)+
        kR^2*spacingD N*blockH N+(blockH N/spacingD N)*kR*((scatterS δ N)^2+scatterS δ N*spacingD N+
          (scatterS δ N)^3/bumpW δ N)) := by
    intro β hβ
    obtain ⟨hne, h0, hhead, hlt, hspan, hc, hsub, hsteps⟩ := hside t htm β hβ
    have hkJ := hJmem t htm β hβ
    have hev : blockEvent δ σ T B C₀ Cstar Cfar Cg γg m₀ tuning f Z
        (β.head?.getD (0,0)).1 (β.getLast?.getD (0,0)).2 := hQ _ hkJ
    obtain ⟨omitted, es, hb⟩ := hev (le_trans hlt hstop)
    obtain ⟨hEnt, hcap1, hcap2, hlab⟩ := hb
    have hcmp := hLW f hf φ hφ N hNL hN2 Z hZg β (β.head?.getD (0,0)).1
      ((β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1) hne hc rfl (by ring)
      ⟨h0, hhead.trans (hlt.trans (hmeshT t htm).2)⟩
      (by rw [show (β.head?.getD (0,0)).1 + ((β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1)
          = (β.getLast?.getD (0,0)).2 by ring]; exact hlt.trans (hmeshT t htm).2)
      (sub_nonneg.2 hhead) hspan
      (fun ab hab => by rw [show (β.head?.getD (0,0)).1 + ((β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1)
          = (β.getLast?.getD (0,0)).2 by ring]; exact hsteps ab hab)
      omitted es hcap1 hcap2 hEnt (fun u hu => (hlab u hu).1) (fun ab hab => hsz ab (hsub ab hab))
    have hmix := (hlab ((β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1)
      ⟨sub_nonneg.2 hhead, le_rfl⟩).2
    have hmI := mixedImpulse_nonneg (⟨δ,σ,f,Z,(β.head?.getD (0,0)).1,
      (β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1,tuning,C₀,Cstar,m₀,omitted⟩ : PhysicalBlock N) es
      ((β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1)
    rw [hkb] at hcmp
    exact block_abs_le' _ _ _ _ _ _ _ hW hmI hmix hcmp
  have hsumle := list_abs_sum_le ((bl t).map (fun β => (β.map (fun ab => largeStepWork χ
      (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum)) _ (by
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hx
    exact hblock β hβ)
  rw [List.length_map] at hsumle
  rw [largeWork_eq_blocks χ δ σ t tuning f φ Z (bl t) (hbl t (hF t htm)).1]
  have hnb := (hbl t (hF t htm)).2.1
  have hnb0 : (0:ℝ) ≤ ((bl t).length:ℝ) := Nat.cast_nonneg _
  have hsumLE := hsum N hN4 ((bl t).length:ℝ) kR hnb0 hnb hk1 hk2
  have hpos' : 0 ≤ likelihoodScale δ N * (N:ℝ)^(-γ') := mul_nonneg hp0 (Real.rpow_nonneg hxpos.le _)
  have hfin : (C'+Cg)*likelihoodScale δ N*(N:ℝ)^(-γ') =
      C'*likelihoodScale δ N*(N:ℝ)^(-γ') + Cg*(likelihoodScale δ N*(N:ℝ)^(-γ')) := by ring
  have hCg0 : 0 ≤ Cg*(likelihoodScale δ N*(N:ℝ)^(-γ')) := mul_nonneg hCg.le hpos'
  rw [hfin]
  linarith [hsumle, hsumLE, hCg0]

end RepulsiveChaos.BlockTestSplit
