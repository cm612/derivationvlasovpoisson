import RepulsiveChaos.Blocks.Endgame
import RepulsiveChaos.Blocks.Selection
import RepulsiveChaos.Blocks.Entries.Induction
import RepulsiveChaos.Blocks.Entries.Prefix
import RepulsiveChaos.Blocks.Truncate
import RepulsiveChaos.Step.Rest.StepTransfer
import RepulsiveChaos.Restart.Pure.Good

/-!
# BlockEndSplit: glue lemmas for the last two block theorems `growing_block_test` and `large_work_test`

Statements only (`sorry`); each lemma has a route and a size estimate (at most ~80 lines of proof).  Auditor report 2026-12-24.

## What is taken as given
Library (`.olean`): `launch_group_test`, `construct_entries`, `cap_induction`, `cap_all_times`, `activePrefix_card_succ`, `mem_activePrefix_iff`, `causeLabel_mem_launchGroup`, `causeLabel_not_mem_of_triggered`,
`transferred_tests` (Likelihood/Stop), `StepRest.sampleGood_inter_goodInitial`, `sampleGood_inter` (Restart/Pure/Good), `physicalPairForce_nonneg`, `blockActive_take_end`.
Not in the library yet, restated verbatim in `namespace Dep` (they are produced by the plan files `BlockTestSplit.lean` / `BlocksProofs.lean`):
`capped_bounds` (GB3; its own split is in `BlockTestSplit.lean`) and `block_work_comparison` (LW2, corrected form of `BlockTestSplit.lean`).

## Structure of the two proofs (all checked)
`growing_block_test` = projection of `growing_block_test_full` (GB7) = `launch_event_transfer` (GB1, from `launch_group_test` + `transferred_tests`) + `block_from_launch` (deterministic: `construct_entries` + `capped_bounds` + `cap_induction`).
`large_work_test` = `block_partition` + `growing_block_test_full` on every block + `block_work_comparison` on every block + the exponent arithmetic `block_sum_arith` + one intersection of polynomially many events.

## Findings of the audit
(S1) `block_partition` (LW1): the bound `blocks.length ≤ T/H + 2` is FALSE in general.  A block holds `⌊H/ℓ⌋` steps, `ℓ = stepLength ≤ c₀c₁ D`, so its length may be as small as `H - ℓ`; the number of blocks is about `T/(H-ℓ) ≈ T/H + c₀c₁ T`
(`ℓ/H² = c₀c₁`), which exceeds `T/H + 2` as soon as `c₀c₁ T · frac(H/ℓ) > 1`.  Correct statement (used below): `blocks.length ≤ (2T+2)/H`  (proof: `ℓ ≤ H/2`, number of steps `⌈t/ℓ⌉ ≤ t/ℓ+1`, `⌊H/ℓ⌋ ≥ H/(2ℓ)`).  Only the constant in `large_work_test_assembly` changes.
(S2) `block_work_comparison` (LW2) wants `∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)`, whereas `block_partition` gives blocks of `shortIntervals tuning N t` with `t ≥ t₀+len`.  TRUE (a full step of the list at `t` is a step of the list at its own end time), but it is an additional lemma (`block_steps_mem`), not in the plans.
(S3) `cap_induction` needs `∀ e ∈ es, e.labels.card ≤ m₀`; no plan lemma proves it (`entry_labels_card_le` below: `e.labels = launchGroup (causeLabel e.cause)` and `causeLabel ∉ activePrefix ⊇ initialBlockSet`).
(S4) `large_work_test` asks `G ⊆ goodInitial`; an intersection over an EMPTY family of block events is `univ`, so `goodInitial` must be intersected explicitly (`StepRest.sampleGood_inter_goodInitial`).
(S5) `large_work_test_assembly` (docstring) takes `γ' = γ/2`; the terms `(T+2) k² D`, `(T+2) k s²/D` are `≤ C L^K p N^{-δ}`, so `γ' = min(γ, δ/2)/2` is needed (it is harmless: the bound of `growing_block_test` is monotone in `γ`).
(S6) The constants of `growing_block_test_full`: `SampleGood δ c C` must hold with the SAME `C` as the bound `C p H N^{-γ}`: take the max of the `C` of the launch event and of `capped_bounds` (`SampleGood` is monotone in `C`, `sampleGood_mono` below).
No other issue: the order of constants in `growing_block_test` (`m₀` from `δ` only; `Cfar, C, c` after `B`; `C₀, Cstar ≥ m₀+2, C, γ` from `capped_bounds` for those `m₀, Cfar`; `N₀` last) and in `large_work_test` (GB7 constants, then LW2's `C_w, K` after `Csize`, then `c, C, γ`) are consistent, and every event used lives at confidence `(c, C)` for the law at time `0`.
-/

namespace RepulsiveChaos.BlockEndSplit

open MeasureTheory Set
open Classical
open scoped ENNReal

/-! ## Section 0. Dependencies not yet in the library -/

namespace Dep

/-- (GB3) `capped_bounds`, verbatim from `BlocksProofs.lean` / `BlockTestSplit.lean`. -/
theorem capped_bounds (δ σ T pad Cdata cdata B : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C γ C₀ Cstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < C₀ ∧ (m₀:ℝ)+2 ≤ Cstar ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.f = f → b.tuning = tuning → b.C₀ = C₀ → b.Cstar = Cstar → b.m₀ = m₀ →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
         ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
      ∀ es, EntryTraceValid b es →
        (∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
          (activePrefix b (es.take l)).card+m₀ ≤ blockBudget b) ∧
        ((∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
          ∀ t ∈ Icc 0 b.len, mixedImpulse b es t+|blockSigned b es t (fun u => score f (b.t₀+u))| ≤
            C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) := by
  sorry

/-- (LW2) `block_work_comparison`, the corrected statement of `BlockTestSplit.lean`, verbatim. -/
theorem block_work_comparison (δ σ T pad Cdata cdata B Csize : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (hsize : 0 < Csize)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (C₀ Cstar : ℝ) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) (Cfar : ℝ) (hCfar : 0 < Cfar) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ →
      ∀ (β : List (ℝ × ℝ)) (t₀ len : ℝ), β ≠ [] → β.IsChain (fun p q => p.2 = q.1) →
      (β.head?.getD (0,0)).1 = t₀ → (β.getLast?.getD (0,0)).2 = t₀+len →
      t₀ ∈ Icc 0 T → t₀+len ≤ T → 0 ≤ len → len ≤ blockH N → (∀ ab ∈ β, ab ∈ shortIntervals tuning N (t₀+len)) →
      ∀ omitted : Finset (Fin N), ∀ es : List (GroupEntry N),
        let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,len,tuning,C₀,Cstar,m₀,omitted⟩
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
        (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        EntryTraceValid b es → (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
        (∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N) →
        |(β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum -
            blockSigned b es len (fun u => score f (t₀+u))| ≤
          C*(logScale N)^K*(mixedImpulse b es len+(blockBudget b:ℝ)^2*spacingD N*blockH N+
            (blockH N/spacingD N)*(blockBudget b:ℝ)*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) := by
  sorry

end Dep

/-! ## Section G. `growing_block_test` -/

section SectionG

/-- (GE1) Unfolding of the block of the statement (`rfl`/`simp [blockInitial, blockPath, initialBlockSet]`, `add_zero`): with `b := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩`,
`blockInitial b = particleFlow δ σ t₀ Z`, `initialBlockSet b = initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted`, `blockPath b u = particleFlow δ σ (t₀+u) Z`, `b.len = t₁-t₀`, `t₀+b.len = t₁`, and the group clause
`∀ i ∉ initialBlockSet b, card (launchGroup δ (blockInitial b) i) ≤ m₀` is the definition of `initialExceptional` (negation of `m₀ < card ∨ …`).  [~20 lines] -/
theorem block_mk_facts {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (Z : Config N) (t₀ t₁ : ℝ) (tuning : StepTuning)
    (C₀ Cstar : ℝ) (m₀ : ℕ) (omitted : Finset (Fin N)) :
    let b : PhysicalBlock N := ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
    blockInitial b = particleFlow δ σ t₀ Z ∧
    initialBlockSet b = initialExceptional δ (particleFlow δ σ t₀ Z) m₀ omitted ∧
    (∀ u, blockPath b u = particleFlow δ σ (t₀+u) Z) ∧ b.len = t₁-t₀ ∧ t₀+b.len = t₁ ∧
    (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) := by
  sorry

/-- (GE2) Sizes of the entered groups (needed as `hent` of `cap_induction`, in no plan file).  For a valid trace of a block whose launch groups outside `initialBlockSet b` have `≤ b.m₀` members, every entry has `≤ b.m₀` labels.
Proof: `e = es[l]` (`List.mem_iff_getElem`), `EntryTraceValid` at `l` gives `e.labels = launchGroup … (causeLabel e.cause)` and `entryTriggered b (activePrefix b (es.take l)) …`, so `causeLabel e.cause ∉ activePrefix b (es.take l)`
(`causeLabel_not_mem_of_triggered`), hence `∉ initialBlockSet b` (`mem_activePrefix_iff`, left disjunct); apply the hypothesis.  [~25 lines] -/
theorem entry_labels_card_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hgroups : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀) :
    ∀ e ∈ es, e.labels.card ≤ b.m₀ := by
  sorry

/-- (GE3) The initial set is within the budget (`h0` of `cap_induction`): `card ≤ (1+m₀) p ≤ Cstar p ≤ ⌈Cstar p⌉₊` since `Cstar ≥ m₀+2` and `p ≥ 0` (`Real.rpow_nonneg`, `Nat.le_ceil`).  [~12 lines] -/
theorem init_card_le_budget {N : ℕ} (b : PhysicalBlock N) (hCs : (b.m₀:ℝ)+2 ≤ b.Cstar)
    (h : ((initialBlockSet b).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale b.δ N) :
    (initialBlockSet b).card ≤ blockBudget b := by
  sorry

/-- (GE4) Monotonicity of `SampleGood` in the constants: `SampleGood δ c C μ G → 0 ≤ ... → c' ≤ c → C ≤ C' → SampleGood δ c' C' μ G`
(`likelihoodScale ≥ 0`, `Real.exp_le_exp`, `ENNReal.ofReal_le_ofReal`, `mul_le_mul`).  Used to put all events at the same `(c, C)`.  [~15 lines] -/
theorem sampleGood_mono {N : ℕ} (δ c C c' C' : ℝ) (μ : Measure (Config N)) (G : Set (Config N))
    (hC : 0 ≤ C) (h : SampleGood δ c C μ G) (hc : c' ≤ c) (hCC : C ≤ C') : SampleGood δ c' C' μ G := by
  sorry

/-- (GE5) Transfer of ONE deterministic-time test to the law at time `0` (instance of `transferred_tests`: `K = 0`, `times = {t₀}`, `A = {t₀} ×ˢ G₀ᶜ`, measurable because `G₀` is; slice at `t ≠ t₀` empty, slice at `t₀` is `G₀ᶜ`
of `productLaw f t₀ N`-measure `≤ ofReal(1 · exp(-a p))`), intersected with `goodInitial` by `StepRest.sampleGood_inter_goodInitial` (needs `1 ≤ N`, `σ < 1`).
`C, c, N₀` depend only on `(δ σ T pad Cdata cdata B a)` (here `C = 1+T`, `c = 1`), not on `f, N, t₀, G₀`.  [~40 lines] -/
theorem flow_transfer_single (δ σ T pad Cdata cdata B a : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (ha : B+3 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ G₀ : Set (Config N),
        SampleGood δ a 1 (productLaw f t₀ N) G₀ →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
          ∀ Z ∈ G, t₀ ≤ stopTime δ σ T B f Z → particleFlow δ σ t₀ Z ∈ G₀ := by
  sorry

/-- (GB1) `launch_event_transfer` (statement of `BlocksProofs.lean`, unchanged).  Proof: `m₀` and then, for `a := B+4`, `Cfar, N₁` from `launch_group_test δ T pad Cdata cdata` (`1 ≤ a` since `B > 0`);
`C, c, N₂` from `flow_transfer_single` with the same `a` (`B+3 < B+4`); `N₀ := max N₁ N₂`.  For `f, N, t₀`: `G₀` of `launch_group_test` (`SampleGood δ a 1 (productLaw f t₀ N)`), `G` of `flow_transfer_single`;
for `Z ∈ G` with `t₀ ≤ stopTime`: `particleFlow δ σ t₀ Z ∈ G₀`, so `launch_group_test`'s conclusion for the configuration `particleFlow δ σ t₀ Z` gives `omitted` and the four properties.  `Cfar > 0`: `C` of `launch_group_test` is `> 0`.  [~30 lines] -/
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
  sorry

/-- (GE6) The cap on ALL times from the step of the induction (the glue between `capped_bounds` part (i) and `cap_induction` / `cap_all_times`): if `es` is valid, `Cstar ≥ m₀+2`, the initial set has `≤ (1+m₀)p` elements, the launch groups outside it have `≤ m₀` members and
the step statement holds for all `l`, then `∀ t, card (blockActive b es t) ≤ blockBudget b`.  Proof: `entry_labels_card_le` (GE2), `init_card_le_budget` (GE3), `cap_induction`, `cap_all_times`.  [~20 lines] -/
theorem cap_of_step {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hCs : (b.m₀:ℝ)+2 ≤ b.Cstar) (hinit : ((initialBlockSet b).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale b.δ N)
    (hgroups : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀)
    (hstep : ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
      (activePrefix b (es.take l)).card+b.m₀ ≤ blockBudget b) :
    ∀ t, (blockActive b es t).card ≤ blockBudget b := by
  sorry

/-- (GB6') The deterministic block, given the launch properties of the array `particleFlow δ σ t₀ Z` (`omitted` given).  Constants from `Dep.capped_bounds` (for the given `m₀, Cfar`).  For `N ≥ N₀`, `Z ∈ goodInitial`, `t₁-t₀ ≤ H`, `t₁ ≤ T`:
`es` := `construct_entries b` (`hN : 2 ≤ N`, `hg : Z ∈ goodInitial δ σ` (`b.initial = Z`), `0 < b.σ < 1`, `0 < C₀`, `0 ≤ len ≤ H`); `EntryTraceValid b es`;
`capped_bounds` hypotheses: `b.f = f` etc. (rfl), `b.t₀ ∈ Icc 0 T`, `t₀+(t₁-t₀) = t₁ ≤ T`, `initCard`, `groups`, `‖blockInitial‖ ≤ N`, `balls` are the hypotheses via `block_mk_facts` (GE1);
part (i) gives the step, `cap_of_step` (GE6) the cap for all `t`, part (ii) the bound.  The conclusions `groups` and `balls` of `growing_block_test_full` are the hypotheses restated.  [~45 lines] -/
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
  sorry

/-- (GB7) `growing_block_test_full` (statement of `BlocksProofs.lean`, unchanged).  Proof: `m₀, Cfar, C₁, c, N₁` from `launch_event_transfer` (GB1); `C₂, γ, C₀, Cstar, N₂` from `block_from_launch` for these `m₀, Cfar`;
`C := max C₁ C₂`, `N₀ := max N₁ N₂`.  For `f, N, t₀, t₁`: `G` of GB1 at `t₀`, enlarged to confidence `(c, C)` by `sampleGood_mono` (GE4) (`C₁ ≥ 0`); `G ⊆ goodInitial`; for `Z ∈ G`, `t₁ ≤ stopTime ⇒ t₀ ≤ stopTime` (`t₀ ≤ t₁`): `omitted` and the four launch properties,
`block_from_launch` gives `es`; the `groups` and `balls` conclusions follow from `block_mk_facts` (GE1) and the launch properties (rewrite `blockInitial b = particleFlow δ σ t₀ Z`); the last conjunct is that of `block_from_launch` with `C₂ ≤ C` (`N^{-γ} ≥ 0`, `p H ≥ 0`).  [~45 lines] -/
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
  sorry

/-- (GB) `growing_block_test` (the library statement of `Blocks/Endgame.lean`), as a projection of `growing_block_test_full`: forget `Cfar` and the two extra conjuncts.  [~10 lines] -/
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
  sorry

end SectionG

/-! ## Section L. `large_work_test` -/

section SectionL

/-- (LE1) `block_partition` (LW1), CORRECTED count (S1): for `t ∈ [0,T]`, `shortIntervals tuning N t` is the concatenation of at most `(2T+2)/H` nonempty blocks (lists of consecutive steps), each of total length `≤ H`.
Route: `ℓ = stepLength ≤ c₀c₁ D ≤ D ≤ H/2` for `N ≥ N₀` (`D = H²`, `H = N^{-1/6}`), `s := ⌊H/ℓ⌋ ≥ 1`, `⌊H/ℓ⌋ ≥ H/(2ℓ)`; blocks = `List.toChunks s` (or `(List.range ⌈m/s⌉).map` of `take/drop`) of the list `L` of `m = ⌈t/ℓ⌉` steps;
each block has `≤ s` steps, hence total length `≤ sℓ ≤ H` (the steps of `L` have length `≤ ℓ`, `LE3`); number of blocks `⌈m/s⌉ ≤ m/s+1 ≤ (t/ℓ+1)·2ℓ/H+1 = 2t/H + 2ℓ/H + 1 ≤ (2T+2)/H` (`ℓ ≤ H/2`, `H ≤ 1`).
Here `(β.getLast?.getD (0,0)).2 - (β.head?.getD (0,0)).1 = ∑` of the lengths: telescoping of the chain `LE2`. [~60 lines] -/
theorem block_partition (tuning : StepTuning) (ht : tuning.Valid) (T : ℝ) (hT : 0 ≤ T) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T, ∃ blocks : List (List (ℝ × ℝ)),
      blocks.flatten = shortIntervals tuning N t ∧ (blocks.length:ℝ) ≤ (2*T+2)/blockH N ∧
      ∀ β ∈ blocks, β ≠ [] ∧ (β.getLast?.getD (0,0)).2-(β.head?.getD (0,0)).1 ≤ blockH N := by
  sorry

/-- (LE2) The steps of `shortIntervals` are consecutive: `(shortIntervals tuning N t).IsChain (fun p q => p.2 = q.1)` (the `j`-th end is `min t ((j+1)ℓ)`, the `(j+1)`-st start is `min t (((j+1:ℕ):ℝ)ℓ)`; `Nat.cast_succ`; `List.isChain_map`, `List.isChain_range`-type lemma or induction on `⌈t/ℓ⌉₊`),
and every step has `0 ≤ ab.1 ≤ ab.2 ≤ t` for `t ≥ 0`, `ℓ ≥ 0` (`min` monotone).  [~25 lines] -/
theorem shortIntervals_chain_bounds (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) :
    (shortIntervals tuning N t).IsChain (fun p q => p.2 = q.1) ∧
    ∀ ab ∈ shortIntervals tuning N t, 0 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ t := by
  sorry

/-- (LE3) A chain of intervals with `ab.1 ≤ ab.2` starts before it ends: `β ≠ [] → β.IsChain (fun p q => p.2 = q.1) → (∀ ab ∈ β, ab.1 ≤ ab.2) → (β.head?.getD (0,0)).1 ≤ (β.getLast?.getD (0,0)).2`.
(Induction on `β` (`List.IsChain.cons` form), or `List.IsChain.getLast_...`.)  Gives `0 ≤ len` of the block.  [~20 lines] -/
theorem chain_head_le_last (β : List (ℝ × ℝ)) (hβ : β ≠ []) (hc : β.IsChain (fun p q => p.2 = q.1))
    (hab : ∀ ab ∈ β, ab.1 ≤ ab.2) : (β.head?.getD (0,0)).1 ≤ (β.getLast?.getD (0,0)).2 := by
  sorry

/-- (LE4, finding S2) A block of consecutive steps of `shortIntervals tuning N t` consists of steps of `shortIntervals tuning N s` for `s` the END of the block:
`β <:+: shortIntervals tuning N t → β ≠ [] → ∀ ab ∈ β, ab ∈ shortIntervals tuning N (β.getLast?.getD (0,0)).2`, and `(β.getLast?.getD (0,0)).2 ≤ t`.
Proof: write the steps as `(min t (jℓ), min t ((j+1)ℓ))`, `j < ⌈t/ℓ⌉`.  If the end `s` of the last step equals `t` there is nothing to prove.  Otherwise `s = min t ((j₁+1)ℓ) < t` forces `s = (j₁+1)ℓ`; the steps `j ≤ j₁` of `β` satisfy
`(j+1)ℓ ≤ s`, so `min s (jℓ) = jℓ = min t (jℓ)`, `min s ((j+1)ℓ) = (j+1)ℓ = min t ((j+1)ℓ)` and `j < ⌈s/ℓ⌉ = j₁+1` (`Nat.ceil` of `(j₁+1)ℓ/ℓ`, `ℓ > 0`).  [~50 lines] -/
theorem block_steps_mem (tuning : StepTuning) (ht : tuning.Valid) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t)
    (β : List (ℝ × ℝ)) (hβ : β ≠ []) (hinf : β <:+: shortIntervals tuning N t) :
    (β.getLast?.getD (0,0)).2 ≤ t ∧ ∀ ab ∈ β, ab ∈ shortIntervals tuning N (β.getLast?.getD (0,0)).2 := by
  sorry

/-- (LE5) `largeWork` is the sum over the blocks: if `blocks.flatten = shortIntervals tuning N t` then
`largeWork χ δ σ t tuning f φ Z = (blocks.map (fun β => (β.map (fun ab => largeStepWork χ ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩)).sum)).sum`
(unfold `largeWork`, rewrite with the flatten, `List.map_flatten`, `List.sum_flatten`).  [~12 lines] -/
theorem largeWork_eq_blocks {N : ℕ} (χ : ℝ → ℝ) (δ σ t : ℝ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) (blocks : List (List (ℝ × ℝ)))
    (h : blocks.flatten = shortIntervals tuning N t) :
    largeWork χ δ σ t tuning f φ Z =
      (blocks.map (fun β => (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum)).sum := by
  sorry

/-- (LE6) `mixedImpulse` is nonnegative (integrand `≥ 0` by `physicalPairForce_nonneg`, `integral_nonneg_of_ae`/`setIntegral_nonneg`; for `t < 0` the domain is empty), so that `mixedImpulse + |signed| ≤ A` gives `|signed| ≤ A` and `mixedImpulse ≤ A`.  [~10 lines] -/
theorem mixedImpulse_nonneg {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : 0 ≤ mixedImpulse b es t := by
  sorry

/-- (LE7) One block, pure real arithmetic: if `Y + |s| ≤ A` (from `growing_block_test_full` at `t = len`, `Y = mixedImpulse b es len ≥ 0`, `s = blockSigned …`) and
`|x - s| ≤ W (Y + R)` with `W ≥ 0` (from `block_work_comparison`, `W = C_w L^K`, `R = k²DH + (H/D) k (…)`), then `|x| ≤ A + W (A + R)`.  [~8 lines] -/
theorem block_abs_le (x s Y A W R : ℝ) (hW : 0 ≤ W) (hY : 0 ≤ Y) (h1 : Y+|s| ≤ A) (h2 : |x-s| ≤ W*(Y+R)) :
    |x| ≤ A+W*(A+R) := by
  sorry

/-- (LE8) Sum of a list of reals bounded in absolute value: `(∀ x ∈ l, |x| ≤ A) → |l.sum| ≤ l.length * A` (`List.abs_sum_le_sum_abs`, `List.sum_le_card_nsmul`).  [~10 lines] -/
theorem list_abs_sum_le (l : List ℝ) (A : ℝ) (h : ∀ x ∈ l, |x| ≤ A) : |l.sum| ≤ l.length*A := by
  sorry

/-- (LE9) The exponent arithmetic of `large_work_test` (checked above).  For `k ∈ [Cstar p, Cstar p + 1]` (`k = blockBudget`), `nb` blocks with `nb ≤ (2T+2)/H`:
`nb (A_g + W (A_g + R)) ≤ C p N^{-γ'}` where `A_g = Cg p H N^{-γ}` (the bound of `growing_block_test_full`), `W = Cw L^K`, `R = k²DH + (H/D) k (s²+sD+s³/W₀)`, with `γ' := min γ (δ/2)/2`.
Terms (`p = N^{1/6-δ/8}`, `H = N^{-1/6}`, `D = N^{-1/3}`, `s² = N^{-1/3-δ}`, `W₀ = N^{-1/12-δ/100}`, `k ≤ 2 Cstar p`):
`nb A_g ≤ (2T+2) Cg p N^{-γ}`; `nb k² D H ≤ (2T+2) k² D ≤ C p² D = C N^{-δ/4}`; `nb (H/D) k s²  ≤ C p s²/D = C p N^{-δ}`, `nb (H/D) k s D ≤ C p N^{-1/6-δ/2}`, `nb (H/D) k s³/W₀ ≤ C p N^{-1/12-1.49 δ}`;
the factor `L^K ≤ N^{γ'}`-type: `polylog_le_rpow` (as in the proof of `stop_grid_absorb`, `logScale N ^ K ≤ N^{ε}` for `N ≥ N₀`) with `ε = γ'`: all terms are `≤ p N^{-min γ (δ/2)}`.  [~70 lines] -/
theorem block_sum_arith (δ T Cg γ Cw Cstar : ℝ) (K : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hT : 0 ≤ T) (hCg : 0 < Cg) (hγ : 0 < γ)
    (hCw : 0 ≤ Cw) (hCs : 0 < Cstar) :
    ∃ C γ' : ℝ, 0 < C ∧ 0 < γ' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ nb k : ℝ, 0 ≤ nb → nb ≤ (2*T+2)/blockH N →
      Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N+1 →
      nb*(Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)+
        Cw*logScale N^K*(Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)+k^2*spacingD N*blockH N+
          (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))) ≤
        C*likelihoodScale δ N*(N:ℝ)^(-γ') := by
  sorry

/-- (LE10) The set of block endpoints has polynomial size: for `N ≥ N₀` (`(2T+2)/H = (2T+2) N^{1/6} ≤ N`), `mesh.card ≤ N^m` and a family of block lists with `length ≤ (2T+2)/H`, there is a finset `I` of pairs with `I.card ≤ N^(m+1)`
containing `(start, end)` of every block of every mesh time.  `I := mesh.biUnion (fun t => ((blocks t).map endpoints).toFinset)`, `Finset.card_biUnion_le`, `List.toFinset_card_le`.  [~35 lines] -/
theorem block_index_card (T : ℝ) (hT : 0 ≤ T) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (mesh : Finset ℝ), mesh.card ≤ N^m →
      ∀ blocks : ℝ → List (List (ℝ × ℝ)), (∀ t ∈ mesh, ((blocks t).length:ℝ) ≤ (2*T+2)/blockH N) →
      ∃ I : Finset (ℝ × ℝ), I.card ≤ N^(m+1) ∧
        ∀ t ∈ mesh, ∀ β ∈ blocks t, ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2) ∈ I := by
  sorry

/-- (LE11) Intersection of the block events (abstract): `sampleGood_inter` (`Fin`-free version with `ι = ℝ × ℝ`, `C₀ = C`, `c < c₀`) applied to a family `G k` (`k ∈ I`) of events with a property `P k`, intersected with `goodInitial`
(`StepRest.sampleGood_inter_goodInitial`; finding S4: needed even if `I = ∅`).  Statement: for `c₀ > c > 0`, `C > 0`, `m`, there is `N₀` such that for `N ≥ N₀`, `f` repulsive, `I.card ≤ N^m` and
`(∀ k ∈ I, ∃ G, SampleGood δ c₀ C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, Q k Z)` there is `G` with `SampleGood δ c C (productLaw f 0 N) G`, `G ⊆ goodInitial δ σ`, `∀ Z ∈ G, ∀ k ∈ I, Q k Z`.
(`choose` the events; `Q k Z` is the property of `growing_block_test_full` for the block `k = (t₀,t₁)`.)  [~30 lines] -/
theorem union_block_events (δ σ T pad Cdata cdata c₀ C c : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hC : 0 < C) (hc : 0 < c) (hcc : c < c₀) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (I : Finset (ℝ × ℝ)), I.card ≤ N^m → ∀ Q : ℝ × ℝ → Config N → Prop,
      (∀ k ∈ I, ∃ G : Set (Config N), SampleGood δ c₀ C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, Q k Z) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, ∀ k ∈ I, Q k Z := by
  sorry

/-- (LW3) `large_work_test` (library statement of `Blocks/Endgame.lean`).  Assembly:
1. Constants: GB7 (`growing_block_test_full`) gives `Cg, c₀, γg, C₀, Cstar, Cfar, m₀, N₁`; `Dep.block_work_comparison` (with `Csize`, `m₀, C₀, Cstar, Cfar`) gives `Cw, K, N₂`; `block_partition` (LE1) gives `N₃`;
   `block_sum_arith` (LE9) for `(Cg, γg, Cw, Cstar, K)` gives `C', γ', N₄`; `block_index_card` (LE10) gives `N₅` for `m := meshPower`; `union_block_events` (LE11) with `c := c₀/2`, `C := Cg` gives `N₆`;
   final `c := c₀/2`, `C := C'`, `γ := γ'`; `N₀` is the max of all these and `N ≥ N₀ ⇒ blockBudget ∈ [Cstar p, Cstar p + 1]` (`Nat.le_ceil`, `Nat.ceil_lt_add_one`) and `(Cstar p+1)` is as in LE9.
2. For `f, φ, N, mesh`: for every `t ∈ mesh` choose `blocks t` (LE1; `choose` with the dependent hypothesis `t ∈ Icc 0 T`, junk `[]` otherwise); `I` of LE10; for `k = (t₀, t₁) ∈ I` the event of GB7 at `(t₀, t₁)` when `t₀ ∈ Icc 0 T`, `t₁ ∈ Icc t₀ T`, `t₁-t₀ ≤ H` (otherwise `univ ∩ goodInitial`);
   `Q k Z := t₁ ≤ stopTime δ σ T B f Z → ∃ omitted es, [block properties]`.  The endpoints of blocks satisfy these side conditions: `0 ≤ head.1 ≤ last.2 ≤ t ≤ T` (LE2, LE3, `LE4`), `last.2-head.1 ≤ H` (LE1).  LE11 gives `G`.
3. For `Z ∈ G`, `t ∈ mesh`, `t ≤ stopTime`, the size hypothesis: `largeWork_eq_blocks` (LE5); `|largeWork| ≤ ∑_β |x_β|` (`List.abs_sum_le`, LE8 reversed: apply LE8 to the list of the `|x_β|`, or directly `Finset`-free: `list_abs_sum_le` to the list `blocks.map x_β` with bound `A_blk := A_g + W (A_g + R)`),
   and for each block `β ∈ blocks t`: `β <:+: flatten` (`List.infix_of_mem_flatten`), chain (`List.IsChain.infix` and LE2), `β ⊆ shortIntervals … (last.2)` (LE4), `t₀ := head.1`, `len := last.2 - head.1` (`≥ 0` by LE3, `≤ H`, `t₀+len = last.2 ≤ t ≤ T`); `t₁ := last.2 ≤ t ≤ stopTime`;
   the block property of `Q` gives `omitted, es` and `groups, balls, EntryTraceValid, cap, Y+|signed| ≤ A_g`; `Dep.block_work_comparison` with the SAME `omitted, es` (its `b` is `⟨δ,σ,f,Z,t₀,last.2-t₀,…⟩`, equal to GB7's `b` because `t₁-t₀ = len`) gives `|x_β - signed| ≤ W (Y + R)` with
   `Y = mixedImpulse b es len ≥ 0` (LE6); `block_abs_le` (LE7) gives `|x_β| ≤ A_g + W (A_g + R)`; then `blocks.length ≤ (2T+2)/H` and LE9.  `Z ∈ goodInitial` since `G ⊆ goodInitial`.  [~80 lines; Step 3 can be its own lemma `work_of_blocks`] -/
theorem large_work_test_from_blocks (δ σ T pad Cdata cdata B Csize : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (hsize : 0 < Csize) :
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
  sorry

end SectionL

end RepulsiveChaos.BlockEndSplit
