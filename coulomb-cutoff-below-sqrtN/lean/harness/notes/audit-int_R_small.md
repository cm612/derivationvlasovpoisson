# Referee report: decomposition of `int_R_small` (rev3 L1448-1507)

Scope: the four statements of `CoulombCutoff/Long/S4Pair/ShortAverageFinalDefs.lean`
(Pointwise L169, Block L198, Events L228, Numerics L260) and the gluing
`ShortAverageFinal.lean`. All Lean names below were grepped; line numbers are for the tree of
2026-12-23. Exponent arithmetic was checked with python `fractions` (script
`/tmp/claude-0/s/147997387005/scratchpad/aud/num.py`) at beta = 1/2, 5/9, 14/25 and on a 560-point
grid of beta in [1/2, 14/25]. Nothing was compiled by me (no lake build allowed); verdicts are
by reading and by exact arithmetic.

## 0. Summary

| Statement | Verdict | Difficulty | Remark |
|---|---|---|---|
| ShortAvgPointwiseStatement | OK | M | pure gluing of proved lemmas; no new analysis |
| ShortAvgNumericsStatement | OK | M | true with `sigma_cap <= min(c_gs/2, kappa)`, `a = 1/20`; tight margins listed in section 2 |
| ShortAvgBlockStatement | OK | M | instantiate `shortAvg_actual_medium_block`; needs `sigma0 <= min(kappa, c_gs/2)` |
| ShortAvgEventsStatement | OK | H | six proved ingredients, long plumbing; no missing mathematics |
| `ShortAverageFinal.lean` | two gluing bugs (not statement issues) | L after fix | line 164 and line 180 |

No STATEMENT_ISSUE. Three "hidden constraints" that the existential `sigma_cap / sigma_0` must satisfy
(they are existential in the statements, so the statements are fine, but a prover must not pick
them freely): `sigma' < 24 kappa` (beta >= 5/9), `2 sigma' + 22 kappa < 0.092`, `sigma' <= c_gs/2`.

Gluing bugs in `ShortAverageFinal.lean` (the file is unfinished):
1. L164: `hlin q.f q.φ N q.Kε q.sol hN₂ t ⟨…⟩` is `rowgS_linear` (RowgShell.lean:34), whose
   conclusion is `∀ l, (l = mLong ∨ l = tauLong) → ∀ z z', primP = Σ ∧ primB = Σ`. The `l` and the
   disjunction are missing. Fix: append `(mLong β κ N) (Or.inl rfl)` to that application.
2. L178-180: `have hc0 : ∀ k' i i', 0 ≤ shortAvgMediumCost … (q.tl t (q.Φ t Z₀) i)` ends in the literal
   placeholder `XX`. Complete it as
   `… (q.tl t (q.Φ t Z₀) i') := fun k' i i' => shortAvgMediumCost_nonneg _ hΛ0 (m_nonneg) (r_nonneg) (hBi0 i t) (norm_nonneg _) _ _`
   with `m_nonneg : 0 ≤ mLong β κ N` (rpow of `hL0`), `r_nonneg : 0 ≤ shellScaleLong β N k'` (positivity,
   `cutoffScale_pos`). `shortAvgMediumCost_nonneg` is at FinalDefs.lean:97.

The remaining gluing in Final (probability bookkeeping, `shortAvg_stopped_shell_event` six goals,
sum manipulation) is consistent with the four statements as stated (checked argument order against
FinalDefs L169, L198, L228, L260 and against `shortAvg_stopped_shell_event`,
ShortAverageEventAssembly.lean:11). The `have hblock : … _` with a hole as the statement should be
given its explicit type if elaboration complains (the type is the conclusion of `HB`).

Standing facts used below (all in the tree):
- `ShortAvgSetup.env` unfolds to `⟨ω,β,κ,χ,q.f,referenceDensity …,q.φ,q.Kε⟩`.
- `e.ctx` has `ψ := score e.g, f := e.g` and `e.sctx` has `f := e.f`, but both have `φ := e.φ` and
  `visitTimeR c ρ l t z z'` depends only on `c.φ` (CapAux.lean:495, `AvgCtx.pathAt` Defs.lean:111). So
  `visitTimeR e.ctx = visitTimeR e.sctx` by `rfl`/`simp [visitTimeR, AvgCtx.relPos, AvgCtx.pathAt]`. This is
  needed once, because `shortAvg_stopped_clipped_rows_of_datum` is stated with `e.sctx` and
  `ShortAvgGoodTime.far_row` with `e.ctx`.
- `angleBr u = sqrt (1+‖u‖²) ≥ 1` (Short/S4Average/Defs.lean:245).
- `phaseDist z z' = ‖z.1-z'.1‖+‖z.2-z'.2‖` (Setting/PhaseSpace.lean:32), so `phaseDist ≤ δ → ‖z-z'‖ ≤ δ` for
  the max norm of `Phase`.
- `IsParticleFlow.long_facts` (AssemblyAuxFlow.lean:58) gives group law/continuity/measure preservation;
  `shiftPath_flow` (AssemblyAuxFlow.lean:77) gives `shiftPath Φ tl t (Φ t Z₀) = fun s => tl s (Φ s Z₀)`.
- `shellCountLong_add_one_le` (RowgAux.lean:66): `K+1 ≤ 5 log N` for `N ≥ 3`.

## 1. ShortAvgPointwiseStatement (FinalDefs.lean:169)

Verdict: OK. Difficulty: M (about 200 lines).

### (a) Truth
It is a deterministic inequality, for an arbitrary `PairEnv e` (no range of beta or kappa is assumed,
none is needed). Quantifier order is harmless: all real parameters are universally quantified and the
hypotheses carry everything the proof uses.
- Positivity facts follow from `ShortAvgScales`: `1 ≤ N` gives `L ≥ 1`, `eps = N^{-beta} > 0`, `m = L^{-e} > 0`,
  `m ≤ 1`, `L^{-20} ≤ m`, `m M ≤ L^{-5} ≤ 1`, `m² M ≤ eps ≤ r_k` (since `r_k = 2^k eps`).
- The diagonal is excluded everywhere (`Rlong` sums over `univ.erase i`; `ShortAvgIsMedium` is only asked for
  `i ≠ j`; the degree hypotheses use `S.erase i`, `univ.erase i`). `Kb i i` may be 1 and is never used.
- Visit radii: GoodTime.visit_le gives `V(3r; Zs) ≤ V'(4r; Z)`, exactly what `shortAvg_classify_pair` wants
  (`hV : V ≤ V'`). Medium pairs use `V(3r; Zs)` only, the far row uses `V'(4r; Z)` only.
- The regime split (`r < L^{-20}` vs larger `r`) matches `classify_pair` with `R = L^{-20}`, `U = L^{11/10}`,
  `S = L^{-5}`, `eps = cutoffScale`; `shortAvgFarCap` (FinalDefs L122) is literally
  `2Λ/(N m R) + 2Λ/(N m eps U)`, and `shortAvgFarLevel` (L127) is the level of
  `shortAvg_all_shell_clip_rows` (RowBudget.lean:20). `slow_card` only for `r < L^{-20}` matches
  `shortAvgOriginalAndSlowRow_sum.hcount : r < R → …`.
- `1 ≤ Kb` is needed only for pairs in `ShortAvgIsMedium` at the time `t` of the application, and the
  statement assumes exactly that. In Final it is supplied by the Block statement for `t ∈ HH j` only. Correct.
- `Bi ≥ 0` is NOT a hypothesis of the statement; it must be reproved inside (Final does it at L141-146:
  `AvgCtx.bPair_nonneg _ hCb (cutoffScale_pos).le N (m ≥ 0) t _ _` via `Finset.sum_nonneg` over
  `PairEnv.Bi → AvgCtx.bRow`). This is the only non-listed fact.

### (b) Proof route (per shell `k ∈ range (shellCountLong+1)`, ordered pair `i ≠ j`)
Put `r = shellScaleLong β N k`, `m = mLong β κ N`, `C := Λ r / N`, `u = ‖(Zs i).2-(Zs j).2‖`,
`V = visitTimeR e.ctx (3r) m t (Zs i)(Zs j)`, `W = angleBr (…)`, `b = e.Bi Cb N t Zs i`, `v = ‖ev i‖`.
1. Take `hcaps k hk i j` (the `ShortAvgCapsAt`, FinalDefs L44): witnesses `X Y` and the generic bounds `Bu, B, slopes`.
   If `r ≤ u`, the second block gives explicit visit-weighted `B₁ = Λ(u/(N m r²))V`,
   `X₁ = Λ((1/r²+u/r³)/N)V`, `Y₁ = Λ((1/r²+m u/r³)/N)V` (this is when `ShortAvgIsMedium` holds, because
   `r < L^{-20} < L^{-5} < u`). If `r > u` take `B₁ := B₀`, `X₁ := X₀`, `Y₁ := Y₀` (the min is then trivial).
2. `shortAvg_mixed_pair_cap` (MixedCap.lean:22), with `B₀ = Λ/(N m r W)`, gives
   `F := min B₀ B₁ + min X₀ X₁ b + min Y₀ Y₁ v` and `B_cert ≤ F + 3C` plus `F ≤ 2Λ/(N m r)` and
   `F ≤ B₁+X₁ b+Y₁ v`. Its hypotheses: `hgraphB : m B₀ ≤ Λ/(N r)` (uses `W ≥ 1`), `hgraphG` (= CapsAt clause
   `X+m⁻¹Y ≤ Λ/(N r²)`), `hmM : m M ≤ 1`, `hsc : m² M ≤ r`.
3. `shortAvg_mixed_neighbourhood` (MixedCap.lean:299) turns the two slope families into the `∀ᶠ` hypotheses
   needed by the charge theorem. Set `BX = min X₀ X₁ + m C`, `BV = min Y₀ Y₁ + m C`, `BB = min B₀ B₁ + C`.
4. `shortAvg_classify_pair` (MixedCap.lean:220) with `R = L^{-20}, U = L^{11/10}, S = L^{-5}, ε = cutoffScale`,
   `f := F`, `g := shortAvgMediumCost …` gives
   `F ≤ min(clip·V', FarCap) + [r<R ∧ u ≤ S ∧ 0<V] 2Λ/(N m r) + [r<R ∧ u<U ∧ S<u ∧ 0<V] g`.
   Here `g` is the medium cost (FinalDefs L89): its first branch is `F ≤ 2Λ/(N m r)` and its second branch is
   `F ≤ B₁+X₁ b+Y₁ v`. Note `shortAvgMediumCost` has `min`, the proof of `hg` is `le_min`.
5. Define the arrays of `shortAvg_actual_good_shell_charge` (MixedCap.lean:321):
   `A k i j = 3Λ r/N`; `R k i j = shortAvgOriginalAndSlowRow e.ctx Z Zs t m r_k R U S ε M Λ i j`
   (symmetric by `shortAvgOriginalAndSlowRow_symm`, MixedCap.lean:~190); `K k i j = Kb i j · 2Λ/(N m r_k)`;
   `M k i j = shortAvgMediumCost …` (b = `Bi i`, v = `‖ev i‖`). `M ≤ K` for `i ≠ j`: medium ⇒ `1 ≤ Kb` and
   `g ≤ 2Λ/(N m r)`; non-medium ⇒ `M = 0 ≤ K`.
6. Row budgets: `d k := shortAvgFarLevel … k + As · 2Λ/(N m r_k)` from `shortAvgOriginalAndSlowRow_sum`
   (MixedCap.lean:276) with `hclip := GoodTime.far_row` and `hcount := GoodTime.slow_card`;
   `c k := L^{1/10} · 2Λ/(N m r_k)` from the two degree hypotheses; `a k := 6 Λ r_k Q`: the number of
   ordered pairs `(i,j), i≠j`, not both in `G`, is at most `2 N |Gᶜ|` (prove by
   `1_{¬(i∈G ∧ j∈G)} ≤ 1_{i∉G}+1_{j∉G}` and `Finset.sum_le_sum`; `|Gᶜ| ≤ Q` is `GoodTime.card_le`).
7. The conclusion of the charge theorem is `Σ_k (a k + 2(d k + c k)|Gᶜ| + Σ_{i∈Sᶜ,j∈Sᶜ.erase i} M k i j)`.
   Bound `|Gᶜ| ≤ Q`, `d k + c k ≥ 0`, and compare with `shortAvgPointCost` (FinalDefs L159) term by term:
   it is literally `Σ_k (6Λ r_k Q + 2(farLevel_k + As X_k + L^{1/10} X_k) Q)`, `X_k = 2Λ/(N m r_k)`.

### (c) Missing
- one assembling lemma (call it `shortAvg_pointwise_of_ingredients`), steps 1-7; no new analysis;
- `Bi ≥ 0` (copy Final L141-146);
- the `ctx`/`sctx` visit identity (not needed here, only in Events).

## 2. ShortAvgNumericsStatement (FinalDefs.lean:260)

Verdict: OK. Difficulty: M.

### (a) Truth, with exact exponent arithmetic
Write `L = N^{1/42}`, `y = 42β-21 ∈ [0, 63/25]`. All kinks (of `a_*, a_0, e_0, M_1`) are at the single point
`y = 7/3` (`β = 5/9`): checked, `a_* = (29y-21)/10 = 14/3`, `21-3a_*/2 = (21+3y)/2 = 14`, `a_* = 2y = 14/3` there.
So breakpoints to test are `β = 1/2, 5/9, 14/25`. Values (κ → 0; `a = a_0+10κ, γ = a_0+9κ, e = e_0+12κ`):

| β | y | a_0 | e_0 | M_1 exp |
|---|---|---|---|---|
| 1/2 | 0 | 42/11 = 3.818 | 168/11 = 15.273 | 42/11 |
| 5/9 | 7/3 | 14/3 | 14 | 14/3 |
| 14/25 | 63/25 | 651/125 = 5.208 | 357/25 = 14.28 | 126/25 |

Exponent margins (positive = true; "min grid" = minimum over the 560-point grid, attained at the listed beta):

| inequality (power of L) | beta=1/2 | beta=5/9 | beta=14/25 | grid minimum |
|---|---|---|---|---|
| `L^{-20} ≤ m`: `20-e` | 4.727 | 6 | 5.72 | 4.727 (beta=1/2) |
| `m ≤ h = L^{-13}`: `e-13` | 2.273 | 1 | 1.28 | 1.00 (beta=5/9) |
| `m M ≤ L^{-5}`: `e-M_1-5` | 6.455 | 4.333 | 4.24 | 4.24 |
| `m² M ≤ eps`: `2e-M_1-(21+y)` | 5.727 | **0** | **0** | **0 for beta ≥ 5/9; margin is exactly +24κ - σ'** |
| `4 m η ≤ eps`: `e+(21-y)/2-(21+y)` | 4.77 | **0** | **0** | **0 for beta ≥ 5/9; margin +12κ** |
| `h η ≪ L^{-20}`: `13+(21-y)/2-20` | 3.5 | 2.33 | 2.24 | 2.24 |
| T1, `Σ 6Λ r_k Q`: `γ-2σ'` | 3.82 | 4.67 | 5.21 | 3.8 |
| T3a, `q FarCap_1 Q`: `22-a-e-2σ'` | 2.91 | 3.33 | 2.51 | 2.51 |
| T3b, `q FarCap_2 Q`: `22.1-y-a-e-2σ'` | 3.01 | 1.10 | **0.092** | **0.092 (beta=14/25); minus 22κ+2σ'** |
| T4/T5, `As X_k Q`: `21-e-y-2σ'` | 5.73 | 4.67 | 4.20 | 4.20 |
| T6, block term: `8-a-y-σ'` | 4.18 | 1.00 | **0.272** | **0.272; minus 10κ+σ'** |

So the statement is true, but with two tight spots: (i) at beta ≥ 5/9 the scale relation `m² M ≤ eps` holds only
because of the `+12κ` in `e`, hence it needs `σ' < 24κ` (this is the origin of `shortAvg_good_scales`'s
`σ ≤ c/2`, `c = κ/10`-type, `largecost_inequalities` Parameters.lean:46 uses `κ/10`); (ii) the total margin
`0.092 - 22κ - 2σ'` of T3b (this is why the paper has `L^{1.1}`). The statement quantifies
`∃ σcap a` before `σ'` and before all constants, and `a` before `N`, so both constraints can be met:

  `σcap := min (c_gs/2) κ` (with `c_gs` from `shortAvg_good_scales`, GoodScales.lean:30), `a := 1/20`.

Then `σ' ≤ κ < 1e-5`, `24κ - σ' ≥ 23κ > 0`, and every T-margin above is at least `0.0917 - 1e-5 > 1/20 + 1/100`
(the `+1/100` absorbs the polylog factors: `K+1 ≤ 5 log N`, `log N ≤ 4200 N^{1/4200} = 4200 L^{1/100}`,
`Real.log_le_rpow_div`, Mathlib `Analysis/SpecialFunctions/Pow/Real.lean:890`).
Other items:
- `Σ_k r_k ≤ 2 r_K < 8τ` since `r_K = 2^K eps`, `K = ⌈log₂(2τ/eps)⌉₊`, so `2^K ≤ 4τ/eps`. `Σ_k r_k⁻¹ ≤ 2/eps`.
  Also `m²M ≤ eps ≤ τ` needs `21+y ≥ γ` (true: `a_0 + 9κ ≤ 5.21`).
- The shells go up to `r ≈ 4τ`, but the statement sums the point cost over all shells, including those with
  `r ≥ L^{-20}` (where `As X_k` is an overcount). Harmless, margins above already include it.
- `N^k e^{-p}` with `k` arbitrary real: false only if `p` grew slower than `log N`; here `p = L^{a_exp}`,
  `a_exp ≥ 3.8`. Reuse the first 8 lines of `shortAvg_exception_cost_negligible`
  (StoppedTimes.lean:121-137): `shortAvg_block_union_negligible hβ hκ 0 (D+K) 1 zero_le_one` gives
  `exp (-p) ≤ N^{-(D+K)}`; with `D := a_num`-compatible: choose `D` so that `N^k * 2 exp(-p) ≤ L^{-a} p`, e.g. `D = 1 + |k|`.
- `shortAvgBlockIndices T h` has `card = ⌊T L^{13}⌋₊+1`. The lemma `shortAvgBlockIndices_card`
  (Transfer.lean:~145) only gives `(T+1) N`, which is too weak. Do not use it; use
  `shortAvg_retained_ennreal_budget` (RetainedCharge.lean:18), which is exactly T6 and gives
  `≤ ofReal (2 Ca² (Cv CΛ) (T+1) L^{σ'-1/4} p)` (it needs `β ≤ 14/25`, `κ < 1e-5`, which hold). To apply it, use
  `ι := ℕ`, `H j := Finset.range (Hc j)` (card = `Hc j`, `Finset.card_range`), `B j k := ofReal (Cv Λ/N · r_k⁻¹)`
  with `C := Cv CΛ`, `σ := σ'` (rewrite `Λ = CΛ L^{σ'}` and `ENNReal.ofReal` multiplicativity).
  That lemma uses `shortAvg_retained_block_scale` (AssemblyAux.lean, `p/(N h eps) ≤ L^{-1/4}`), consistent with
  my margin `0.272-10κ ≥ 1/4`.
- the conjunct `ShortAvgScales β κ N M` is exactly `shortAvg_good_scales` (three of the five fields, with
  `K := CA`, `Q := 1`) plus the two trivial exponent facts (`e ∈ (0,20]`, `e > 0`): `m_le_one` from `e>0`,
  `near_le_m` from `20-e ≥ 4.7`, `M_nonneg` from `CA ≥ 0`, `one_le` by `N₀ ≥ 1`.

### (b) Proof route
1. Obtain `c_gs` and set `σcap`, `a` as above. Fix `σ'` and the constants (no case split on `CΛ = 0` is needed here).
2. New exponent lemma `shortAvg_numeric_exponents` (suggested name), in the style of `largecost_exponents`
   (Parameters/ParametersAux.lean:19): `intro y a γ e …; clear_value; rcases max_choice … <;> linarith`. The
   inequalities to prove (with `κ ∈ (0,1e-5)`, `σ' ∈ (0, κ]`, `β ∈ [1/2,14/25]`):
   `20 - e ≥ 4`, `e ≥ 13+1`, `γ ≥ 3`, `21 + y ≥ γ`,
   `a + e - 22 + 2σ' ≤ -2`, `a + e + y - 221/10 + 2σ' ≤ -9/100`,
   `e + y - 21 + 2σ' + 1/10 ≤ -4`, `a + y - 8 + σ' ≤ -1/4`.
   The first four use only the case analysis over the three `max`es (same four `rcases` as in
   `largecost_exponents`). The `linarith` has to handle only `y ∈ [0, 63/25]` (from `hβ`).
3. Convert each exponent inequality to an `rpow` inequality with `largecost_logs` (ParametersAux.lean:60) and the
   lemma pattern `A ≤ B` from `Real.log A ≤ Real.log B` (Parameters.lean:85), or with `Real.rpow_le_rpow_of_exponent_le`
   after `← Real.rpow_add`.
4. Bound `pointCost` (FinalDefs L159): split into T1 (`Σ_k 6ΛQ r_k`), T2 (`Σ_k 4ΛCm Q (r_k + m²M)`), T3
   (`Σ_k 2 q FarCap Q`), T4/T5 (`Σ_k 2(As + L^{1/10}) X_k Q`); each is `≤ C · L^{-(1/20+1/100)} · p ·(K+1)`.
5. Block term via the retained lemma (above); the `N^k e^{-p}` term as above; sum in `ENNReal`
   (`ENNReal.ofReal_add`, `ENNReal.ofReal_mul`); choose `C` and `N₀` (from `shortAvg_good_scales`, `shortAvg_absorb_small_power`
   GoodScales.lean:16, `log N ≤ 4200 L^{1/100}`).

### (c) Missing
`shortAvg_numeric_exponents` and the five conversions of step 4; everything else is proved.
Caveat for any future change of constants: the numerics fail if the exponent `11/10` of `U` is lowered below `1.008`
(T3b margin `0.092`), or if the block length exponent `13` is raised above `13.27` (T6 margin `0.272`).

## 3. ShortAvgBlockStatement (FinalDefs.lean:198)

Verdict: OK. Difficulty: M (many side conditions, no new idea).

### (a) Truth
Quantifiers: `∃ σ₀` then `∀ Cs`, `∃ Cd Cr Cv`, then `∀ CM σ' (σ' ≤ σ₀)`, `∃ N₀`. So `Cd, Cr, Cv` may depend on `Cs`
(and the datum) but not on `CM`. This is enough: they are `Cd = 4`, `Cr = 4`, `Cv = 128·4` below, independent of `CM`;
`N₀` absorbs `CM`.
- Constraint on `σ₀`: `m² M ≤ r` for all shells `r ≥ eps` needs `σ' < 24κ` when `β ≥ 5/9` (table, section 2); take
  `σ₀ := min κ (c_gs/2)`. `σ'` is allowed to be negative (all needed inequalities only get easier).
- `h = L^{-13}` vs `m = L^{-e}`: `e ≥ 14 > 13` for all `β` (min over grid 1.0013 above 13), so `b + m ≤ a + J` with
  `b = a+h`, `J = 2h`. This is why `J = 2h` appears in `shortAvgTubeRel`.
- The `u` window: medium means `L^{-5} < u < L^{11/10}`; required `4Cδ + 2AJ + 2ε' ≤ u/2` with `δ = max(Cs,1)η`,
  `η = L^{-(21-y)/2} ≤ L^{-9.24}`, `J = 2L^{-13}`: `u ≥ L^{-5}` dominates (margin ≥ 4.2 in the exponent), true for large `N`.
  `m M ≤ u`: margin `e-M_1-5 ≥ 4.24`. `m² M ≤ r`: only margin `24κ - σ'`, see above.
- Tube radii (`D`, `R`): `D := Cd L^{11/10}` with `3r + 2(1+2C)Cδ·m + 2uJ + 2u ≤ 5 L^{11/10}`; `R := Cr L^{-20}` with
  `3r + 2(1+2C)Cδ(m+J) ≤ 4 L^{-20}` which holds since `h η = L^{-13-(21-y)/2}` and `-13-(21-y)/2 ≤ -22.24 < -20`
  (margin 2.24 at `β = 14/25`) and `m η ≤ L^{-12κ} eps ≪ L^{-20}`. So `Cd = 5`, `Cr = 4` work. The visit radius
  constant `Cv_lemma := 4` (`3r + 2(1+2C)Cδ m ≤ 4r` because `m η ≲ L^{-12κ} eps ≤ eps ≤ r`) gives `Cv := 128·4`, since
  the lemma returns `ofReal ((4Λ)(32 Cv_lemma/(N r)))`.
- `Cs` versus `η`: the hypothesis of the lemma is `‖z t - q‖ ≤ Cδ` with `z = tl`-mark and `q = Φ`-mark, i.e. needs `η ≤ Cδ`.
  So instantiate the lemma with `δ := max Cs 1 * η` (the closeness hypothesis `hclose` remains true for the larger `δ`), not
  `δ := Cs η` (otherwise `Cs < 1/C` would break `shortAvg_shiftMap_continued_marks`'s `η ≤ Cδ`). `Cd, Cr, Cv, N₀`
  are chosen after `Cs`, so this is fine.
- `1 ≤ C`: take `C := max Lip 1` with `Lip` from `shortAvgVp_consts` (ShortAverageTube.lean).
- The tube conclusion is asked only for `t ∈ H` with `ShortAvgIsMedium` (this includes `0 < visitTimeR`), exactly the
  last conjunct of `shortAvg_actual_medium_block`. No claim for non-medium times. Correct.
- Diagonal `i = j`: `u = 0`, never medium (`L^{-5} < u` fails): cost is `0`, take `major := 0`.
- `Λ ≥ 0` arbitrary (no relation to CapsAt needed): the cost `shortAvgMediumCost` is explicit in `Λ`, `V`, `u`, `b`, `v`.

### (b) Proof route (fix `k i j`, `H`, `bi vi`)
Put `H' := {t ∈ H | ShortAvgIsMedium q.env.ctx N m r_k t (Zs i)(Zs j)}`, `z t := q.tl t (q.Φ t Z₀) i`,
`z' t := q.tl t (q.Φ t Z₀) j`, `B t := Λ(u(t)/(N m r²)) w(t)`, `Gx t := Λ((1/r²+u/r³)/N) w(t)`,
`Gv t := Λ((1/r²+m u/r³)/N) w(t)`, `w(t) = visitTimeR q.env.ctx (3r) m t (z t) (z' t)`.
1. Positivity/scales for `N ≥ N₀`: `hN : 0 < N`, `hm : 0 < m ≤ 1`, `m ≤ h` (exponent), `hMR : m² M ≤ r` and
   `m M ≤ L^{-5}` from `shortAvg_good_scales` (`K := CM`, `Q := 4`) and `eps ≤ r_k`.
2. Marks: for `t ∈ H'` (so `t ∈ [a,a+h]`, `t ≤ ts`, `t ∈ [0,T]`) `shortAvg_shiftMap_continued_marks`
   (GoodInputs.lean:15) gives `hmarks` (positions equal, `‖z-q‖ ≤ η ≤ Cδ`, `‖(z.2-z'.2)-(q.2-q'.2)‖ ≤ 2η`) with
   `q := shortAvgExtended Φ φ ts Z₀ t i`.
3. Lipschitz constant `C`, field bound `A := C₁` (from `vp_bounds_long`: `VPBoundsLong.field_le`,
   S2Law/VPBoundsLong.lean:30, used with `hV f hS.sol hS.init φ hS.char` as in `capEnv_facts`, CapAux.lean:122-128),
   flow Lipschitz on `[−1, T+2]` (`shortAvgVp_consts`).
4. Apply `shortAvg_actual_medium_block` (ActualMedium.lean:18) with `a, b := a+h, J := 2h, D := Cd L^{11/10},
   R := Cr L^{-20}, r := r_k, δ := max Cs 1 * η, H := H'`, `bx := bi, bv := vi` and `hpair`: `B`, `Gx`, `Gv` by `le_rfl`, `bi t ≤ m M`,
   `vi t ≤ M` by hypothesis. It returns `major` measurable, the domination of
   `H'.indicator (ofReal (B+Gx bx+Gv bv))`, `∫ major ≤ ofReal ((4Λ)(32·4/(N r)))` and the tube membership for
   `t ∈ H'` with `0 < visit`.
5. For `t ∈ H` domination of the actual cost: if `t ∈ H'`, `shortAvgMediumCost = min(graph, weighted) ≤ weighted =
   B + Gx bi + Gv vi` (unfold, `min_le_right`); if `t ∉ H'` the cost is `0` (`if_neg`). `shortAvgExtended Φ φ ts Z₀ a i = Φ a Z₀ i`
   since `a ≤ ts` (`shortAvgExtended` is `if s ≤ ts then Φ s Z₀ i`, Deterministic.lean:173) gives the tube statement
   in the form required.
6. `H = ∅` (no `t`): all claims trivial (but then the tube conjunct is vacuous).

### (c) Missing
Only the instantiation (step 1 constants and step 5). `shortAvg_actual_medium_block` is proved (assuming its file builds).

## 4. ShortAvgEventsStatement (FinalDefs.lean:228)

Verdict: OK. Difficulty: H (length, constants, measurability), no missing mathematics.

### (a) Truth, quantifiers
`∃ c₁₀ θ` first (take the minimum of those of `shortAvg_setup_basic_test_budget_capped` (SetupTests.lean:18) and
`shortAvg_setup_ae_regular` (SetupRegular.lean:18)); then `∀ c₁ cc σ`, `∃ σ'` (from `…_capped`, which gives
`σ' ≤ σ`, `σ' ≤ σcap`, `0 < σ'`), then `∀ B Cs D CΛ Cd Cr`, `∃ CA Cm Ca Co CP k`. This order is what the ingredients give:
`CA` is produced after `A, C₁, C₂` in `…_capped`, `A := max 1 (B+2)`, `C₁ := 48(L+1)+1` (`L` of `ShiftHyp`),
`C₂` from `shortAvg_stopped_occupation` (BadTimes.lean:71, after `C₁, Cs, D`). `CΛ` enters only through `Λ` in the far-row test and
`Cm`, and `Cd, Cr` only in `Ca` (sparse constant of `shortAvgVp_block_mesh_transfer`, Transfer.lean:203). Nothing depends on
`CA` circularly: the far-row lemma holds for any `M ≥ 0` with `m M ≤ 1`.
Details that must not be forgotten:
- `CA ≥ 0`: the test lemma produces some `CA`; replace by `max CA 0`; the bad set only shrinks (all three thresholds
  `A, B, U` of `shortAvgBadTests` (Slice.lean:74) are `CA · …` and the tests are `A < …`).
- `Λ = 0` (`CΛ = 0`): the lemma `shortAvg_stopped_clipped_rows_of_datum` (RowBudget.lean:155) needs `0 < Bcap`
  (`FarCap > 0`), false for `Λ = 0`. Then `far_row` is trivial: `clipCoeff = 0`, `min 0 _ = 0 ≤ farLevel` (level `≥ 0`).
  Do the case split `by_cases hΛ : CΛ = 0`.
- the combined exceptional set is `E := Etests ∪ Efar`, measurable. `Efar := (fun s => (s.1, q.Φ s.1 s.2))⁻¹' Efar'` with
  `Efar'` from `shortAvg_clipped_rows_bad_measurable` (RowBudget.lean:73) and `Measurable` of `Φ` (`IsParticleFlow.long_facts`,
  AssemblyAuxFlow.lean:58, continuity of `uncurry Φ`).
  Threshold budgets add: `shortAvg_stopped_test_union` (TestUnion.lean:22); both tests with `A := B+2` give thresholds
  `exp(-p)` each, total `2 exp(-p)` which is the threshold in the statement; probability `≤ 2 T exp(-p) ≤ CP N^{-D}` for
  large `N` (`shortAvg_block_union_negligible`, Transfer.lean).
- `shortAvg_stopped_clipped_rows_of_datum` is stated with `e.sctx` in `visitTimeR`; `ShortAvgGoodTime.far_row` uses `e.ctx`:
  identical by `rfl` (see section 0). `R := 4`, `K := shellCount+1 ≤ 5 log N ≤ exp α` with `α := log N` (RowAux.lean:66);
  `Co ≥ A+2` absorbs `A p + α + log N ≤ Co p` for large `N` (`p ≥ L^{3.8}`).
- `visit_le`: `shortAvg_shiftMap_visit_le` (ShiftedRows.lean:17) with hypothesis `4 m η ≤ r`, from `shortAvg_good_scales`
  (`Q := 4`); this is the tight `+12κ` margin (section 2). Also `hLm : L m² ≤ 1/4`, `hLip` from `ShiftHyp.lip` (TwoAux.lean:212),
  times `t+s ≥ −m ≥ −1`.
- `slow_card`: `shortAvg_shiftMap_verySlow_count` (ShiftedRows.lean:46) gives `≤ 729 C₂ (log N + 8) ≤ Co log N` for `Co ≥ 729 C₂·(1+8/log 3)`;
  hypothesis `hocc : OccupationCondition … Z` for the ORIGINAL marks `Z = q.Φ t Z₀` (from `Z₀ ∉ F`, closeness, `t ≤ ts`) and
  `48(L+1) < C₁`.
- `eVelPath (shiftPath Φ tl t Z)` versus the statement's `eVelPath (fun s => tl s (Φ s Z₀))`: `shiftPath_flow`
  (AssemblyAuxFlow.lean:77) with `hg` from `IsParticleFlow.long_facts`; needed to translate `shortAvg_good_basic_inputs`
  (GoodInputs.lean:41) conclusions into `ShortAvgGoodTime.ev_le`.
- The poly bound `shortAvgCost q Z₀ t ≤ N^k` and the regularity `(t, Φ t Z₀) ∈ regSet` are a.e. in `Z₀` and a.e. in `t ∈ Ioo 0 T`
  (`shortAvg_setup_ae_regular`); transport to `Icc 0 ts` is free (endpoints are `volume`-null, `ae_restrict` +
  `Measure.restrict_congr_set Ioo_ae_eq_Icc`).
- `F`: `Focc ∪ Fsparse`, `Focc` from `shortAvg_stopped_occupation` and `Fsparse` is the set of `shortAvgVp_block_mesh_transfer`
  (its inner condition is only `∀ t ≤ ts, logRatio ≤ B p`, which is weaker than `shortAvgStop` ⇒ fine by monotonicity).
  Probability `≤ CD N^{-D} + (T+1) N^{-D}`.
- Fresh good-time assembly for `t ∈ Icc 0 ts` outside `E` and with `Z₀ ∉ F` uses `shortAvg_good_basic_inputs`:
  `Bi_le` is `Bi ≤ CA L^{σ'}(m M_1) = m·M` by `ring`; `ev_le: ≤ CA L^{σ'} M_1 = M`; `card_le: ≤ CA L^{σ'} p = Q`; `near: ≤ η`.

### (b) Proof route
1. Choose `c₁₀, θ` (min of two). 2. Given `c₁ cc σ` get `σ'`. 3. Given `B Cs D CΛ Cd Cr` produce, in this order:
   `Lip, field` from `capEnv_facts`; `C₁`; `C₂, CD` (occupation); `A := max 1 (B+2)`; `CA` (test lemma); `Cm` (datum constant of
   the far-row lemma); `Ca` (mesh transfer); `Co`; `CP := CD + T+1 + 2T+…` (any bound); `k` (regular lemma); `N₀ := max` of all.
4. Take `F := Focc ∪ Fsparse`, `E := Etests ∪ Efar`. 5. For `Z₀ ∉ F`, `ts ≤ T`, stop: sparse rows from the definition of `Fsparse`
   (for `j h ≤ ts`); a.e. good times from `shortAvg_good_basic_inputs` + far row + slow row + visit_le.
   Final (L152-157) shows exactly how the consumer unpacks the conclusion.

### (c) Missing
No mathematics. The `ctx = sctx` rewrite, the union of two budgets, `CA ≥ 0`, the case `Λ = 0`, `shiftPath_flow`.

## 5. Quick list of tight margins (do not weaken constants)

- `m² M ≤ eps` for `β ≥ 5/9`: margin `24κ - σ'` (hence `σ' < 24κ`).
- `4 m η ≤ eps` for `β ≥ 5/9`: margin `12κ`.
- `p·FarCap₂ Q ≪ p` at `β = 14/25`: margin `0.092 - 22κ - 2σ'` (the exponent `11/10` of `U`).
- `p²/(N h eps) ≪ p`: margin `0.272 - 10κ - σ'` (block length `L^{-13}`).
Everything else has margin ≥ 1.

## 6. What a prover should do, in order
1. Fix the two bugs in Final (section 0). 2. Numerics exponent lemma (section 2, step 2), then numerics statement.
3. Block statement (section 3), the smallest. 4. Pointwise (section 1). 5. Events (section 4), last: it uses the
largest number of hypotheses of Final.
