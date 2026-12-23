module

public import CoulombCutoff.Long.S4Pair.ShortAverageGoodScales
public import CoulombCutoff.Long.S4Pair.ShortAverageMixedCap
public import CoulombCutoff.Long.S4Pair.ShortAverageActualMedium
public import CoulombCutoff.Long.S4Pair.ShortAveragePairEnvelopes
public import CoulombCutoff.Long.S4Pair.ShortAverageRetainedCharge
public import CoulombCutoff.Long.S4Pair.ShortAverageRowBudget
public import CoulombCutoff.Long.S4Pair.ShortAverageShiftedRows
public import CoulombCutoff.Long.S4Pair.ShortAverageSetupRegular
public import CoulombCutoff.Long.S4Pair.ShortAverageContinuedPair

/-!
# rev3 §4.7, `∫ R ≪ p`: statements of the final assembly (node B.4.14)

The proof of `int_R_small` (rev3 L1448-1507) is glued from four statements.

* `ShortAvgPointwiseStatement`: at one good time the remainder `R` is at most a small multiple of
  `p` plus the medium pairs of the block-exceptional labels (rev3 L1460-1476, L1488-1492).
* `ShortAvgBlockStatement`: on one block of length `h = L^{-13}` a medium pair is an edge of the
  graph of the block start, and its integrated cost is `≼ 1/(N r)` (rev3 L1478-1487, L1493-1505).
* `ShortAvgEventsStatement`: the good events (occupation, sparse block graphs, exceptional times of
  exponentially small length; rev3 L1455-1459, L1488).
* `ShortAvgNumericsStatement`: the total is `≤ C L^{-a} p` (rev3 L1505-1507).

Main declarations: `ShortAvgSetup.env`, `shortAvgMediumCost`, `ShortAvgScales`,
`ShortAvgGoodTime`, `shortAvgPointCost` and the four statements.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- The pair environment of a short-average setup. -/
noncomputable abbrev ShortAvgSetup.env {ω T β c C₀ κ Cb cc c₁ σ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} {N : ℕ}
    (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N) : PairEnv :=
  ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩

/-- The body of `shortAvg_actual_shell_caps` at one pair. -/
def ShortAvgCapsAt (N : ℕ) (Λ : ℝ) (e : PairEnv) (t l : ℝ) (k : ℕ) (z z' : Phase) : Prop :=
  let r := shellScaleLong e.β N k
  let Q := e.shellKernelLong N k
  let P := fun a => e.ctx.primPQ Q N l t a z'
  let B := |e.ctx.primBQ Q N l t z z'|
  let Bu := |e.ctx.primBUncQ Q N l t z z'|
  let u := ‖z.2 - z'.2‖
  let V := visitTimeR e.ctx (3 * r) l t z z'
  0 ≤ Λ ∧ B ≤ Bu + Λ * r / N ∧
  Bu ≤ Λ / (N * l * r * angleBr (z.2 - z'.2)) ∧ Bu ≤ Λ * V / (N * l * r ^ 2) ∧
  (∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
    (∀ x : Pos, ‖x - z.1‖ < r / 2 → |P (x, z.2) - P z| ≤ (X + Λ * l * r / N) * ‖x - z.1‖) ∧
    (∀ v : Pos, ‖v - z.2‖ < r / 2 → |P (z.1, v) - P z| ≤ (Y + Λ * l * r / N) * ‖v - z.2‖) ∧
    X + l⁻¹ * Y ≤ Λ / (N * r ^ 2) ∧
    (r ≤ 2 * l → X + l⁻¹ * Y ≤ Λ / (N * r ^ 2 * angleBr (z.2 - z'.2))) ∧
    X ≤ Λ * V / (N * r ^ 3) ∧ Y ≤ Λ * (r + l) * V / (N * r ^ 3)) ∧
  (r ≤ u →
    Bu ≤ Λ * (u / (N * l * r ^ 2)) * V ∧
    (∀ x : Pos, ‖x - z.1‖ < r / 2 →
      |P (x, z.2) - P z| ≤ (Λ * ((1 / r ^ 2 + u / r ^ 3) / N) * V + Λ * (l * r / N)) *
        ‖x - z.1‖) ∧
    (∀ v : Pos, ‖v - z.2‖ < r / 2 →
      |P (z.1, v) - P z| ≤ (Λ * ((1 / r ^ 2 + l * u / r ^ 3) / N) * V + Λ * (l * r / N)) *
        ‖v - z.2‖))

/-- `shortAvg_actual_shell_caps` with its body named. -/
theorem shortAvg_capsAt : CapShell fun N σ C e t l k z z' =>
    ShortAvgCapsAt N (C * lScale N ^ σ) e t l k z z' ∧ 0 ≤ C := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP σ hσ
  obtain ⟨C, N₀, h⟩ := shortAvg_actual_shell_caps ω T β c C₀ κ χ W n fin ϕ Cg hP σ hσ
  refine ⟨C, max N₀ 1, fun f φ N Kε ob hS hN t ht l hl k hk z z' => ?_⟩
  have h' := h f φ N Kε ob hS ((le_max_left _ _).trans hN) t ht l hl k hk z z'
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hL : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (by unfold lScale; positivity) _
  exact ⟨⟨mul_nonneg h'.1 hL, h'.2⟩, h'.1⟩

/-- The pairs of shell radius `r` that enter the block graph: `r < L^{-20}`,
`L^{-5} < |u| < L^{1.1}`, and a visit in the inner window (rev3 L1469, L1476-1480). -/
def ShortAvgIsMedium (c : AvgCtx) (N : ℕ) (m r t : ℝ) (z z' : Phase) : Prop :=
  r < lScale N ^ (-20 : ℝ) ∧ ‖z.2 - z'.2‖ < lScale N ^ (11 / 10 : ℝ) ∧
    lScale N ^ (-5 : ℝ) < ‖z.2 - z'.2‖ ∧ 0 < visitTimeR c (3 * r) m t z z'

open Classical in
/-- Cost of one medium pair at one time: the smaller of the graph cost `2Λ/(N m r)` and the
visit-weighted cost with the weights `b = B_i`, `v = |e_i|` (rev3 L1493-1502). -/
noncomputable def shortAvgMediumCost (c : AvgCtx) (N : ℕ) (Λ m r t b v : ℝ) (z z' : Phase) : ℝ :=
  if ShortAvgIsMedium c N m r t z z' then
    min (2 * Λ / (N * m * r))
      (Λ * (‖z.2 - z'.2‖ / (N * m * r ^ 2)) * visitTimeR c (3 * r) m t z z' +
        Λ * ((1 / r ^ 2 + ‖z.2 - z'.2‖ / r ^ 3) / N) * visitTimeR c (3 * r) m t z z' * b +
        Λ * ((1 / r ^ 2 + m * ‖z.2 - z'.2‖ / r ^ 3) / N) * visitTimeR c (3 * r) m t z z' * v)
  else 0

theorem shortAvgMediumCost_nonneg (c : AvgCtx) {N : ℕ} {Λ m r t b v : ℝ} (hΛ : 0 ≤ Λ)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hb : 0 ≤ b) (hv : 0 ≤ v) (z z' : Phase) :
    0 ≤ shortAvgMediumCost c N Λ m r t b v z z' := by
  have hV : 0 ≤ visitTimeR c (3 * r) m t z z' := ENNReal.toReal_nonneg
  unfold shortAvgMediumCost
  split_ifs
  · refine le_min (by positivity) (by positivity)
  · exact le_rfl

/-- Scale relations used at every good time. -/
structure ShortAvgScales (β κ : ℝ) (N : ℕ) (M : ℝ) : Prop where
  /-- `N ≥ 1`. -/
  one_le : 1 ≤ N
  /-- `M ≥ 0`. -/
  M_nonneg : 0 ≤ M
  /-- `m ≤ 1`. -/
  m_le_one : mLong β κ N ≤ 1
  /-- `L^{-20} ≤ m`. -/
  near_le_m : lScale N ^ (-20 : ℝ) ≤ mLong β κ N
  /-- `m M ≤ L^{-5}`. -/
  mM_le : mLong β κ N * M ≤ lScale N ^ (-5 : ℝ)
  /-- `m² M ≤ ε`. -/
  m2M_le : mLong β κ N ^ 2 * M ≤ cutoffScale β N

/-- The cap of the clipped far/fast rows. -/
noncomputable def shortAvgFarCap (β κ : ℝ) (N : ℕ) (Λ : ℝ) : ℝ :=
  2 * Λ / (N * mLong β κ N * lScale N ^ (-20 : ℝ)) +
    2 * Λ / (N * mLong β κ N * cutoffScale β N * lScale N ^ (11 / 10 : ℝ))

/-- The level of the clipped far/fast rows of shell `k` (`q` collects `A p + log N` terms). -/
noncomputable def shortAvgFarLevel (β κ : ℝ) (N : ℕ) (Λ M Cm q : ℝ) (k : ℕ) : ℝ :=
  2 * (2 * Λ * Cm * (shellScaleLong β N k + mLong β κ N ^ 2 * M) + q * shortAvgFarCap β κ N Λ)

/-- Everything used at one good time `t`, for the original marks `Z`, the shifted marks `Zs`, the
velocity errors `ev` and the row-good set `G` (rev3 L1455-1476). -/
structure ShortAvgGoodTime (e : PairEnv) (N : ℕ) (Cb t Λ M Cm q As Q : ℝ) (Z Zs : Config N)
    (ev : Fin N → Pos) (G : Finset (Fin N)) : Prop where
  /-- `B_i ≤ m M`. -/
  Bi_le : ∀ i, e.Bi Cb N t Zs i ≤ mLong e.β e.κ N * M
  /-- `|e_i| ≤ M`. -/
  ev_le : ∀ i, ‖ev i‖ ≤ M
  /-- `|𝒢ᶜ| ≤ Q`. -/
  card_le : ((Gᶜ).card : ℝ) ≤ Q
  /-- The shift is at most `η`. -/
  near : ∀ i, ‖Zs i - Z i‖ ≤ etaScale e.β N
  /-- Visits of shifted marks are visits of the original marks at a larger radius. -/
  visit_le : ∀ k ≤ shellCountLong e.β e.κ N, ∀ i j,
    visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i) (Zs j) ≤
      visitTimeR e.ctx (4 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Z i) (Z j)
  /-- Clipped far/fast rows. -/
  far_row : ∀ k ≤ shellCountLong e.β e.κ N, ∀ i, ∑ j ∈ Finset.univ.erase i,
    min (shortAvgClipCoeff N (mLong e.β e.κ N) (shellScaleLong e.β N k) M Λ *
        visitTimeR e.ctx (4 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Z i) (Z j))
      (shortAvgFarCap e.β e.κ N Λ) ≤ shortAvgFarLevel e.β e.κ N Λ M Cm q k
  /-- Few very slow neighbours. -/
  slow_card : ∀ k ≤ shellCountLong e.β e.κ N, shellScaleLong e.β N k < lScale N ^ (-20 : ℝ) →
    ∀ i, (((Finset.univ.erase i).filter fun j =>
      ‖(Zs i).2 - (Zs j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
      0 < visitTimeR e.ctx (3 * shellScaleLong e.β N k) (mLong e.β e.κ N) t (Zs i) (Zs j)).card
        : ℝ) ≤ As

/-- The part of the bound of `R` at a good time that is not on the heavy square of the block. -/
noncomputable def shortAvgPointCost (β κ : ℝ) (N : ℕ) (Λ M Cm q As Q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
    (6 * Λ * shellScaleLong β N k * Q +
      2 * (shortAvgFarLevel β κ N Λ M Cm q k +
          As * (2 * Λ / (N * mLong β κ N * shellScaleLong β N k)) +
          lScale N ^ (1 / 10 : ℝ) * (2 * Λ / (N * mLong β κ N * shellScaleLong β N k))) * Q)

/-- **Pointwise bound at a good time** (rev3 L1460-1476, L1488-1492). `S` are the block-good
labels, `Kb` the block graph (indicator), with all degrees `≤ L^{0.1}` as in
`ShortAvgSparseRows`. -/
def ShortAvgPointwiseStatement : Prop :=
  ∀ (e : PairEnv) (N : ℕ) (Cb t Λ M Cm q As Q : ℝ) (Z Zs : Config N) (ev : Fin N → Pos)
    (S G : Finset (Fin N)) (Kb : Fin N → Fin N → ℝ),
    0 ≤ Cb → 0 ≤ Λ → 0 ≤ Cm → 0 ≤ q → 0 ≤ As → 0 ≤ Q → ShortAvgScales e.β e.κ N M →
    ShortAvgGoodTime e N Cb t Λ M Cm q As Q Z Zs ev G →
    (∀ z z' : Phase,
      e.primP N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primPQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z' ∧
      e.primB N (mLong e.β e.κ N) t z z' =
        ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1),
          e.ctx.primBQ (e.shellKernelLong N k) N (mLong e.β e.κ N) t z z') →
    (∀ k ≤ shellCountLong e.β e.κ N, ∀ i j : Fin N,
      ShortAvgCapsAt N Λ e t (mLong e.β e.κ N) k (Zs i) (Zs j)) →
    (∀ i j, 0 ≤ Kb i j) → (∀ i j, Kb i j = Kb j i) →
    (∀ i, ∑ j ∈ S.erase i, Kb i j ≤ lScale N ^ (1 / 10 : ℝ)) →
    (∀ i ∈ S, ∑ j ∈ Finset.univ.erase i, Kb i j ≤ lScale N ^ (1 / 10 : ℝ)) →
    (∀ k ≤ shellCountLong e.β e.κ N, ∀ i j : Fin N, i ≠ j →
      ShortAvgIsMedium e.ctx N (mLong e.β e.κ N) (shellScaleLong e.β N k) t (Zs i) (Zs j) →
      1 ≤ Kb i j) →
    e.Rlong Cb N t Zs ev G ≤ shortAvgPointCost e.β e.κ N Λ M Cm q As Q +
      ∑ k ∈ Finset.range (shellCountLong e.β e.κ N + 1), ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i,
        shortAvgMediumCost e.ctx N Λ (mLong e.β e.κ N) (shellScaleLong e.β N k) t
          (e.Bi Cb N t Zs i) ‖ev i‖ (Zs i) (Zs j)

/-- **Medium pairs on one block** (rev3 L1478-1487, L1493-1505): for a set `H` of good times of the
block `[a, a+h]`, `h = L^{-13}`, before the stop `ts`, a medium pair at a time of `H` is an edge of
the reference graph at the actual marks `Φ_a(Z₀)`, and its cost on `H` has a measurable majorant
of integral `≤ Cv Λ/(N r_k)`. `M = CM L^{σ'} M_1` with `σ' ≤ σ₀`. -/
def ShortAvgBlockStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin ϕ : Phase → ℝ,
  ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ Cd Cr Cv : ℝ, 0 < Cd ∧ 0 < Cr ∧ 0 < Cv ∧
  ∀ CM σ' : ℝ, 0 ≤ CM → σ' ≤ σ₀ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Cb cc c₁ σ : ℝ,
  ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N,
  let M := CM * lScale N ^ σ' * M1Long β N
  let h := lScale N ^ (-(13 : ℝ))
  let m := mLong β κ N
  ∀ (Z₀ : Config N), ∀ ts ∈ Icc (0 : ℝ) T,
    (∀ t ∈ Icc (0 : ℝ) ts, ∀ i, phaseDist (q.Φ t Z₀ i) (q.φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) →
  ∀ Λ : ℝ, 0 ≤ Λ → ∀ a ∈ Icc (0 : ℝ) ts, ∀ H : Set ℝ,
    (∀ t ∈ H, t ∈ Icc a (a + h) ∧ t ≤ ts ∧
      ∀ i, ‖q.tl t (q.Φ t Z₀) i - q.Φ t Z₀ i‖ ≤ etaScale β N) →
  ∀ k ≤ shellCountLong β κ N, ∀ i j : Fin N,
    (∀ t ∈ H, ShortAvgIsMedium q.env.ctx N m (shellScaleLong β N k) t
        (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j) →
      (q.Φ a Z₀ i, q.Φ a Z₀ j) ∈ shortAvgTubeRel (shortAvgRefPos q.φ a) (2 * h)
        (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ)))) ∧
    ∀ bi vi : ℝ → ℝ, (∀ t ∈ H, 0 ≤ bi t ∧ bi t ≤ m * M ∧ 0 ≤ vi t ∧ vi t ≤ M) →
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ H, ENNReal.ofReal (shortAvgMediumCost q.env.ctx N Λ m (shellScaleLong β N k) t
        (bi t) (vi t) (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j)) ≤ major t) ∧
      (∫⁻ t in Icc a (a + h), major t) ≤
        ENNReal.ofReal (Cv * Λ / N * (shellScaleLong β N k)⁻¹)

/-- **The good events** (rev3 L1450-1459, L1488): outside a set of initial data `F` of probability
`O(N^{-D})` and off a measurable set `E` of times, of length `≤ 2 e^{-p}` along each stopped
trajectory outside a further event of probability `O(N^{-D})`, all fixed-time tests hold, and the
block graphs are sparse. `σ'` can be taken below any prescribed `σcap`. -/
def ShortAvgEventsStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin ϕ : Phase → ℝ,
  ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb → ∀ σcap : ℝ, 0 < σcap →
  ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ → ∀ σ : ℝ, 0 < σ →
  ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σcap ∧
  ∀ B Cs D CΛ Cd Cr : ℝ, 0 < B → 0 < Cs → 0 < D → 0 ≤ CΛ → 0 < Cd → 0 < Cr →
  ∃ CA Cm Ca Co CP k : ℝ, 0 ≤ CA ∧ 0 ≤ Cm ∧ 0 ≤ Ca ∧ 0 ≤ Co ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N,
  let p := pLong β κ N
  let M := CA * lScale N ^ σ' * M1Long β N
  let Λ := CΛ * lScale N ^ σ'
  let h := lScale N ^ (-(13 : ℝ))
  ∃ (F : Set (Config N)) (E : Set (ℝ × Config N)), MeasurableSet E ∧
    initialLaw fin N F ≤ ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) ∧
    initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs) E
      (ENNReal.ofReal (2 * Real.exp (-p)))) ≤ ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) ∧
    ∀ᵐ Z₀ ∂initialLaw fin N,
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), shortAvgCost q Z₀ t ≤ (N : ℝ) ^ k) ∧
      (Z₀ ∉ F → ∀ ts ∈ Icc (0 : ℝ) T, shortAvgStop q B Cs Z₀ ts →
        (∀ j ∈ shortAvgBlockIndices T h, (j : ℝ) * h ≤ ts →
          ShortAvgSparseRows (shortAvgBlockVisit (shortAvgRefPos q.φ ((j : ℝ) * h)) (2 * h)
            (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ))))
            (lScale N ^ (1 / 10 : ℝ)) Ca p (q.Φ ((j : ℝ) * h) Z₀)) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts), (t, Z₀) ∉ E →
          ShortAvgGoodTime q.env N Cb t Λ M Cm (Co * p) (Co * Real.log N)
            (CA * lScale N ^ σ' * p) (q.Φ t Z₀) (q.tl t (q.Φ t Z₀))
            (fun i => q.env.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i)
            (q.good t (q.tl t (q.Φ t Z₀))))

/-- **The numerical budget** (rev3 L1467-1476, L1505-1507): all scale relations hold for large `N`
and the total cost is at most `C L^{-a} p`. -/
def ShortAvgNumericsStatement : Prop :=
  ∀ β ∈ Icc (1 / 2 : ℝ) (14 / 25), ∀ κ ∈ Ioo (0 : ℝ) (1 / 100000), ∀ T : ℝ, 0 < T →
  ∃ σcap a : ℝ, 0 < σcap ∧ 0 < a ∧ ∀ σ' : ℝ, 0 < σ' → σ' ≤ σcap →
  ∀ CA CΛ Cm Ca Co Cv k : ℝ, 0 ≤ CA → 0 ≤ CΛ → 0 ≤ Cm → 0 ≤ Ca → 0 ≤ Co → 0 ≤ Cv →
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
  let p := pLong β κ N
  let M := CA * lScale N ^ σ' * M1Long β N
  let Λ := CΛ * lScale N ^ σ'
  let h := lScale N ^ (-(13 : ℝ))
  ShortAvgScales β κ N M ∧
  ∀ Hc : ℕ → ℕ, (∀ j ∈ shortAvgBlockIndices T h, (Hc j : ℝ) ≤ Ca * p) →
    ENNReal.ofReal (shortAvgPointCost β κ N Λ M Cm (Co * p) (Co * Real.log N)
        (CA * lScale N ^ σ' * p)) * ENNReal.ofReal T +
      ENNReal.ofReal ((N : ℝ) ^ k) * ENNReal.ofReal (2 * Real.exp (-p)) +
      ∑ j ∈ shortAvgBlockIndices T h, (Hc j : ℝ≥0∞) ^ 2 *
        ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          ENNReal.ofReal (Cv * Λ / N * (shellScaleLong β N k)⁻¹) ≤
    ENNReal.ofReal (C * lScale N ^ (-a) * p)

end CoulombCutoff
