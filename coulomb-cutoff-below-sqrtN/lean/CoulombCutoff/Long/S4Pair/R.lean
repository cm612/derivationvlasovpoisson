module

public import CoulombCutoff.Long.S4Pair.WeightDeriv
public import CoulombCutoff.Long.S4Pair.RAux
public import CoulombCutoff.Long.S4Pair.RAbs

/-!
# rev3 §4.3: the long sum, the function `R` and the maximal set `𝒢` (node B.4.10)

Realises L1256-1272: in `P_0` the change from the full long sum `∑_{i<j} P^τ_{ij}` costs `≪ p` by
absolute row Bernstein, with row bound `≼ τ² + p/(Nε)` for both times; in the sum of `B^τ` the row
bound is `≼ τ + p/(Nτε) ≪ 1`.  `R` is `eq:R` (`PairEnv.Rlong`, defined in `Defs`); `𝒢` is chosen
"of maximal cardinality subject to the above row conditions, ties broken in a fixed order; this
choice is measurable and independent of `A` and of the colouring" (Q10, Q19).

Lean form: (i) `P0_sub_long_le` and `rows_abs_bound` are `PairFixedTime`; (ii)
`goodSet_maximal`: for every `σ` there is a function `𝒢(t, Z̃)` (independent of `A` and of any
colouring) returning an `IsMaximalRowGood` set, whose membership sets `{(t, Z̃) | i ∈ 𝒢(t, Z̃)}`
are measurable; (iii) `Rlong_nonneg`.
Differs from the paper: the fixed order for ties is not displayed (existence only, no choice
function in the statement); `Rlong` takes the vector `e`, the set `𝒢` and the constant `Cb` of `B`
as arguments.

Main declarations: `P0_sub_long_le`, `rows_abs_bound`, `goodSet_maximal`, `Rlong_nonneg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `|P_0 - ∑_{i<j} P^τ_{ij}| ≪ p` (rev3 L1256-1259; B.4.10). -/
def P0SubLongStatement : Prop :=
  PairFixedTime fun N _ c₁ _ _ CA e t Z =>
    |e.P0 N t Z - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1256-1259 (B.4.10). Route: absolute row Bernstein (`rabs_P0_sub_long_le`: the pairs
with an end outside the row-good set of `rowGood_exists_long` cost `#𝒢₀ᶜ` absolute rows). -/
theorem P0_sub_long_le : P0SubLongStatement :=
  rabs_P0_sub_long_le

/-- Absolute rows: `∑_j |P^l_{ij}| ≼ τ² + p/(Nε)` for `l ∈ {m, τ}` and
`∑_j |B^τ_{ij}| ≼ τ + p/(Nτε) ≪ 1` (rev3 L1259-1262; B.4.10).  The `≪ 1` is the bracket
itself: `τ + p/(Nτε) ≤ L^{-c₁}`, `c₁` chosen before `σ` (no `L^σ` on it, as printed; G19). -/
def RowsAbsStatement : Prop :=
  PairFixedTime fun N σ c₁ _ _ CA e t Z =>
    ∀ i, (∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        ∑ j ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z j)| + |e.primP N l t (Z j) (Z i)|) ≤
          CA * lScale N ^ σ * (tauLong e.β e.κ N ^ 2 +
            pLong e.β e.κ N / ((N : ℝ) * cutoffScale e.β N))) ∧
      ∑ j ∈ Finset.univ.erase i,
          (|e.primB N (tauLong e.β e.κ N) t (Z i) (Z j)| +
            |e.primB N (tauLong e.β e.κ N) t (Z j) (Z i)|) ≤
        CA * lScale N ^ σ * (tauLong e.β e.κ N +
          pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N)) ∧
      tauLong e.β e.κ N + pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N) ≤
        lScale N ^ (-c₁)

/-- rev3 L1259-1262 (B.4.10). Route: absolute row Bernstein, `eq:rowg`
(`rabs_rows_abs_bound`). -/
theorem rows_abs_bound : RowsAbsStatement :=
  rabs_rows_abs_bound

/-- **The maximal set `𝒢`** (rev3 L1263-1272; B.4.10): an explicit function of `(t, Z̃)`
and `σ` only (so independent of `A` and of the colouring) returning a maximal row-good set,
with measurable membership. -/
def GoodSetMaximalStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
  PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ σ : ℝ, 0 < σ →
    ∃ 𝒢fun : ℝ → Config N → Finset (Fin N),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood
        ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ (𝒢fun t Z)) ∧
      ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun q.1 q.2}

/-- Clamping the time in a function of `(t, Z̃_i, Z̃_k)` keeps it measurable (B.4.10). -/
theorem rowg_measurable_clamp {α : Type*} [MeasurableSpace α] {T : ℝ} {N : ℕ} {i k : Fin N}
    {G : ℝ → Phase → Phase → α}
    (hG : Measurable fun q : ℝ × Config N => G q.1 (q.2 i) (q.2 k)) :
    Measurable fun q : ℝ × Config N => G (clampT T q.1) (q.2 i) (q.2 k) :=
  hG.comp (((continuous_clampT T).measurable.comp measurable_fst).prodMk measurable_snd)

/-- **Measurability of the row conditions** (rev3 L1268-1272 "this choice is measurable",
Q10, Q19; B.4.10): for every fixed `S ⊆ [N]`, the set of `(t, Z̃)` at which `S` is row-good is
measurable (time clamped to `[0, T]`).  Risk: high (measurability of `Vvis`, `Zstar`, `HDg` in `(t, Z̃)` from `PairSol`). -/
theorem rowGood_measurableSet : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ,
    ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ σ : ℝ, 0 < σ → ∀ S : Finset (Fin N),
    MeasurableSet {q : ℝ × Config N | IsRowGoodLong
      ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N (clampT T q.1) q.2 σ S} := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD f φ N Kε ob hS σ hσ S
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hV : ∀ i k : Fin N,
      Measurable fun q : ℝ × Config N => e.Vvis N (clampT T q.1) (q.2 i) (q.2 k) := fun i k =>
    rowg_measurable_clamp (G := e.Vvis N) (rowg_measurable_Vvis e N hS.two_le hS.sol hS.char i k)
  have hZ : ∀ i k : Fin N,
      Measurable fun q : ℝ × Config N => e.Zstar N (clampT T q.1) (q.2 i) (q.2 k) := fun i k =>
    rowg_measurable_clamp (G := e.Zstar N) (rowg_measurable_Zstar e N hS.two_le hS.sol hS.char i k)
  have hH : ∀ i k : Fin N,
      Measurable fun q : ℝ × Config N => e.HDg N (clampT T q.1) (q.2 i) (q.2 k) := fun i k =>
    rowg_measurable_HDg hD hS i k
  exact rowg_measurableSet_of_measurable e (clampT T) N σ S hV hZ hH

/-- rev3 L1268-1272 (B.4.10, Q10, Q19). Route: greedy by cardinality, ties in a fixed order. -/
theorem goodSet_maximal : GoodSetMaximalStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD f φ N Kε ob hS σ hσ
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hmeas : ∀ S : Finset (Fin N),
      MeasurableSet {q : ℝ × Config N | IsRowGoodLong e N (clampT T q.1) q.2 σ S} :=
    rowGood_measurableSet ω T β c C₀ κ χ W n fin ϕ Cg hD f φ N Kε ob hS σ hσ
  classical
  let r : Finset (Fin N) → ℕ := fun S => (Fintype.equivFin (Finset (Fin N)) S : ℕ)
  have hr : Function.Injective r := fun a b h =>
    (Fintype.equivFin (Finset (Fin N))).injective (Fin.ext h)
  let Sel : ℝ × Config N → Finset (Fin N) → Prop := fun q S =>
    IsMaximalRowGood e N (clampT T q.1) q.2 σ S ∧
      ∀ S', IsMaximalRowGood e N (clampT T q.1) q.2 σ S' → r S ≤ r S'
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hex : ∀ q : ℝ × Config N, ∃ S, Sel q S := by
    intro q
    have hne : ∃ S, IsRowGoodLong e N (clampT T q.1) q.2 σ S := by
      refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
      exact fun _ => hD0
    obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun S : Finset (Fin N) => IsRowGoodLong e N (clampT T q.1) q.2 σ S)
      (fun S => S.card) (by
        obtain ⟨S, hS⟩ := hne
        exact ⟨S, by simpa using hS⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₀ hmax
    have hM : ∃ S, IsMaximalRowGood e N (clampT T q.1) q.2 σ S :=
      ⟨S₀, hS₀, fun S' hS' => hmax S' hS'⟩
    obtain ⟨S, hSM, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun S : Finset (Fin N) => IsMaximalRowGood e N (clampT T q.1) q.2 σ S) r (by
        obtain ⟨S, hS⟩ := hM
        exact ⟨S, by simpa using hS⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hSM hmin
    exact ⟨S, hSM, fun S' hS' => hmin S' hS'⟩
  have huniq : ∀ q S S', Sel q S → Sel q S' → S = S' := fun q S S' h h' =>
    hr (le_antisymm (h.2 S' h'.1) (h'.2 S h.1))
  refine ⟨fun t Z => Classical.choose (hex (t, Z)), fun t ht Z => ?_, fun i => ?_⟩
  · have h := (Classical.choose_spec (hex (t, Z))).1
    rwa [show clampT T t = t from clampT_of_mem ht] at h
  have hSelMeas : ∀ S, MeasurableSet {q : ℝ × Config N | Sel q S} := by
    intro S
    have hMax : ∀ S, MeasurableSet {q : ℝ × Config N | IsMaximalRowGood e N (clampT T q.1) q.2 σ S} := by
      intro S
      have : {q : ℝ × Config N | IsMaximalRowGood e N (clampT T q.1) q.2 σ S} =
          {q | IsRowGoodLong e N (clampT T q.1) q.2 σ S} ∩
            ⋂ S', ({q | IsRowGoodLong e N (clampT T q.1) q.2 σ S'}ᶜ ∪ {_q | S'.card ≤ S.card}) := by
        ext q; simp [IsMaximalRowGood, imp_iff_not_or]
      rw [this]
      refine (hmeas S).inter (MeasurableSet.iInter fun S' => ?_)
      exact (hmeas S').compl.union (MeasurableSet.const _)
    have : {q : ℝ × Config N | Sel q S} =
        {q | IsMaximalRowGood e N (clampT T q.1) q.2 σ S} ∩
          ⋂ S', ({q | IsMaximalRowGood e N (clampT T q.1) q.2 σ S'}ᶜ ∪ {_q | r S ≤ r S'}) := by
      ext q; simp [Sel, imp_iff_not_or]
    rw [this]
    refine (hMax S).inter (MeasurableSet.iInter fun S' => ?_)
    exact (hMax S').compl.union (MeasurableSet.const _)
  have : {q : ℝ × Config N | i ∈ Classical.choose (hex (q.1, q.2))} =
      ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin N) => i ∈ S), {q | Sel q S} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h; exact ⟨_, h, Classical.choose_spec (hex (q.1, q.2))⟩
    · rintro ⟨S, hi, hSel⟩
      rw [huniq q _ S (Classical.choose_spec (hex (q.1, q.2))) hSel]; exact hi
  rw [this]
  exact Finset.measurableSet_biUnion _ fun S _ => hSelMeas S

/-- `R ≥ 0` (rev3 `eq:R`; B.4.10), for a constant `Cb ≥ 0` of `B`. -/
theorem Rlong_nonneg (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) (N : ℕ) (t : ℝ) (Zn : Config N)
    (ev : Fin N → Pos) (𝒢 : Finset (Fin N)) : 0 ≤ e.Rlong Cb N t Zn ev 𝒢 := by
  have hε : 0 ≤ cutoffScale e.β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hm : 0 ≤ mLong e.β e.κ N := Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hB : ∀ i, 0 ≤ e.Bi Cb N t Zn i := fun i => by
    unfold PairEnv.Bi AvgCtx.bRow
    refine Finset.sum_nonneg fun k _ => ?_
    unfold AvgCtx.bPair
    refine mul_nonneg (div_nonneg hCb (Nat.cast_nonneg _)) ?_
    refine intervalIntegral.integral_nonneg hm fun s _ => ?_
    split_ifs
    · exact Real.rpow_nonneg (add_nonneg hε (norm_nonneg _)) _
    · exact le_refl _
  unfold PairEnv.Rlong
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_refl _
  · have := hB i
    positivity

end CoulombCutoff
