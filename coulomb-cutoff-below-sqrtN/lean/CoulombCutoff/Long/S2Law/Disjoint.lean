module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S3Product.Disjoint
public import CoulombCutoff.Long.S2Law.DisjointAux
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Lemma 10 of rev3: disjoint tuples (`lem:disjoint`) and its corollary

Realises Lemma 10 of rev3 ("Disjoint tuples", `lem:disjoint`, L830-852; node B.2.4) and the
unnumbered corollary after it (R3.2.4a, L846-851): for `K_I ≥ 0` depending only on the variables
in an ordered tuple `I` of `r` distinct indices and weights `0 ≤ w_I ≤ 1` (possibly depending on
the whole configuration), `U = ∑_I w_I K_I`, `J = max_i ∑_{I ∋ i} w_I K_I`,
`B = E ∑_I K_I`: for all `n ≥ 1`, `u > 0`, `P(U ≥ u, 2 r n J ≤ u) ≤ (2B/u)^n`. This is the same
statement as rev4 `eq:disjoint` (A.S3.1, `disjoint_tuples_bound`); `disjoint_lemma` restates it
and is proved by that theorem.

The corollary is read as three claims:
* `disjoint_corollary` ("`B ≪ p` and `J ≪ 1` yield `U ≪ p` with parameter `A` where the incident
  bound holds, by `n = ⌈p⌉`", L846-848): scales `L = lScale N`, `p = pLong β κ N`;
* `disjoint_corollary_coinciding` ("if some indices coincide we use the lemma on the distinct
  indices after identification", L850-851): the same conclusion for the sum over all maps
  `I : Fin r → Fin N` (indices may coincide), the expectation hypothesis being on the whole sum
  (the classes of coincidence patterns are each dominated by it);
* `tree_incident_sum_le` ("for a product on a tree we bound the incident sum by summing from the
  leaves with each possible root", L848-849): a deterministic bound of the incident sum of a
  tree-shaped product of non-negative edge weights by `r ρ^{r-1}`, `ρ` a bound on all row and
  column sums (an extra claim made explicit; it is how `J ≪ 1` is checked in §3).

Differs from the paper (Q36): the weights are assumed measurable (as in A.S3.1); the condition
`2 r n J ≤ u` is written `∀ i, 2 r n (∑_{I ∋ i} w_I K_I) ≤ u` (no `max` over an empty index set);
`B` is a lower integral in `ℝ≥0∞`; `≪` is `≤ L^{-c}` with explicit `c > 0` chosen after the
hypothesised exponents and before `A`; `N ≥ N₀` depending on `A` and the exponents; the points are
i.i.d. from any probability measure.

Main declarations: `disjoint_lemma`, `disjoint_corollary`, `disjoint_corollary_coinciding`,
`tree_incident_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal


/-- `L = N^{1/42}` is eventually above any threshold raised to any positive power. -/
theorem disj_lScale_large {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ lScale N ^ c := by
  have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (c / 42)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop M)
  refine ⟨N₀, fun N hN => ?_⟩
  have : lScale N ^ c = (N : ℝ) ^ (c / 42) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; ring
  rw [this]; exact hN₀ N hN

/-- `a = aExp β κ > 0` for `β ≥ 1/2`. -/
theorem disj_aExp_pos {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) : 0 < aExp β κ := by
  unfold aExp aZero aStar yExp
  have h1 : (42 + 4 * (42 * β - 21)) / 11 ≤ max ((42 + 4 * (42 * β - 21)) / 11)
      ((29 * (42 * β - 21) - 21) / 10) := le_max_left _ _
  linarith

/-- **Lemma 10 of rev3** (`lem:disjoint`, L830-845; B.2.4; = rev4 `eq:disjoint`, A.S3.1). -/
theorem disjoint_lemma {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N r : ℕ} (hr : 1 ≤ r)
    (Kf : (Fin r → Fin N) → (Fin r → α) → ℝ)
    (hKm : ∀ I, Measurable (Kf I)) (hK0 : ∀ I x, 0 ≤ Kf I x)
    (w : (Fin r → Fin N) → (Fin N → α) → ℝ) (hwm : ∀ I, Measurable (w I))
    (hw : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      (2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u) ^ n :=
  disjoint_tuples_bound μ hr Kf hKm hK0 w hwm hw n hn u hu

/-- **Corollary of Lemma 10** (R3.2.4a, L846-848; B.2.4): `B ≪ p` and `J ≪ 1` give `U ≪ p` with
parameter `A`, on the event where the incident bound holds. For `1 ≤ r`, `β ∈ [1/2, 14/25]`,
`κ > 0`, `A ≥ 1` and exponents `c₁, c₂ > 0` there are `c₃ > 0` (independent of `A`) and `N₀` such
that for `N ≥ N₀`, if `B := ∑_I E K_I ≤ L^{-c₁} p` then the configurations with
`U ≥ L^{-c₃} p` and every incident sum `≤ L^{-c₂}` form a set of `μ^{⊗N}`-measure `≤ e^{-A p}`
(`n = ⌈p⌉`). -/
theorem disjoint_corollary {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {r : ℕ} (hr : 1 ≤ r) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
        (Kf : (Fin r → Fin N) → (Fin r → Phase) → ℝ)
        (_ : ∀ I, Measurable (Kf I)) (_ : ∀ I x, 0 ≤ Kf I x)
        (w : (Fin r → Fin N) → Config N → ℝ) (_ : ∀ I, Measurable (w I))
        (_ : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1),
        (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
            ∂Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
            ∀ i : Fin N, ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)} := by
  set c₃ : ℝ := min c₁ c₂ / 2 with hc₃def
  have hm : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hc₃ : 0 < c₃ := by positivity
  have hc₃1 : c₃ ≤ c₁ / 2 := by have := min_le_left c₁ c₂; rw [hc₃def]; linarith
  have hc₃2 : c₃ ≤ c₂ / 2 := by have := min_le_right c₁ c₂; rw [hc₃def]; linarith
  refine ⟨c₃, hc₃, fun A hA => ?_⟩
  have ha := disj_aExp_pos hβ.1 hκ
  obtain ⟨N₁, h1⟩ := disj_lScale_large ha 1
  obtain ⟨N₂, h2⟩ := disj_lScale_large (c := c₂ - c₃) (by linarith) (4 * r)
  obtain ⟨N₃, h3⟩ := disj_lScale_large (c := c₁ - c₃) (by linarith) (2 * Real.exp A)
  obtain ⟨N₄, h4⟩ := disj_lScale_large (c := (1 / 1000 : ℝ)) (by norm_num) 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN μ _ Kf hKm hK0 w hwm hw hB => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : N₄ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set L := lScale N with hL
  have hL1 : 1 ≤ L := by
    have := h4 N hN4
    rw [← hL] at this
    by_contra h
    push Not at h
    have h0 : 0 ≤ L := by
      rw [hL]; unfold lScale; positivity
    have := Real.rpow_lt_one h0 h (by norm_num : (0:ℝ) < 1 / 1000)
    linarith
  have hL0 : 0 < L := by linarith
  set p := pLong β κ N with hp
  have hp1 : 1 ≤ p := by have := h1 N hN1; exact this
  set n : ℕ := ⌈p⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.ceil_pos.2 (by linarith)
  have hpn : p ≤ n := Nat.le_ceil p
  have hnp : (n : ℝ) ≤ 2 * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ p by linarith); linarith
  set u : ℝ := L ^ (-c₃) * p with hu
  have hu0 : 0 < u := by positivity
  unfold ParamExceptionalAt
  refine le_trans (measure_mono ?_)
    (le_trans (disjoint_tuples_bound μ hr Kf hKm hK0 w hwm hw n hn1 u hu0) ?_)
  · rintro Z ⟨hZ1, hZ2⟩
    refine ⟨hZ1, fun i => ?_⟩
    have hJ := hZ2 i
    have h2' := h2 N hN2
    rw [← hL] at h2'
    have hLc : L ^ (-c₂) * (4 * r) ≤ L ^ (-c₃) := by
      have e : L ^ (-c₃) = L ^ (-c₂) * L ^ (c₂ - c₃) := by
        rw [← Real.rpow_add hL0]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h2' (by positivity)
    have hnn : (0:ℝ) ≤ 2 * r * n := by positivity
    calc 2 * (r : ℝ) * n * (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)))
        ≤ 2 * r * n * L ^ (-c₂) := mul_le_mul_of_nonneg_left hJ hnn
      _ ≤ 2 * r * (2 * p) * L ^ (-c₂) := by
          gcongr
      _ = (L ^ (-c₂) * (4 * r)) * p := by ring
      _ ≤ L ^ (-c₃) * p := by gcongr
  · have hq : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u ≤
        ENNReal.ofReal (Real.exp (-A)) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by simpa using hu0)) (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hB' : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) ≤ ENNReal.ofReal (2 * (L ^ (-c₁) * p)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hB 2
      refine hB'.trans (ENNReal.ofReal_le_ofReal ?_)
      have h3' := h3 N hN3
      rw [← hL] at h3'
      have e1 : L ^ (-c₁) = L ^ (-c₃) * (L ^ (c₁ - c₃))⁻¹ := by
        rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; congr 1; ring
      have hs : 0 < L ^ (c₁ - c₃) := Real.rpow_pos_of_pos hL0 _
      have h3'' : 2 * Real.exp A ≤ L ^ (c₁ - c₃) := h3'
      have hinv : 2 * (L ^ (c₁ - c₃))⁻¹ ≤ Real.exp (-A) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hs (Real.exp_pos A)]
        nlinarith [Real.exp_pos A]
      calc 2 * (L ^ (-c₁) * p) = (2 * (L ^ (c₁ - c₃))⁻¹) * (L ^ (-c₃) * p) := by rw [e1]; ring
        _ ≤ Real.exp (-A) * (L ^ (-c₃) * p) := by gcongr
    calc _ ≤ (ENNReal.ofReal (Real.exp (-A))) ^ n := pow_le_pow_left₀ (zero_le) hq n
      _ = ENNReal.ofReal (Real.exp (-A) ^ n) := (ENNReal.ofReal_pow (Real.exp_pos _).le n).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_natCast_mul]
          apply Real.exp_le_exp.2
          nlinarith


/-- Pulling back a sum over injective tuples `J : Fin s → Fin N` along a surjection
`π : Fin r → Fin s` (`J ↦ J ∘ π` is injective) into the sum over all maps. -/
lemma disj_comp_le_ennreal {N r s : ℕ} (π : Fin r → Fin s) (hπ : Function.Surjective π)
    (g : (Fin r → Fin N) → ℝ≥0∞) :
    ∑ J ∈ tuples N s, g (J ∘ π) ≤ ∑ I, g I := by
  have hinj : Set.InjOn (fun J : Fin s → Fin N => J ∘ π) ↑(tuples N s) := by
    intro J _ J' _ h
    funext k
    obtain ⟨b, rfl⟩ := hπ k
    exact congrFun h b
  calc ∑ J ∈ tuples N s, g (J ∘ π)
      = ∑ I ∈ (tuples N s).image (fun J : Fin s → Fin N => J ∘ π), g I :=
        (Finset.sum_image (f := g) (fun J hJ J' hJ' h => hinj hJ hJ' h)).symm
    _ ≤ ∑ I, g I := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Real version of `disj_comp_le_ennreal` for the incident sums: the incident sum of the
pattern over injective `J` containing `i` is at most the incident sum over all maps. -/
lemma disj_comp_filter_le {N r s : ℕ} (π : Fin r → Fin s) (hπ : Function.Surjective π)
    (i : Fin N) (F : (Fin r → Fin N) → ℝ) (hF : ∀ I, 0 ≤ F I) :
    ∑ J ∈ (tuples N s).filter (fun J => ∃ a, J a = i), F (J ∘ π) ≤
      ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i), F I := by
  have hinj : Set.InjOn (fun J : Fin s → Fin N => J ∘ π)
      ↑((tuples N s).filter (fun J => ∃ a, J a = i)) := by
    intro J _ J' _ h
    funext k
    obtain ⟨b, rfl⟩ := hπ k
    exact congrFun h b
  calc ∑ J ∈ (tuples N s).filter (fun J => ∃ a, J a = i), F (J ∘ π)
      = ∑ I ∈ ((tuples N s).filter (fun J => ∃ a, J a = i)).image
          (fun J : Fin s → Fin N => J ∘ π), F I :=
        (Finset.sum_image (f := F) (fun J hJ J' hJ' h => hinj hJ hJ' h)).symm
    _ ≤ ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i), F I := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro I hI
          obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hI
          obtain ⟨_, ⟨a, ha⟩⟩ := Finset.mem_filter.1 hJ
          obtain ⟨b, rfl⟩ := hπ a
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨b, ha⟩⟩
        · intro I _ _
          exact hF I

/-- **Corollary, coinciding indices** (R3.2.4a, L850-851; B.2.4): the conclusion of
`disjoint_corollary` for the sum over all maps `I : Fin r → Fin N` (indices may coincide), the
hypothesis `B ≪ p` being on the whole sum `∑_I E K_I` and the incident sums being over all `I`
containing `i`.

Proof (reindexing by coincidence patterns, no new analysis): every `I : Fin r → Fin N` is
`J ∘ π` with `π : Fin r → Fin (t+1)` surjective (`t < r`, the canonical pattern of `I`) and
`J : Fin (t+1) → Fin N` injective (`disj_rep`). Hence `∑_I F I ≤ ∑_{(t,π) surj} ∑_{J} F (J ∘ π)`
(`disj_sum_le_sum_image`). For a pattern `(t, π)` the lemma `disjoint_corollary` is applied with
`r := t+1`, `K'_J(y) = K_{J∘π}(y ∘ π)`, `w'_J = w_{J∘π}`; its expectation hypothesis follows from
the full one by `disj_comp_le_ennreal` (`J ↦ J ∘ π` is injective), and its incident sums are
bounded by the full incident sums (`disj_comp_filter_le`). The constant is
`c₃ = (min_t c₃(t))/2` over the finitely many pattern sizes `t`, and the parameter for each
pattern is `A' = A + log P`, `P` the number of pattern indices, so that the union bound
(`measure_biUnion_finset_le`) gives `P e^{-A' p} ≤ e^{-A p}`. If the full sum is `≥ L^{-c₃} p`,
some pattern has sum `≥ L^{-c₃} p / |D| ≥ L^{-c₃(t)} p` because `|D| ≤ P ≤ L^{c₃}` for `N` large.

Differs from the paper: the paper's "`r^r` patterns" is replaced by the exact index set of pairs
`(t, π)`; the constant is the minimum over pattern sizes, halved; `N₀` is the maximum over the
finitely many patterns and the parameter is `A + log P` (Q36). -/
theorem disjoint_corollary_coinciding {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 < κ) {r : ℕ} (hr : 1 ≤ r) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
        (Kf : (Fin r → Fin N) → (Fin r → Phase) → ℝ)
        (_ : ∀ I, Measurable (Kf I)) (_ : ∀ I x, 0 ≤ Kf I x)
        (w : (Fin r → Fin N) → Config N → ℝ) (_ : ∀ I, Measurable (w I))
        (_ : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1),
        (∑ I : Fin r → Fin N, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
            ∂Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ I : Fin r → Fin N, w I Z * Kf I (fun a => Z (I a)) ∧
            ∀ i : Fin N, ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)} := by
  classical
  have hr0 : 0 < r := hr
  have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
  choose c3 hc3pos hc3 using fun t : Fin r =>
    disjoint_corollary (r := t.1 + 1) hβ hκ (by omega) hc₁ hc₂
  obtain ⟨t0, ht0⟩ := Finite.exists_min c3
  obtain ⟨c3s, hc3s_eq⟩ : ∃ c : ℝ, c = c3 t0 / 2 := ⟨_, rfl⟩
  have hc3s : 0 < c3s := by rw [hc3s_eq]; linarith [hc3pos t0]
  have h2c3 : ∀ t, 2 * c3s ≤ c3 t := fun t => by rw [hc3s_eq]; linarith [ht0 t]
  obtain ⟨D, hD⟩ : ∃ D : Finset (Σ t : Fin r, Fin r → Fin (t.1 + 1)),
      ∀ x, x ∈ D ↔ Function.Surjective x.2 :=
    ⟨Finset.univ.filter (fun x => Function.Surjective x.2), fun x => by simp⟩
  obtain ⟨P, hPeq⟩ : ∃ P : ℝ, P = (Fintype.card (Σ t : Fin r, Fin r → Fin (t.1 + 1)) : ℝ) :=
    ⟨_, rfl⟩
  have hPpos : 1 ≤ P := by
    rw [hPeq]
    have h1 : 0 < Fintype.card (Σ t : Fin r, Fin r → Fin (t.1 + 1)) :=
      Fintype.card_pos_iff.2 ⟨⟨⟨0, hr0⟩, fun _ => ⟨0, by omega⟩⟩⟩
    exact_mod_cast h1
  have hDP : ∀ D' : Finset (Σ t : Fin r, Fin r → Fin (t.1 + 1)), (D'.card : ℝ) ≤ P := by
    intro D'
    rw [hPeq]
    exact_mod_cast Finset.card_le_univ D'
  obtain ⟨N2, hN2⟩ := disj_lScale_large hc3s P
  obtain ⟨N3, hN3⟩ := disj_lScale_large (disj_aExp_pos hβ.1 hκ) 1
  refine ⟨c3s, hc3s, fun A hA => ?_⟩
  obtain ⟨A', hA'eq⟩ : ∃ A' : ℝ, A' = A + Real.log P := ⟨_, rfl⟩
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hPpos
  have hA' : 1 ≤ A' := by rw [hA'eq]; linarith
  choose N0 hN0 using fun t : Fin r => hc3 t A' hA'
  refine ⟨max (max (Finset.univ.sup N0) N2) (max N3 1),
    fun N hN μ _ Kf hKm hK0 w hwm hw hB => ?_⟩
  have hsup : Finset.univ.sup N0 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : N3 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNt : ∀ t : Fin r, N0 t ≤ N :=
    fun t => (Finset.le_sup (f := N0) (Finset.mem_univ t)).trans hsup
  have hL1 : 1 ≤ lScale N := by
    unfold lScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hL0 : 0 < lScale N := by linarith
  have hp1 : 1 ≤ pLong β κ N := by
    have := hN3 N hN3'
    unfold pLong
    exact this
  have hPN : P ≤ lScale N ^ c3s := hN2 N hN2'
  have hp0 : 0 < pLong β κ N := by linarith
  have hPpos0 : 0 < P := by linarith
  have hPne : P ≠ 0 := hPpos0.ne'
  -- the pattern-level sums
  obtain ⟨Up, hUp⟩ : ∃ Up : (Σ t : Fin r, Fin r → Fin (t.1 + 1)) → (Fin N → Phase) → ℝ,
      ∀ x Z, Up x Z = ∑ J ∈ tuples N (x.1.1 + 1),
        w (J ∘ x.2) Z * Kf (J ∘ x.2) (fun a => Z ((J ∘ x.2) a)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Inc, hInc⟩ : ∃ Inc : (Σ t : Fin r, Fin r → Fin (t.1 + 1)) → Fin N → (Fin N → Phase) → ℝ,
      ∀ x i Z, Inc x i Z = ∑ J ∈ (tuples N (x.1.1 + 1)).filter (fun J => ∃ a, J a = i),
        w (J ∘ x.2) Z * Kf (J ∘ x.2) (fun a => Z ((J ∘ x.2) a)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (Σ t : Fin r, Fin r → Fin (t.1 + 1)) → Set (Fin N → Phase),
      ∀ x, S x = {Z | lScale N ^ (-c3 x.1) * pLong β κ N ≤ Up x Z ∧
        ∀ i : Fin N, Inc x i Z ≤ lScale N ^ (-c₂)} := ⟨_, fun _ => rfl⟩
  -- each pattern is a disjoint-tuple problem
  have hpat : ∀ x ∈ D, Measure.pi (fun _ : Fin N => μ) (S x) ≤
      ENNReal.ofReal (Real.exp (-(A' * pLong β κ N))) := by
    intro x hx
    have hsurj : Function.Surjective x.2 := (hD x).1 hx
    have hK'm : ∀ J : Fin (x.1.1 + 1) → Fin N,
        Measurable (fun y : Fin (x.1.1 + 1) → Phase => Kf (J ∘ x.2) (fun b => y (x.2 b))) :=
      fun J => (hKm (J ∘ x.2)).comp (measurable_pi_iff.2 fun b => measurable_pi_apply (x.2 b))
    have hK'0 : ∀ (J : Fin (x.1.1 + 1) → Fin N) (y : Fin (x.1.1 + 1) → Phase),
        0 ≤ Kf (J ∘ x.2) (fun b => y (x.2 b)) := fun J y => hK0 _ _
    have hw'm : ∀ J : Fin (x.1.1 + 1) → Fin N, Measurable (w (J ∘ x.2)) := fun J => hwm _
    have hw'b : ∀ (J : Fin (x.1.1 + 1) → Fin N) (Z : Fin N → Phase),
        0 ≤ w (J ∘ x.2) Z ∧ w (J ∘ x.2) Z ≤ 1 := fun J Z => hw _ _
    have hyp : ∑ J ∈ tuples N (x.1.1 + 1), ∫⁻ Z, ENNReal.ofReal
          (Kf (J ∘ x.2) (fun b => (fun a => Z (J a)) (x.2 b)))
          ∂Measure.pi (fun _ : Fin N => μ) ≤
        ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) :=
      (disj_comp_le_ennreal x.2 hsurj
        (fun I => ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ))).trans hB
    have hcp := hN0 x.1 N (hNt x.1) μ (fun J y => Kf (J ∘ x.2) (fun b => y (x.2 b)))
      hK'm hK'0 (fun J => w (J ∘ x.2)) hw'm hw'b hyp
    refine le_trans (measure_mono ?_) hcp
    intro Z hZ
    rw [hS x] at hZ
    obtain ⟨h1, h2⟩ := hZ
    rw [hUp] at h1
    refine ⟨h1, fun i => ?_⟩
    have h3 := h2 i
    rw [hInc] at h3
    exact h3
  -- covering of the full sum by the patterns
  have hcov : ∀ Z : Fin N → Phase, ∑ I : Fin r → Fin N, w I Z * Kf I (fun a => Z (I a)) ≤
      ∑ x ∈ D, Up x Z := by
    intro Z
    simp only [hUp]
    have key := disj_sum_le_sum_image
      (β := Σ x : (Σ t : Fin r, Fin r → Fin (t.1 + 1)), (Fin (x.1.1 + 1) → Fin N))
      (fun b => b.2 ∘ b.1.2) (D.sigma fun x => tuples N (x.1.1 + 1)) ?_
      (fun I => w I Z * Kf I (fun a => Z (I a)))
      (fun I => mul_nonneg (hw I Z).1 (hK0 _ _))
    · rw [Finset.sum_sigma] at key
      exact key
    · intro I
      obtain ⟨t, π, hπ, J, hJ, hJI⟩ := disj_rep hr I
      exact ⟨⟨⟨t, π⟩, J⟩, Finset.mem_sigma.2 ⟨(hD _).2 hπ,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩⟩, hJI⟩
  -- incident sums of the patterns are bounded by the full ones
  have hinc : ∀ Z : Fin N → Phase, ∀ x ∈ D, ∀ i : Fin N, Inc x i Z ≤
      ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
        w I Z * Kf I (fun a => Z (I a)) := by
    intro Z x hx i
    rw [hInc]
    exact disj_comp_filter_le x.2 ((hD x).1 hx) i (fun I => w I Z * Kf I (fun a => Z (I a)))
      (fun I => mul_nonneg (hw I Z).1 (hK0 _ _))
  -- the exceptional event is covered by the pattern events
  have hsub : {Z : Fin N → Phase | lScale N ^ (-c3s) * pLong β κ N ≤
      ∑ I : Fin r → Fin N, w I Z * Kf I (fun a => Z (I a)) ∧
      ∀ i : Fin N, ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
        w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)} ⊆ ⋃ x ∈ D, S x := by
    intro Z hZ
    obtain ⟨hU, hInc2⟩ := hZ
    have hθpos : 0 < lScale N ^ (-c3s) * pLong β κ N :=
      mul_pos (Real.rpow_pos_of_pos hL0 _) hp0
    have hcovZ := hcov Z
    have hDne : D.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hcovZ
      linarith
    have hcardpos : (0 : ℝ) < D.card := by exact_mod_cast Finset.card_pos.2 hDne
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, (lScale N ^ (-c3s) * pLong β κ N) / D.card ≤ Up x Z := by
      by_contra hcon
      push Not at hcon
      have hlt : ∑ x ∈ D, Up x Z < ∑ x ∈ D, (lScale N ^ (-c3s) * pLong β κ N) / D.card :=
        Finset.sum_lt_sum_of_nonempty hDne (fun x hx => hcon x hx)
      have hsum : ∑ x ∈ D, (lScale N ^ (-c3s) * pLong β κ N) / (D.card : ℝ) =
          lScale N ^ (-c3s) * pLong β κ N := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
      linarith
    have hkey : lScale N ^ (-c3 x.1) * pLong β κ N ≤
        (lScale N ^ (-c3s) * pLong β κ N) / D.card := by
      rw [le_div_iff₀ hcardpos]
      have hpos : 0 ≤ lScale N ^ (-c3 x.1) := (Real.rpow_pos_of_pos hL0 _).le
      have hexp : lScale N ^ (-c3 x.1) * lScale N ^ c3s ≤ lScale N ^ (-c3s) := by
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [h2c3 x.1])
      have h1 : (D.card : ℝ) * lScale N ^ (-c3 x.1) ≤ lScale N ^ (-c3s) := by
        calc (D.card : ℝ) * lScale N ^ (-c3 x.1) ≤ P * lScale N ^ (-c3 x.1) :=
              mul_le_mul_of_nonneg_right (hDP D) hpos
          _ ≤ lScale N ^ c3s * lScale N ^ (-c3 x.1) :=
              mul_le_mul_of_nonneg_right hPN hpos
          _ = lScale N ^ (-c3 x.1) * lScale N ^ c3s := mul_comm _ _
          _ ≤ lScale N ^ (-c3s) := hexp
      calc lScale N ^ (-c3 x.1) * pLong β κ N * (D.card : ℝ)
          = pLong β κ N * ((D.card : ℝ) * lScale N ^ (-c3 x.1)) := by ring
        _ ≤ pLong β κ N * lScale N ^ (-c3s) := mul_le_mul_of_nonneg_left h1 hp0.le
        _ = lScale N ^ (-c3s) * pLong β κ N := by ring
    refine Set.mem_iUnion₂.2 ⟨x, hxD, ?_⟩
    rw [hS x]
    exact ⟨hkey.trans hx, fun i => (hinc Z x hxD i).trans (hInc2 i)⟩
  -- union bound
  unfold ParamExceptionalAt
  calc Measure.pi (fun _ : Fin N => μ) {Z : Fin N → Phase | lScale N ^ (-c3s) * pLong β κ N ≤
        ∑ I : Fin r → Fin N, w I Z * Kf I (fun a => Z (I a)) ∧
        ∀ i : Fin N, ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
          w I Z * Kf I (fun a => Z (I a)) ≤ lScale N ^ (-c₂)}
      ≤ Measure.pi (fun _ : Fin N => μ) (⋃ x ∈ D, S x) := measure_mono hsub
    _ ≤ ∑ x ∈ D, Measure.pi (fun _ : Fin N => μ) (S x) := measure_biUnion_finset_le D S
    _ ≤ ∑ x ∈ D, ENNReal.ofReal (Real.exp (-(A' * pLong β κ N))) :=
        Finset.sum_le_sum fun x hx => hpat x hx
    _ = (D.card : ENNReal) * ENNReal.ofReal (Real.exp (-(A' * pLong β κ N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have he : Real.exp (-(A' * pLong β κ N)) ≤
            Real.exp (-(A * pLong β κ N)) * P⁻¹ := by
          have h1 : -(A' * pLong β κ N) ≤ -(A * pLong β κ N) + -Real.log P := by
            rw [hA'eq]
            nlinarith [mul_nonneg hlogP (sub_nonneg.2 hp1)]
          calc Real.exp (-(A' * pLong β κ N))
              ≤ Real.exp (-(A * pLong β κ N) + -Real.log P) := Real.exp_le_exp.2 h1
            _ = Real.exp (-(A * pLong β κ N)) * P⁻¹ := by
                rw [Real.exp_add, Real.exp_neg (Real.log P), Real.exp_log hPpos0]
        calc (D.card : ℝ) * Real.exp (-(A' * pLong β κ N))
            ≤ P * (Real.exp (-(A * pLong β κ N)) * P⁻¹) :=
              mul_le_mul (hDP D) he (Real.exp_pos _).le hPpos0.le
          _ = Real.exp (-(A * pLong β κ N)) := by field_simp

open Classical in
/-- **Incident sums on a tree** (R3.2.4a, L848-849; B.2.4): if `G` is a tree on `Fin r` and the
non-negative weights `k i j` have all row sums `∑_j k i j` and column sums `∑_j k j i` at most `ρ`,
then for the tree-shaped product `∏_{ab ∈ E(G), a < b} k (I a) (I b)` the incident sum over
injective tuples containing `i` is at most `r ρ^{r-1}` (sum from the leaves with each possible
root).

Proof: drop injectivity (all terms are `≥ 0`) and bound the sum over the position `a` carrying
`i` by a sum over `a`. For a fixed root `a`, root the tree at `a` with parent map `par` (the
neighbour closer to `a`, `disj_tree_parent`); the edges are exactly `{x, par x}`, `x ≠ a`, so the
product is `∏_{x ≠ a} disjTreeWeight k par x (I x) (I (par x))` (`disjOrientEdge` gives the
bijection). Each factor sums to `≤ ρ` over `I x` by the column or row hypothesis, and summing
out vertices of maximal depth one by one gives `∑_{I : I a = i} ∏ ≤ ρ^{r-1}` (`disj_tree_core`).
The helper lemmas are in `CoulombCutoff.Long.S2Law.DisjointAux`. Here `ρ ≥ 0` follows from the
row sums since `Fin N` is nonempty. -/
theorem tree_incident_sum_le {N r : ℕ} (G : SimpleGraph (Fin r)) (hG : G.IsTree)
    (k : Fin N → Fin N → ℝ) (hk : ∀ i j, 0 ≤ k i j) (ρ : ℝ)
    (hrow : ∀ i, ∑ j, k i j ≤ ρ) (hcol : ∀ i, ∑ j, k j i ≤ ρ) (i : Fin N) :
    ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) ≤ r * ρ ^ (r - 1) := by
  have hρ0 : 0 ≤ ρ := (Finset.sum_nonneg fun j _ => hk i j).trans (hrow i)
  have hP0 : ∀ I : Fin r → Fin N, 0 ≤ ∏ ab ∈ Finset.univ.filter
      (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2), k (I ab.1) (I ab.2) :=
    fun I => Finset.prod_nonneg fun ab _ => hk _ _
  calc ∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2)
      ≤ ∑ I ∈ Finset.univ.filter (fun I : Fin r → Fin N => ∃ a, I a = i),
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun I hI => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hI).2⟩)
          (fun I _ _ => hP0 I)
    _ = ∑ I : Fin r → Fin N, (if ∃ a, I a = i then
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) else 0) := Finset.sum_filter _ _
    _ ≤ ∑ I : Fin r → Fin N, ∑ a : Fin r, (if I a = i then
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) else 0) := by
        refine Finset.sum_le_sum fun I _ => ?_
        by_cases h : ∃ a, I a = i
        · obtain ⟨a0, ha0⟩ := h
          rw [if_pos ⟨a0, ha0⟩]
          calc _ = (if I a0 = i then ∏ ab ∈ Finset.univ.filter
                  (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
                    k (I ab.1) (I ab.2) else 0) := by rw [if_pos ha0]
            _ ≤ _ := Finset.single_le_sum (f := fun a => if I a = i then ∏ ab ∈
                  Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
                    k (I ab.1) (I ab.2) else 0)
                  (fun a _ => by
                    split_ifs
                    · exact hP0 I
                    · exact le_rfl)
                  (Finset.mem_univ a0)
        · rw [if_neg h]
          exact Finset.sum_nonneg fun a _ => by
            split_ifs with h'
            · exact absurd ⟨a, h'⟩ h
            · exact le_rfl
    _ = ∑ a : Fin r, ∑ I : Fin r → Fin N, (if I a = i then
        ∏ ab ∈ Finset.univ.filter (fun ab : Fin r × Fin r => G.Adj ab.1 ab.2 ∧ ab.1 < ab.2),
          k (I ab.1) (I ab.2) else 0) := Finset.sum_comm
    _ ≤ ∑ _a : Fin r, ρ ^ (r - 1) :=
        Finset.sum_le_sum fun a _ => disj_tree_root_bound G hG k hk ρ hρ0 hrow hcol i a
    _ = r * ρ ^ (r - 1) := by simp

end CoulombCutoff
