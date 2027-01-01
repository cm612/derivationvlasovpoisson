module

public import VPFPChaos.Tracking.X2.TupleCount

/-!
# X2 `Z_*`: finite-power moment estimate from the forest budget

This file connects the combinatorial tuple budget `trkX2_sum_tuple_budget_le` to
the already integrated leaf integral `trkX2_forest_integral_le` and
`trkX2_leaf_integral_bound`.  It proves an `N`-independent bound for the
`k`-th power integral of `Z_*` under the initial measure, conditional only on
the initial density bounds of `IsData`.  It does not prove the real-order
`lpNorm` interface theorem `trkX2ZMoments`; the passage from integer powers to
real orders and from the canonical sample law to the initial positions is left
to the block assembly.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `Z_*` is the sum of the close-pair weights over unordered pairs `i < j`. -/
lemma trkX2_Zstar_eq_sum_pairs (c : ℝ) (N : ℕ) (X : Fin N → Pos) :
    trkX2_Zstar c N X =
      ∑ p : trkX2_Pairs N, trkX2_wpos c N (X p.1.1) (X p.1.2) := by
  classical
  have hinner : ∀ i j : Fin N,
      (if i < j ∧ trkX2_dist X i j ≤ trkX2_R c N then
        (if trkX2_dist X i j = 0 then (1 : ℝ≥0∞)
          else min 1 (((N : ℝ≥0∞) * ENNReal.ofReal (trkX2_dist X i j)) ^
            (-(3 / 2 : ℝ))))
        else 0)
      = if i < j then trkX2_wpos c N (X i) (X j) else 0 := by
    intro i j
    by_cases hij : i < j
    · by_cases hR : trkX2_dist X i j ≤ trkX2_R c N
      · by_cases h0 : trkX2_dist X i j = 0
        · simp [hij, hR, h0, trkX2_wpos, trkX2_dist]
        · simp [hij, hR, h0, trkX2_wpos, trkX2_dist]
      · simp [hij, hR, trkX2_wpos, trkX2_dist]
    · simp [hij, trkX2_wpos]
  unfold trkX2_Zstar
  simp_rw [hinner]
  have hprod : (∑ i : Fin N, ∑ j : Fin N,
        (if i < j then trkX2_wpos c N (X i) (X j) else 0))
      = ∑ p : Fin N × Fin N,
          (if p.1 < p.2 then trkX2_wpos c N (X p.1) (X p.2) else 0) := by
    rw [Fintype.sum_prod_type
      (fun p : Fin N × Fin N =>
        if p.1 < p.2 then trkX2_wpos c N (X p.1) (X p.2) else 0)]
  rw [hprod]
  have hsub : (∑ p : Fin N × Fin N,
        if p.1 < p.2 then trkX2_wpos c N (X p.1) (X p.2) else 0)
      = ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          trkX2_wpos c N (X p.1.1) (X p.1.2) := by
    let s := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
    have h1 : (∑ p : Fin N × Fin N,
          if p.1 < p.2 then trkX2_wpos c N (X p.1) (X p.2) else 0)
        = ∑ p ∈ s, trkX2_wpos c N (X p.1) (X p.2) := by
      rw [Finset.sum_filter]
    rw [h1]
    exact Finset.sum_subtype (s := s) (p := fun p : Fin N × Fin N => p.1 < p.2)
      (by intro x; simp [s]) (fun p => trkX2_wpos c N (X p.1) (X p.2))
  exact hsub

/-- Finite sums commute with lower Lebesgue integrals for measurable summands. -/
lemma trkX2_lintegral_finset_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a), ih]

/-- Measurability of a tuple product of close-pair weights. -/
lemma trkX2_measurable_tupleProd {N k : ℕ} (c : ℝ) (τ : Fin k → trkX2_Pairs N) :
    Measurable fun X : Fin N → Phase =>
      ∏ t : Fin k, trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1) := by
  classical
  apply Finset.measurable_prod
  intro t _
  exact trkX2_measurable_wpos_comp c N
    (measurable_fst.comp (measurable_pi_apply (τ t).1.1))
    (measurable_fst.comp (measurable_pi_apply (τ t).1.2))

/-- Integral of one tuple product is bounded by its forest leaf budget. -/
lemma trkX2_tuple_integral_le {N k : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {c : ℝ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂μ ≤ β)
    (τ : Fin k → trkX2_Pairs N) :
    ∫⁻ X : Fin N → Phase,
        (∏ t : Fin k,
          trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ β ^ (trkX2_tupleForestEdges τ) := by
  classical
  let e := trkX2_tupleLeafEncoding τ
  have hpoint : ∀ X : Fin N → Phase,
      (∏ t : Fin k,
        trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
        ≤ ∏ t : Fin e.m,
            trkX2_wpos c N ((X (e.l t)).1) ((X (e.p t)).1) := by
    intro X
    exact trkX2_prod_tuple_le_forest τ c (fun i => (X i).1)
  calc ∫⁻ X : Fin N → Phase,
        (∏ t : Fin k,
          trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫⁻ X : Fin N → Phase,
          (∏ t : Fin e.m,
            trkX2_wpos c N ((X (e.l t)).1) ((X (e.p t)).1))
          ∂(Measure.pi fun _ : Fin N => μ) := lintegral_mono hpoint
    _ ≤ β ^ e.m :=
        trkX2_orientedForest_integral_le (μ := μ) (c := c) (N := N) (β := β) hleaf e
    _ = β ^ (trkX2_tupleForestEdges τ) := rfl

/-- Pointwise `k`-th power expansion of `Z_*` over ordered `k`-tuples of pairs. -/
lemma trkX2_Zstar_pow_eq_sum {N k : ℕ} (c : ℝ) (X : Fin N → Phase) :
    (trkX2_Zstar c N (fun i => (X i).1)) ^ k
      = ∑ τ : Fin k → trkX2_Pairs N,
          ∏ t : Fin k,
            trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1) := by
  classical
  rw [trkX2_Zstar_eq_sum_pairs c N (fun i => (X i).1)]
  exact Fintype.sum_pow
    (fun p : trkX2_Pairs N => trkX2_wpos c N ((X p.1.1).1) ((X p.1.2).1)) k

/-- Finite-index version of `trkX2_lintegral_finset_sum`. -/
lemma trkX2_lintegral_fintype_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ω, (∑ i, f i ω) ∂μ = ∑ i, ∫⁻ ω, f i ω ∂μ := by
  classical
  have h := trkX2_lintegral_finset_sum (μ := μ) (Finset.univ : Finset ι) f hf
  simpa using h

/-- Expand the `k`-th power of `Z_*` and integrate term by term. -/
lemma trkX2_Zstar_pow_lintegral_sum_le {N k : ℕ} {μ : Measure Phase}
    [IsProbabilityMeasure μ] {c : ℝ} {β : ℝ≥0∞}
    (hleaf : ∀ y : Pos, ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂μ ≤ β) :
    ∫⁻ X : Fin N → Phase,
        (trkX2_Zstar c N (fun i => (X i).1)) ^ k
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∑ τ : Fin k → trkX2_Pairs N, β ^ (trkX2_tupleForestEdges τ) := by
  classical
  calc ∫⁻ X : Fin N → Phase,
        (trkX2_Zstar c N (fun i => (X i).1)) ^ k
        ∂(Measure.pi fun _ : Fin N => μ)
      = ∫⁻ X : Fin N → Phase,
          (∑ τ : Fin k → trkX2_Pairs N,
            ∏ t : Fin k,
              trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
          ∂(Measure.pi fun _ : Fin N => μ) := by
        apply lintegral_congr
        intro X
        exact trkX2_Zstar_pow_eq_sum c X
    _ = ∑ τ : Fin k → trkX2_Pairs N,
          ∫⁻ X : Fin N → Phase,
            (∏ t : Fin k,
              trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
            ∂(Measure.pi fun _ : Fin N => μ) :=
        trkX2_lintegral_fintype_sum (Ω := Fin N → Phase)
          (ι := Fin k → trkX2_Pairs N)
          (μ := Measure.pi fun _ : Fin N => μ)
          (fun τ X => ∏ t : Fin k,
            trkX2_wpos c N ((X (τ t).1.1).1) ((X (τ t).1.2).1))
          (fun τ => trkX2_measurable_tupleProd c τ)
    _ ≤ ∑ τ : Fin k → trkX2_Pairs N, β ^ (trkX2_tupleForestEdges τ) :=
        Finset.sum_le_sum fun τ _ => trkX2_tuple_integral_le hleaf τ

/-- **Integer-power `Z_*` estimate from the forest budget.** Under the density
bounds of `IsData`, every integer power of `Z_*` has an `N`-independent lower
Lebesgue integral bound over the `N` independent initial phases. -/
theorem trkX2_Zstar_pow_lintegral_le {fIn : Phase → ℝ} {C0 m κ c : ℝ} {N : ℕ}
    (hc : 0 < c) (hN : 2 ≤ N)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (k : ℕ) :
    ∫⁻ X : Fin N → Phase,
        (trkX2_Zstar c N (fun i => (X i).1)) ^ k
        ∂(Measure.pi fun _ : Fin N => initialMeasure fIn)
      ≤ ENNReal.ofReal
          ((max 1 (216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ))) ^
            ((2 * k + 1) ^ 2)) *
        (trkX2_tupleCountConst k : ℝ≥0∞) := by
  classical
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  let lam : ℝ := 216 * C0 * trkX2_velInt κ * c ^ (3 / 2 : ℝ)
  let β : ℝ≥0∞ := ENNReal.ofReal lam * ((N : ℝ≥0∞) ^ 2)⁻¹
  have hlam : 0 ≤ lam := by
    have hv := trkX2_velInt_nonneg κ
    have hc32 : 0 ≤ c ^ (3 / 2 : ℝ) := Real.rpow_nonneg hc.le _
    have h216 : 0 ≤ 216 * C0 := by positivity
    positivity
  have hleaf : ∀ y : Pos,
      ∫⁻ z : Phase, trkX2_wpos c N z.1 y ∂(initialMeasure fIn) ≤ β := by
    intro y
    exact trkX2_leaf_integral_bound (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
      (c := c) (N := N) hc hN hfm hnn hC0 hm hκ hbound y
  calc ∫⁻ X : Fin N → Phase,
        (trkX2_Zstar c N (fun i => (X i).1)) ^ k
        ∂(Measure.pi fun _ : Fin N => initialMeasure fIn)
      ≤ ∑ τ : Fin k → trkX2_Pairs N, β ^ (trkX2_tupleForestEdges τ) :=
        trkX2_Zstar_pow_lintegral_sum_le (μ := initialMeasure fIn) hleaf
    _ ≤ ENNReal.ofReal ((max 1 lam) ^ ((2 * k + 1) ^ 2)) *
          (trkX2_tupleCountConst k : ℝ≥0∞) := by
        simpa [β, lam] using trkX2_sum_tuple_budget_le (N := N) (k := k) hN hlam

end VPFPChaos.Tracking.X2
