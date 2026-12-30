module

public import RieszChaos.ProofsB.S10.S10Recurrence

/-!
# S10: the tested-particle variation bound `eq:trpred`

This module assembles TeX 1612--1637 from the explicit S5 variation input
`S5VariationInput` and the S9 input `S9JInput`.  The row-sum bound for `J^l`
is obtained from `PredictionGood` (`eq:good`) and the S9 comparison
`J^l ≤ K H^l`; the `N^{-100}` tail is kept as an actual geometric tail.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Elementary asymptotic helper -/

/-- If `E < F`, then `C N^E ≤ N^F` eventually. -/
lemma eventually_const_mul_rpow_le_rpow {C E F : ℝ} (_hC : 0 ≤ C) (hEF : E < F) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ E ≤ (N : ℝ) ^ F := by
  have hδ : 0 < F - E := by linarith
  have htend : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(F - E))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := C)).mul (tendsto_rpow_neg_atTop hδ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h
  filter_upwards [htend.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with N hlt hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsplit : C * (N : ℝ) ^ E = (C * (N : ℝ) ^ (-(F - E))) * (N : ℝ) ^ F := by
    have hexp : E = -(F - E) + F := by ring_nf
    rw [hexp, Real.rpow_add hNpos]
    ring_nf
  rw [hsplit]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le F) hlt.le

/-- The row sum of `J^l` on `I` from `PredictionGood` and the S9
comparison `J^l ≤ K H^l`. -/
theorem predictionRowSum_J_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    (hgood : PredictionGood C α T f χ flow s N Z)
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} (jR : Fin 2) (hN : 1 ≤ N) (i j : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧
      predictionRowSum
        (fun k p => predictionJ (signRowOf r) N
          (predictionRadii (signRowOf r) N jR) flow.Φ s k p Z)
        (predictionIndexSet i j) i
      ≤ K * (C * predictionTarget (signRowOf r) N jR) := by
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  refine ⟨K, hK0, ?_⟩
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  have hset : predictionIndexSet i j = predictionOmitIndex i j j := by
    ext l
    simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hJle : ∀ k ∈ predictionIndexSet i j,
      predictionJ (signRowOf r) N (predictionRadii (signRowOf r) N jR)
          flow.Φ s i k Z ≤
        K * predictionH (signRowOf r) N (predictionRadii (signRowOf r) N jR)
          flow.Φ s i k Z := by
    intro k hk
    exact hK (signRowOf r) hrow N hN
      (predictionRadii (signRowOf r) N jR)
      ((isS2Radius_iff_exists_fin2 (signRowOf r) N _).mpr ⟨jR, rfl⟩) i k Z
  have hsum := Finset.sum_le_sum hJle
  have hfactor : K * (∑ k ∈ predictionIndexSet i j,
        predictionH (signRowOf r) N (predictionRadii (signRowOf r) N jR)
          flow.Φ s i k Z) ≤
      K * (C * predictionTarget (signRowOf r) N jR) := by
    have hH := prediction_good_row_bound hC flow s N Z hgood r jR i j j
    have heq : predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N jR)
        flow.Φ s i j j Z =
        ∑ k ∈ predictionIndexSet i j,
          predictionH (signRowOf r) N (predictionRadii (signRowOf r) N jR)
            flow.Φ s i k Z := by
      unfold predictionHSum
      rw [hset]
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hH hK0
  refine le_trans ?_ hfactor
  unfold predictionRowSum
  calc ∑ k ∈ predictionIndexSet i j,
        predictionJ (signRowOf r) N (predictionRadii (signRowOf r) N jR)
          flow.Φ s i k Z
      ≤ ∑ k ∈ predictionIndexSet i j,
          K * predictionH (signRowOf r) N (predictionRadii (signRowOf r) N jR)
            flow.Φ s i k Z := hsum
    _ = K * (∑ k ∈ predictionIndexSet i j,
          predictionH (signRowOf r) N (predictionRadii (signRowOf r) N jR)
            flow.Φ s i k Z) := by rw [Finset.mul_sum]

/-! ## Background bound from the S5 recurrence -/

/-- The propagated background error dominates the final background
variation. -/
theorem background_bound_of_S5
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInput α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j,
      hS5.delta n k ≤
        predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let J1 : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signBPrime row N) flow.Φ s k p Z
  let Wb : Fin N → ℝ :=
    fun k => predictionW α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ :=
    fun k => predictionW α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p hk hp
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hzero : ∀ k ∈ I, hS5.delta 0 k ≤ C0 * Δ k := by
    intro k hk
    simpa [Δ] using hS5.delta_zero k hk
  have hcoarse : ∀ t < n - 1, ∀ k ∈ I,
      hS5.delta (t + 1) k ≤ Wb k + predictionBStar J0 I (hS5.delta t) k := by
    intro t ht k hk
    simpa [Wb, J0, I] using hS5.delta_coarse t ht k hk
  have hfinal : ∀ k ∈ I,
      hS5.delta n k ≤ Wbp k + predictionBStar J1 I (hS5.delta (n - 1)) k := by
    intro k hk
    simpa [Wbp, J1, I] using hS5.delta_final k hk
  have hbd := background_bound_of_iterate hJ0nn hJ1nn Wb Wbp Δ C0 hS5.delta n hn
    hzero hcoarse hfinal
  intro k hk
  have hkbd := hbd k hk
  unfold predictionVerr
  simpa [I, J0, J1, Wb, Wbp, Δ] using hkbd

/-- Pointwise bound on the actual background variation at the final
background iterate. -/
theorem background_variation_le_Verr
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInput α T f χ row flow n s N i j Z C0 C0') :
    ∀ k ∈ predictionIndexSet i j, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j n k u Z) u ≤
        predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
  intro k hk u hu
  exact le_trans (hS5.delta_bounds n k hk u hu)
    (background_bound_of_S5 hrow hN hn hS5 k hk)

/-! ## Tested-particle bound `eq:trpred` -/

/-- The tested-particle variation bound `eq:trpred` (TeX 1628--1632),
from the explicit S5 variation input, the S9 comparison, a good row bound
for `J^b`, and the geometric `N^{-100}` tail condition. -/
theorem trpred_of_S5
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 C0' : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hS5 : S5VariationInput α T f χ row flow n s N i j Z C0 C0')
    (hrowJ_le : predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ 1 / 2)
    (htail : C0' * (predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
      (predictionIndexSet i j) i) ^ n ≤ ((N : ℝ) ^ (-100 : ℝ))) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
        2 * (predictionSource α χ row N i j Z +
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
        + ((N : ℝ) ^ (-100 : ℝ)) * ‖predictionDelta α f s N Z i‖ := by
  let I := predictionIndexSet i j
  let Jb : Fin N → Fin N → ℝ :=
    fun k p => predictionJ row N (signB row N) flow.Φ s k p Z
  let rowJ : ℝ := predictionRowSum Jb I i
  let Δi : ℝ := ‖predictionDelta α f s N Z i‖
  have hJrow_nn : 0 ≤ rowJ := by
    unfold rowJ predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hrowJ_zero_le : 0 ≤ rowJ := hJrow_nn
  -- geometric sum bound
  have hgeom : (∑ r ∈ Finset.range n, rowJ ^ r) ≤ 2 :=
    geom_sum_le_two hJrow_nn hrowJ_le n
  -- negativity/nonnegativity of the source of the tested recurrence
  have hsum_delta_nn : 0 ≤ ∑ k ∈ I,
      predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    exact mul_nonneg (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (hS5.delta_nonneg n k hk)
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  have hS_nn : 0 ≤ predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k :=
    add_nonneg hsource_nn hsum_delta_nn
  -- the algebraic tested recurrence
  have hit := tested_recurrence_iterate
    (predictionSource α χ row N i j Z +
      ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k)
    (C0' * Δi) rowJ n hS5.tau hJrow_nn
    (by simpa [Δi] using hS5.tau_zero)
    (fun t ht => by
      simpa [rowJ, Jb, I] using hS5.tau_step t ht)
    n le_rfl
  -- compare `delta n` with `Verr`
  have hdelta_le_verr : ∀ k ∈ I, hS5.delta n k ≤
      predictionVerr α f χ row N flow.Φ s n i j Z C0 k :=
    background_bound_of_S5 hrow hN hn hS5
  have hsum_le : ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      ∑ k ∈ I,
        predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_left (hdelta_le_verr k hk)
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
  have hS_le : predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k ≤
      predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k := by
    linarith [hsum_le]
  have hfirst : (∑ r ∈ Finset.range n, rowJ ^ r) *
        (predictionSource α χ row N i j Z +
          ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * hS5.delta n k) := by
    have hm := mul_le_mul_of_nonneg_right hgeom hS_nn
    linarith
  have hsecond : rowJ ^ n * (C0' * Δi) ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    have hDelta_nn : 0 ≤ Δi := norm_nonneg _
    calc rowJ ^ n * (C0' * Δi)
        = (C0' * rowJ ^ n) * Δi := by ring_nf
      _ ≤ ((N : ℝ) ^ (-100 : ℝ)) * Δi :=
          mul_le_mul_of_nonneg_right (by simpa [rowJ, Jb, I] using htail) hDelta_nn
  have hbound_tau : hS5.tau n ≤
      2 * (predictionSource α χ row N i j Z +
        ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
        + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
    calc hS5.tau n
        ≤ (∑ r ∈ Finset.range n, rowJ ^ r) *
            (predictionSource α χ row N i j Z +
              ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
                hS5.delta n k) + rowJ ^ n * (C0' * Δi) := by
              simpa [Δi] using hit
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              hS5.delta n k) + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
            linarith [hfirst, hsecond]
      _ ≤ 2 * (predictionSource α χ row N i j Z +
            ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerr α f χ row N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) * Δi := by
            have : 2 * (predictionSource α χ row N i j Z +
                ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
                  hS5.delta n k) ≤
                2 * (predictionSource α χ row N i j Z +
                  ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z *
                    predictionVerr α f χ row N flow.Φ s n i j Z C0 k) :=
              mul_le_mul_of_nonneg_left hS_le (by norm_num)
            linarith
  intro u hu
  exact le_trans (hS5.tau_bounds n u hu) hbound_tau

/-- From the good-row bound for the coarse matrix `J^b`, the tested-row
geometric factor is eventually at most `1/2` and the `n`-th power tail is
at most `N^{-100}`. -/
lemma eventually_rowJ_le_half_and_tail {row : ScalesRow} (hrow : IsSignScaleRow row)
    {K C C0' : ℝ} (hKC : 0 ≤ K * C) (hC0' : 0 ≤ C0') {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ᶠ N : ℕ in atTop, ∀ rowJ : ℝ, 0 ≤ rowJ →
      rowJ ≤ K * (C * predictionTarget row N 0) →
      rowJ ≤ 1 / 2 ∧ C0' * rowJ ^ n ≤ (N : ℝ) ^ (-100 : ℝ) := by
  set E0 : ℝ := -predictionA0 row + predictionKappa
  have hE0neg : E0 < 0 := by
    have := predictionKappa_lt_A0 row hrow
    dsimp [E0]
    linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hA1pos : 0 < predictionA1 row := predictionA1_pos row hrow
  have hkapos : 0 < predictionKappa := predictionKappa_pos
  have hless100 : E0 * ((n : ℝ) - 1) < -100 := by
    dsimp [E0] at hexp ⊢
    linarith
  have hEn : E0 * (n : ℝ) < -100 := by
    have hrel : E0 * (n : ℝ) = E0 * ((n : ℝ) - 1) + E0 := by ring_nf
    rw [hrel]
    linarith [hE0neg, hless100]
  have hhalf_ev := eventually_const_mul_rpow_le_rpow
    (C := 2 * (K * C)) (E := E0) (F := 0) (by positivity) hE0neg
  have htail_ev := eventually_const_mul_rpow_le_rpow
    (C := C0' * (K * C) ^ n) (E := E0 * (n : ℝ)) (F := -100)
    (mul_nonneg hC0' (pow_nonneg hKC n)) hEn
  filter_upwards [hhalf_ev, htail_ev, eventually_ge_atTop (1 : ℕ)] with N hhalf htail hN
  intro rowJ hrowJ0 hrowJle
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hrowJle' : rowJ ≤ (K * C) * (N : ℝ) ^ E0 := by
    have htarget : predictionTarget row N 0 = (N : ℝ) ^ E0 := by
      simp [predictionTarget, E0]
    rw [htarget] at hrowJle
    calc rowJ ≤ K * (C * (N : ℝ) ^ E0) := hrowJle
      _ = (K * C) * (N : ℝ) ^ E0 := by ring_nf
  have hhalf : rowJ ≤ 1 / 2 := by
    have h2 : 2 * ((K * C) * (N : ℝ) ^ E0) ≤ 1 := by
      have h0 := hhalf
      rw [Real.rpow_zero] at h0
      calc 2 * ((K * C) * (N : ℝ) ^ E0) =
          (2 * (K * C)) * (N : ℝ) ^ E0 := by ring_nf
        _ ≤ 1 := h0
    have hmid : (K * C) * (N : ℝ) ^ E0 ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      simpa [mul_comm] using h2
    exact le_trans hrowJle' hmid
  refine ⟨hhalf, ?_⟩
  have hpow_le : rowJ ^ n ≤ ((K * C) * (N : ℝ) ^ E0) ^ n :=
    pow_le_pow_left₀ hrowJ0 hrowJle' n
  have hpow_eq : ((K * C) * (N : ℝ) ^ E0) ^ n =
      (K * C) ^ n * (N : ℝ) ^ (E0 * (n : ℝ)) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hC0row : C0' * rowJ ^ n ≤ C0' * ((K * C) ^ n * (N : ℝ) ^ (E0 * (n : ℝ))) := by
    rw [← hpow_eq]
    exact mul_le_mul_of_nonneg_left hpow_le hC0'
  have htail' : C0' * ((K * C) ^ n * (N : ℝ) ^ (E0 * (n : ℝ))) ≤
      (N : ℝ) ^ (-100 : ℝ) := by
    have h := htail
    -- h : C0' * (K*C)^n * N^(E0*n) ≤ N^(-100)
    calc C0' * ((K * C) ^ n * (N : ℝ) ^ (E0 * (n : ℝ)))
        = (C0' * (K * C) ^ n) * (N : ℝ) ^ (E0 * (n : ℝ)) := by ring_nf
      _ ≤ (N : ℝ) ^ (-100 : ℝ) := h
  exact le_trans hC0row htail'

/-- Assembled `eq:trpred` on the good event, conditional only on the
explicit open inputs `S9JInput` (for the row comparison `J ≤ K H`) and
`S5VariationInput` (the predicted-path variation equations). -/
theorem eq_trpred_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hS9 : S9JInput α T f χ flow s)
    {r : Fin 2} {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 (signRowOf r) + predictionKappa +
      (-predictionA0 (signRowOf r) + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C0 C0' : ℝ, 0 ≤ C0' → ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N) (Z : Config N),
        PredictionGood C α T f χ flow s N Z →
        S5VariationInput α T f χ (signRowOf r) flow n s N i j Z C0 C0' →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N),
          variationSize
              (testedVariation α χ (signRowOf r) flow.Φ n s N i j i n u Z) u ≤
            2 * (predictionSource α χ (signRowOf r) N i j Z +
              ∑ k ∈ predictionIndexSet i j,
                predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z *
                  predictionVerr α f χ (signRowOf r) N flow.Φ s n i j Z C0 k)
            + ((N : ℝ) ^ (-100 : ℝ)) *
                ‖predictionDelta α f s N Z i‖ := by
  intro C0 C0' hC0'
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  have hrow : IsSignScaleRow (signRowOf r) := by
    fin_cases r
    · simp [signRowOf, IsSignScaleRow]
    · simp [signRowOf, IsSignScaleRow]
  have hKC : 0 ≤ K * C := mul_nonneg hK0 hC
  filter_upwards [eventually_rowJ_le_half_and_tail (row := signRowOf r) hrow hKC hC0' hn hexp,
    eventually_ge_atTop (1 : ℕ)] with N hrowtail hN
  intro i j Z hgood hS5
  have hrow0' : predictionRowSum
      (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k p Z)
      (predictionIndexSet i j) i ≤ K * (C * predictionTarget (signRowOf r) N 0) := by
    have hset : predictionRadii (signRowOf r) N 0 = signB (signRowOf r) N :=
      predictionRadii_zero (signRowOf r) N
    have hsum : ∑ k ∈ predictionIndexSet i j,
          predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z ≤
        ∑ k ∈ predictionIndexSet i j,
          K * predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact hK (signRowOf r) hrow N hN (signB (signRowOf r) N) (by
        rw [← hset]
        exact (isS2Radius_iff_exists_fin2 (signRowOf r) N _).mpr ⟨0, rfl⟩) i k Z
    unfold predictionRowSum
    calc ∑ k ∈ predictionIndexSet i j,
          predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z
        ≤ ∑ k ∈ predictionIndexSet i j,
            K * predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z := hsum
      _ = K * (∑ k ∈ predictionIndexSet i j,
            predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s i k Z) := by
            rw [Finset.mul_sum]
      _ ≤ K * (C * predictionTarget (signRowOf r) N 0) := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            have hsetidx : predictionIndexSet i j = predictionOmitIndex i j j := by
              ext l
              simp only [predictionIndexSet, predictionOmitIndex, Finset.mem_erase,
                Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            have hH := prediction_good_row_bound hC flow s N Z hgood r 0 i j j
            have heq : predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N 0)
                flow.Φ s i j j Z =
                ∑ k ∈ predictionIndexSet i j,
                  predictionH (signRowOf r) N (predictionRadii (signRowOf r) N 0)
                    flow.Φ s i k Z := by
              unfold predictionHSum; rw [hsetidx]
            rw [heq, hset] at hH
            exact hH
  have hrowJ_nn : 0 ≤ predictionRowSum
      (fun k p => predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k p Z)
      (predictionIndexSet i j) i := by
    unfold predictionRowSum
    refine Finset.sum_nonneg fun k hk => ?_
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hcond := hrowtail _ hrowJ_nn hrow0'
  exact trpred_of_S5 hrow hN hn hS5 hcond.1 hcond.2

end RieszChaos.ProofsB.S10
