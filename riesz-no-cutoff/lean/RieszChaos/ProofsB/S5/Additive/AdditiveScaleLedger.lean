module

public import RieszChaos.ProofsB.S5.Additive.AdditiveScale

/-!
# Integral-scale corollaries for the additive remainders

Event-integral lemma, target exponent arithmetic, and the main
`O(N^{-99})` expected row-mean bound for the propagated background
remainder on `PredictionGood`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Event integral and target exponent arithmetic -/

/-- If `0 ≤ g ≤ c S` on `G` and `S` is integrable and nonnegative, the
`G`-indicator integral of `g` is at most `c ∫ S`. -/
lemma integral_indicator_le_of_event_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) {g S : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hSint : Integrable S μ)
    (hSnn : ∀ Z, 0 ≤ S Z) {c : ℝ} (hc : 0 ≤ c)
    (hgG : ∀ Z ∈ G, 0 ≤ g Z)
    (hpoint : ∀ Z ∈ G, g Z ≤ c * S Z) :
    ∫ Z, Set.indicator G (fun _ => (1 : ℝ)) Z * g Z ∂μ ≤ c * ∫ Z, S Z ∂μ := by
  classical
  let ind : Ω → ℝ := fun Z => if Z ∈ G then 1 else 0
  have hind_eq : Set.indicator G (fun _ : Ω => (1 : ℝ)) = ind := by
    funext Z
    by_cases hZ : Z ∈ G <;> simp [Set.indicator, ind, hZ]
  rw [hind_eq]
  have hind_meas : Measurable ind :=
    Measurable.ite hG measurable_const measurable_const
  have hfg_meas : AEStronglyMeasurable (fun Z => ind Z * g Z) μ :=
    hind_meas.aestronglyMeasurable.mul hg
  have hbound : ∀ Z, ind Z * g Z ≤ c * S Z := by
    intro Z
    by_cases hZ : Z ∈ G
    · simp [ind, hZ]
      exact hpoint Z hZ
    · simp [ind, hZ]
      exact mul_nonneg hc (hSnn Z)
  have hnorm : ∀ Z, ‖ind Z * g Z‖ ≤ c * S Z := by
    intro Z
    by_cases hZ : Z ∈ G
    · simp [ind, hZ]
      rw [abs_of_nonneg (hgG Z hZ)]
      exact hpoint Z hZ
    · simp [ind, hZ]
      exact mul_nonneg hc (hSnn Z)
  have hdom : Integrable (fun Z => c * S Z) μ := hSint.const_mul c
  have hInt : Integrable (fun Z => ind Z * g Z) μ :=
    Integrable.mono' hdom hfg_meas (Filter.Eventually.of_forall hnorm)
  have hmono := integral_mono hInt hdom hbound
  calc ∫ Z, ind Z * g Z ∂μ ≤ ∫ Z, c * S Z ∂μ := hmono
    _ = c * ∫ Z, S Z ∂μ := by rw [integral_const_mul]

/-- Exact target-scale arithmetic: if
`a_1 + κ + (n-1)(-a_0+κ) < -100`, then the row-mean propagation factor
times `C2 * M * N` is eventually at most `M * C2 * N^{-99}`. -/
lemma eventually_target_prod_mul_le_rpow
    {row : ScalesRow} (hrow : IsSignScaleRow row) {n : ℕ} (hn : 2 ≤ n)
    {K C C2 M : ℝ} (hK0 : 0 ≤ K) (hC0 : 0 ≤ C) (hC20 : 0 ≤ C2) (hM0 : 0 ≤ M)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ᶠ N : ℕ in atTop,
      2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
          (C2 * (M * (N : ℝ))) ≤ M * C2 * (N : ℝ) ^ (-99 : ℝ) := by
  let T0 : ℝ := -predictionA0 row + predictionKappa
  let T1 : ℝ := predictionA1 row + predictionKappa
  let E : ℝ := T1 + T0 * ((n : ℝ) - 1) + 1
  have hE : E < -99 := by
    dsimp [E, T0, T1]
    linarith
  have hA0 : 0 ≤ 2 * (K * C) * (2 * (K * C)) ^ (n - 1) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hK0 hC0))
      (pow_nonneg (mul_nonneg (by norm_num) (mul_nonneg hK0 hC0)) _)
  have hev := eventually_const_mul_rpow_le_rpow (C := 2 * (K * C) * (2 * (K * C)) ^ (n - 1))
    (E := E) (F := -99) hA0 hE
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNle hNge
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hT0eq : predictionTarget row N 0 = (N : ℝ) ^ T0 := by
    simp [predictionTarget, T0]
  have hT1eq : predictionTarget row N 1 = (N : ℝ) ^ T1 := by
    simp [predictionTarget, T1]
  have hpow_eq : (2 * (K * (C * (N : ℝ) ^ T0))) ^ (n - 1) =
      (2 * (K * C)) ^ (n - 1) * (N : ℝ) ^ (T0 * ((n : ℝ) - 1)) := by
    have hbase : 2 * (K * (C * (N : ℝ) ^ T0)) = (2 * (K * C)) * (N : ℝ) ^ T0 := by ring
    rw [hbase, mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((N : ℝ) ^ T0) (n - 1), Real.rpow_mul hNpos.le]
    congr 1
    have h1n : (1 : ℕ) ≤ n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub h1n]
      norm_num
    rw [hcast]
  have hprod_eq : 2 * (K * (C * (N : ℝ) ^ T1)) *
        ((2 * (K * C)) ^ (n - 1) * (N : ℝ) ^ (T0 * ((n : ℝ) - 1))) *
          (C2 * (M * (N : ℝ))) =
      (2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * M * C2 * (N : ℝ) ^ E := by
    have hNpow : (N : ℝ) ^ T1 * (N : ℝ) ^ (T0 * ((n : ℝ) - 1)) * (N : ℝ) =
        (N : ℝ) ^ E := by
      rw [← Real.rpow_add hNpos]
      nth_rewrite 2 [show (N : ℝ) = (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]
    calc 2 * (K * (C * (N : ℝ) ^ T1)) *
          ((2 * (K * C)) ^ (n - 1) * (N : ℝ) ^ (T0 * ((n : ℝ) - 1))) *
            (C2 * (M * (N : ℝ)))
        = (2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * M * C2 *
            ((N : ℝ) ^ T1 * (N : ℝ) ^ (T0 * ((n : ℝ) - 1)) * (N : ℝ)) := by ring
      _ = (2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * M * C2 * (N : ℝ) ^ E := by
          rw [hNpow]
  rw [hT1eq, hT0eq, hpow_eq, hprod_eq]
  have hMle := mul_le_mul_of_nonneg_left hNle (mul_nonneg hM0 hC20)
  calc (2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * M * C2 * (N : ℝ) ^ E
      ≤ M * C2 * (N : ℝ) ^ (-99 : ℝ) := by
        have hcomm : (2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * M * C2 * (N : ℝ) ^ E =
            M * C2 * ((2 * (K * C) * (2 * (K * C)) ^ (n - 1)) * (N : ℝ) ^ E) := by ring
        rw [hcomm]
        exact hMle

/-! ## Expected propagated remainder on the good event -/

/-- The main scale-audit statement: on `PredictionGood C`, the expected
row mean of the propagated background remainder with
`R_k = C2 (1 + |v_k|)` is `≤ M C2 N^{-99}` eventually, for any fixed `n`
with the standard `N^{-100}` exponent condition (strengthened by one power
in the crude `L¹` moment). -/
theorem propagatedRemainder_rowMean_goodIntegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hS9 : S9JInput α T f χ flow s)
    (hrow : IsSignScaleRow row) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∀ C : ℝ, 0 ≤ C →
      ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (i j : Fin N),
          (∫ Z : Config N,
            Set.indicator {Z : Config N | PredictionGood C α T f χ flow s N Z}
              (fun _ => (1 : ℝ)) Z *
              predictionRowMean (predictionIndexSet i j)
                (fun k => predictionBStar
                  (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                    (signBPrime row N) flow.Φ s k p Z)
                  (predictionIndexSet i j)
                  (predictionBStarPow
                    (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                      (signB row N) flow.Φ s k p Z)
                    (predictionIndexSet i j) (n - 1)
                    (fun p => C2 * (1 + ‖velocity (Z p)‖))) k)
              ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-99 : ℝ) := by
  intro C2 hC2 C hC
  obtain ⟨M, hM0, hM⟩ := exists_productLaw_sum_one_add_velocity_le hbase
  obtain ⟨K, hK0, hK⟩ := hS9.le_H
  refine ⟨M, hM0, ?_⟩
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  have hev := eventually_target_prod_mul_le_rpow (row := row) hrow hn
    (K := K) (C := C) (C2 := C2) (M := M) hK0 hC hC2 hM0 hexp
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNbound hNge
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    haveI := hμprob
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hprodprob
  intro i j
  let I := predictionIndexSet i j
  let S : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let g : Config N → ℝ := fun Z =>
    predictionRowMean I
      (fun k => predictionBStar
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
          (signBPrime row N) flow.Φ s k p Z)
        I
        (predictionBStarPow
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (signB row N) flow.Φ s k p Z)
          I (n - 1)
          (fun p => C2 * (1 + ‖velocity (Z p)‖))) k)
  have hGmeas : MeasurableSet {Z : Config N | PredictionGood C α T f χ flow s N Z} :=
    measurableSet_predictionGood C hα hbase.toC2 hχ flow hs N
  have hgmeas : AEStronglyMeasurable g (productLaw f s N) :=
    (measurable_predictionRowMean_propagatedRemainder (α := α) (T := T) (f := f)
      flow s hrow hNge i j n C2).aestronglyMeasurable
  have hSint : Integrable S (productLaw f s N) :=
    integrable_productLaw_sum_one_add_velocity hbase hsprof N
  have hSnn : ∀ Z, 0 ≤ S Z := fun Z => Finset.sum_nonneg fun p _ => by positivity
  have hgG : ∀ Z ∈ {Z : Config N | PredictionGood C α T f χ flow s N Z}, 0 ≤ g Z := by
    intro Z _
    dsimp [g, predictionRowMean]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
    have hJ0nn : ∀ k p : Fin N, k ∈ I → p ∈ I → 0 ≤
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z :=
      fun k p _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hNge (Or.inl rfl)
        flow.Φ s k p Z
    have hJ1nn : ∀ k p : Fin N, k ∈ I → p ∈ I → 0 ≤
        RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z :=
      fun k p _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hNge (Or.inr rfl)
        flow.Φ s k p Z
    have hRnn : ∀ p ∈ I, 0 ≤ C2 * (1 + ‖velocity (Z p)‖) :=
      fun p _ => mul_nonneg hC2 (by positivity)
    have hv0 := predictionBStarPow_nonneg hJ0nn hRnn (n - 1)
    exact predictionBStar_nonneg hJ1nn hv0 k hk
  have hpoint : ∀ Z ∈ {Z : Config N | PredictionGood C α T f χ flow s N Z},
      g Z ≤ (2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) * S Z := by
    intro Z hgood
    have hKH : ∀ (lval : ℝ), IsS2Radius row N lval → ∀ k p : Fin N,
        RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z ≤
          K * predictionH row N lval flow.Φ s k p Z :=
      fun lval hl k p => hK row hrow N hNge lval hl k p Z
    have h := predictionRowMean_propagatedRemainder_good_le (C := C) (K := K) (C2 := C2)
      (i := i) (j := j) hC hK0 hC2 hgood hrow hNge n hn hKH
    have hsum_le : C2 * (∑ p ∈ I, (1 + ‖velocity (Z p)‖)) ≤ C2 * S Z := by
      refine mul_le_mul_of_nonneg_left ?_ hC2
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun p _ _ => by positivity)
    have hfac0 : 0 ≤ 2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) := by
      simpa using propagationFactor_nonneg (row := row) (N := N) (n := n)
        (K := K) (C := C) (C2 := 1) hrow hNge hK0 hC (by norm_num)
    calc g Z ≤ 2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
            (C2 * (∑ p ∈ I, (1 + ‖velocity (Z p)‖))) := h
      _ ≤ 2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * (C2 * S Z) :=
          mul_le_mul_of_nonneg_left hsum_le hfac0
      _ = (2 * (K * (C * predictionTarget row N 1)) *
            (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) * S Z := by ring
  have hc0 : 0 ≤ 2 * (K * (C * predictionTarget row N 1)) *
      (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2 :=
    propagationFactor_nonneg hrow hNge hK0 hC hC2
  have hInt := integral_indicator_le_of_event_le hGmeas hgmeas hSint hSnn hc0 hgG hpoint
  have hMbound := hM s hsprof N
  have hfinal : (2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) *
        ∫ Z : Config N, S Z ∂(productLaw f s N) ≤ M * C2 * (N : ℝ) ^ (-99 : ℝ) := by
    have hIntS_le : ∫ Z : Config N, S Z ∂(productLaw f s N) ≤ M * (N : ℝ) := by
      simpa [S] using hMbound
    calc (2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) *
          ∫ Z : Config N, S Z ∂(productLaw f s N)
        ≤ (2 * (K * (C * predictionTarget row N 1)) *
            (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) *
              (M * (N : ℝ)) := mul_le_mul_of_nonneg_left hIntS_le hc0
      _ = 2 * (K * (C * predictionTarget row N 1)) *
            (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
              (C2 * (M * (N : ℝ))) := by ring
      _ ≤ M * C2 * (N : ℝ) ^ (-99 : ℝ) := hNbound
  calc (∫ Z : Config N,
        Set.indicator {Z : Config N | PredictionGood C α T f χ flow s N Z}
            (fun _ => (1 : ℝ)) Z * g Z ∂(productLaw f s N))
      ≤ (2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) * C2) *
          ∫ Z : Config N, S Z ∂(productLaw f s N) := hInt
    _ ≤ M * C2 * (N : ℝ) ^ (-99 : ℝ) := hfinal

/-- The S10 `tail_mean` shape `C N^η N^{-1}` follows from
`propagatedRemainder_rowMean_goodIntegral_le`: `N^{-99} ≤ N^{-1}` for
`N ≥ 1`. -/
theorem propagatedRemainder_rowMean_goodIntegral_le_Ninv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hS9 : S9JInput α T f χ flow s)
    (hrow : IsSignScaleRow row) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∀ C : ℝ, 0 ≤ C →
      ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (i j : Fin N),
          (∫ Z : Config N,
            Set.indicator {Z : Config N | PredictionGood C α T f χ flow s N Z}
              (fun _ => (1 : ℝ)) Z *
              predictionRowMean (predictionIndexSet i j)
                (fun k => predictionBStar
                  (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                    (signBPrime row N) flow.Φ s k p Z)
                  (predictionIndexSet i j)
                  (predictionBStarPow
                    (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                      (signB row N) flow.Φ s k p Z)
                    (predictionIndexSet i j) (n - 1)
                    (fun p => C2 * (1 + ‖velocity (Z p)‖))) k)
              ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by
  intro C2 hC2 C hC
  obtain ⟨Cst, hCst0, hCst⟩ :=
    propagatedRemainder_rowMean_goodIntegral_le hα hbase hχ hS9 hrow hs hn hexp C2 hC2 C hC
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hCst, eventually_ge_atTop (1 : ℕ)] with N hNok hNge
  intro i j
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
  have hpow : (N : ℝ) ^ (-99 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCst0 hC2)
  calc (∫ Z : Config N,
        Set.indicator {Z : Config N | PredictionGood C α T f χ flow s N Z}
            (fun _ => (1 : ℝ)) Z *
            predictionRowMean (predictionIndexSet i j)
              (fun k => predictionBStar
                (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                  (signBPrime row N) flow.Φ s k p Z)
                (predictionIndexSet i j)
                (predictionBStarPow
                  (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
                    (signB row N) flow.Φ s k p Z)
                  (predictionIndexSet i j) (n - 1)
                  (fun p => C2 * (1 + ‖velocity (Z p)‖))) k)
            ∂(productLaw f s N))
      ≤ Cst * C2 * (N : ℝ) ^ (-99 : ℝ) := hNok i j
    _ ≤ Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := hmul

end RieszChaos.ProofsB.S5Additive
