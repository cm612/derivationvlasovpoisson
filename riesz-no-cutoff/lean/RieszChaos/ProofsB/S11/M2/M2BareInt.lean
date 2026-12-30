module

public import RieszChaos.ProofsB.S11.M2.M2BareBound

/-!
# m2: integrability of the `bare_decomp` coefficients

The coefficients `bareCoeff` are measurable and bounded in `Z` by an
explicit constant, hence integrable for the probability measure
`productLaw f s N`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Entrywise bound constant for `predictionJMatrix` at radius `lval`. -/
noncomputable def m2CJ (row : ScalesRow) (N : ℕ) (lval : ℝ) : ℝ :=
  65 * (signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))

/-- Crude `Z`-uniform bound on `bareLin` applied to a basis vector. -/
noncomputable def m2BareConst (row : ScalesRow) (N : ℕ) (n : ℕ) (C0 : ℝ) : ℝ :=
  let CJ0 := m2CJ row N (signB row N)
  let CJ1 := m2CJ row N (signBPrime row N)
  1 + 2 * (N : ℝ) * CJ1 * ((n : ℝ) + C0) * (max 1 (2 * (N : ℝ) * CJ0)) ^ n

lemma m2CJ_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (d : ℝ) :
    0 ≤ 65 * (signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + d))) := by
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hdiv : 0 ≤ signH row N / (N : ℝ) :=
    div_nonneg hh0 (Nat.cast_nonneg N)
  have hpow : 0 ≤ lval ^ (-3 + d) := Real.rpow_nonneg hl.le _
  positivity

lemma m2CJ_nonneg' (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    0 ≤ m2CJ row N lval :=
  m2CJ_nonneg row hN hl (row.d : ℝ)

lemma m2BareConst_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {C0 : ℝ}
    (hC0 : 0 ≤ C0) : 0 ≤ m2BareConst row N n C0 := by
  have hCJ0 := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCJ1 := m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : 0 ≤ max 1 (2 * (N : ℝ) * m2CJ row N (signB row N)) :=
    le_trans zero_le_one (le_max_left _ _)
  dsimp [m2BareConst]
  have hpow0 : 0 ≤ (max 1 (2 * (N : ℝ) * m2CJ row N (signB row N))) ^ n :=
    pow_nonneg hD0 n
  have hcoef0 : 0 ≤ 2 * (N : ℝ) * m2CJ row N (signBPrime row N) *
      ((n : ℝ) + C0) := by positivity
  positivity

lemma bareLin_basis_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ} {N : ℕ} {i j : Fin N}
    {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) (hN : 1 ≤ N)
    (Z : Config N) (p : Fin N) {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    bareLin row N flow.Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k ≤
      m2BareConst row N n C0 := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set I := predictionIndexSet i j
  set CJ0 := m2CJ row N (signB row N)
  set CJ1 := m2CJ row N (signBPrime row N)
  have hCJ00 : 0 ≤ CJ0 := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCJ10 : 0 ≤ CJ1 := m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  set J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0le : ∀ a b, J0 a b ≤ CJ0 := by
    intro a b
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
      hframe hrow hN (Or.inl rfl) hs a b Z
    have hnn : 0 ≤ J0 a b :=
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hbd
    exact hbd
  have hJ1le : ∀ a b, J1 a b ≤ CJ1 := by
    intro a b
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
      hframe hrow hN (Or.inr rfl) hs a b Z
    have hnn : 0 ≤ J1 a b :=
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hbd
    exact hbd
  have hrowJ0 : ∀ a ∈ I, predictionRowSum J0 I a ≤ (N : ℝ) * CJ0 := by
    intro a ha
    unfold predictionRowSum
    calc ∑ b ∈ I, J0 a b ≤ ∑ _b ∈ I, CJ0 :=
          Finset.sum_le_sum fun b _ => hJ0le a b
      _ = (I.card : ℝ) * CJ0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * CJ0 := by
          refine mul_le_mul_of_nonneg_right ?_ hCJ00
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  have hrowJ1 : ∀ a ∈ I, predictionRowSum J1 I a ≤ (N : ℝ) * CJ1 := by
    intro a ha
    unfold predictionRowSum
    calc ∑ b ∈ I, J1 a b ≤ ∑ _b ∈ I, CJ1 :=
          Finset.sum_le_sum fun b _ => hJ1le a b
      _ = (I.card : ℝ) * CJ1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * CJ1 := by
          refine mul_le_mul_of_nonneg_right ?_ hCJ10
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  let v : Fin N → ℝ := fun q => if q = p then (1 : ℝ) else 0
  have hv0 : ∀ q ∈ I, 0 ≤ v q := fun q _ => by
    dsimp [v]; split_ifs <;> norm_num
  have hvM : ∀ q ∈ I, v q ≤ 1 := fun q _ => by
    dsimp [v]; split_ifs <;> norm_num
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b :=
    fun a b _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b :=
    fun a b _ _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
  set D0 : ℝ := max 1 (2 * (N : ℝ) * CJ0)
  have hD0ge1 : 1 ≤ D0 := le_max_left _ _
  have hD0nn : 0 ≤ D0 := le_trans zero_le_one hD0ge1
  have hpow : ∀ r : ℕ, ∀ q ∈ I, predictionBStarPow J0 I r v q ≤ D0 ^ r := by
    intro r q hq
    have h := predictionBStarPow_sup_bound (J := J0) (I := I) hJ0nn
      (rho := (N : ℝ) * CJ0) (M := 1) (mul_nonneg hNpos.le hCJ00) (by norm_num)
      hrowJ0 hv0 hvM r q hq
    calc predictionBStarPow J0 I r v q
        ≤ (2 * ((N : ℝ) * CJ0)) ^ r * 1 := h
      _ = (2 * (N : ℝ) * CJ0) ^ r := by ring
      _ ≤ D0 ^ r := pow_le_pow_left₀ (by positivity) (le_max_right _ _) r
  set S : Fin N → ℝ := fun q =>
    ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v q
  have hSle : ∀ q ∈ I, S q ≤ (n : ℝ) * D0 ^ n := by
    intro q hq
    calc S q ≤ ∑ _r ∈ Finset.range (n - 1), D0 ^ n := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrlt : r < n - 1 := Finset.mem_range.mp hr
          exact le_trans (hpow r q hq) (pow_le_pow_right₀ hD0ge1
            (le_of_lt (lt_of_lt_of_le hrlt (Nat.sub_le n 1))))
      _ = ((n - 1 : ℕ) : ℝ) * D0 ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * D0 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD0nn n)
          exact_mod_cast Nat.sub_le n 1
  have hBS : predictionBStar J1 I S k ≤
      2 * (N : ℝ) * CJ1 * ((n : ℝ) * D0 ^ n) := by
    change ∑ p ∈ I, J1 k p * (S k + S p) ≤ _
    calc ∑ p ∈ I, J1 k p * (S k + S p)
        ≤ ∑ p ∈ I, J1 k p * (2 * ((n : ℝ) * D0 ^ n)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_left
            (by linarith [hSle q hq, hSle k hk]) (hJ1nn k q hk hq)
      _ = predictionRowSum J1 I k * (2 * ((n : ℝ) * D0 ^ n)) := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ (N : ℝ) * CJ1 * (2 * ((n : ℝ) * D0 ^ n)) :=
          mul_le_mul_of_nonneg_right (hrowJ1 k hk) (by positivity)
      _ = 2 * (N : ℝ) * CJ1 * ((n : ℝ) * D0 ^ n) := by ring
  have hBT : predictionBStar J1 I
      (predictionBStarPow J0 I (n - 1) v) k ≤ 2 * (N : ℝ) * CJ1 * D0 ^ n := by
    change ∑ p ∈ I, J1 k p *
          (predictionBStarPow J0 I (n - 1) v k +
            predictionBStarPow J0 I (n - 1) v p) ≤ _
    calc ∑ p ∈ I, J1 k p *
          (predictionBStarPow J0 I (n - 1) v k +
            predictionBStarPow J0 I (n - 1) v p)
        ≤ ∑ p ∈ I, J1 k p * (2 * D0 ^ n) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have h1 : predictionBStarPow J0 I (n - 1) v q ≤ D0 ^ n :=
            le_trans (hpow (n - 1) q hq)
              (pow_le_pow_right₀ hD0ge1 (Nat.sub_le n 1))
          have h2 : predictionBStarPow J0 I (n - 1) v k ≤ D0 ^ n :=
            le_trans (hpow (n - 1) k hk)
              (pow_le_pow_right₀ hD0ge1 (Nat.sub_le n 1))
          exact mul_le_mul_of_nonneg_left (by linarith) (hJ1nn k q hk hq)
      _ = predictionRowSum J1 I k * (2 * D0 ^ n) := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ (N : ℝ) * CJ1 * (2 * D0 ^ n) :=
          mul_le_mul_of_nonneg_right (hrowJ1 k hk) (by positivity)
      _ = 2 * (N : ℝ) * CJ1 * D0 ^ n := by ring
  rw [bareLin_eq_formula]
  have hBS' := hBS
  have hBT' := hBT
  have hterm := mul_le_mul_of_nonneg_left hBT' hC0
  change v k + predictionBStar J1 I S k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) v) k ≤
    m2BareConst row N n C0
  have hvk : v k ≤ 1 := by
    dsimp [v]; split_ifs <;> norm_num
  have hfin : v k + 2 * (N : ℝ) * CJ1 * ((n : ℝ) * D0 ^ n) +
      C0 * (2 * (N : ℝ) * CJ1 * D0 ^ n) =
      1 + 2 * (N : ℝ) * CJ1 * ((n : ℝ) + C0) * D0 ^ n +
        (v k - 1) := by ring
  have htarget : m2BareConst row N n C0 =
      1 + 2 * (N : ℝ) * CJ1 * ((n : ℝ) + C0) * D0 ^ n := by
    simp only [m2BareConst, D0, CJ0, CJ1]
  rw [htarget]
  nlinarith [hBS', hterm, hvk]

/-- Integrability of each `bareCoeff` component. -/
lemma integrable_bareCoeff
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ} {N : ℕ} {i j : Fin N}
    {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) (hN : 1 ≤ N)
    (p : Fin N) :
    Integrable (fun Z : Config N => bareCoeff α χ row N flow.Φ s n i j Z C0 p)
      (productLaw f s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set CJ0 := m2CJ row N (signB row N)
  have hCJ00 : 0 ≤ CJ0 := m2CJ_nonneg' row hN (signB_pos' row hN)
  set B : ℝ := m2BareConst row N n C0
  have hB0 : 0 ≤ B := m2BareConst_nonneg row hN n hC0
  set bound : ℝ := (1 / (N : ℝ)) * (1 + (N : ℝ) * CJ0 * B)
  have hbound0 : 0 ≤ bound := by
    dsimp [bound]
    positivity
  have hmeas : AEStronglyMeasurable
      (fun Z : Config N => bareCoeff α χ row N flow.Φ s n i j Z C0 p)
      (productLaw f s N) :=
    (measurable_bareCoeff flow α χ row s n i j C0 p).aestronglyMeasurable
  refine Integrable.of_bound hmeas bound (Eventually.of_forall fun Z => ?_)
  have hnonneg : 0 ≤ bareCoeff α χ row N flow.Φ s n i j Z C0 p :=
    bareCoeff_nonneg α χ row flow.Φ s n i j Z hN hrow hC0 p
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hle : bareCoeff α χ row N flow.Φ s n i j Z C0 p ≤ bound := by
    unfold bareCoeff
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hif : (if p = i then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hsum : ∑ k ∈ predictionIndexSet i j,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          bareLin row N flow.Φ s n i j Z C0
            (fun q => if q = p then (1 : ℝ) else 0) k ≤
        (N : ℝ) * CJ0 * B := by
      calc ∑ k ∈ predictionIndexSet i j,
            RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
              bareLin row N flow.Φ s n i j Z C0
                (fun q => if q = p then (1 : ℝ) else 0) k
          ≤ ∑ _k ∈ predictionIndexSet i j, CJ0 * B := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hJbd : RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
                flow.Φ s i k Z ≤ CJ0 := by
              have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound
                (flow := flow) (s := s) hframe hrow hN (Or.inl rfl) hs i k Z
              have habs : |RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
                  flow.Φ s i k Z| ≤ CJ0 := by
                simpa [CJ0, m2CJ, predictionJMatrix] using hbd
              have hnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN
                (Or.inl rfl) flow.Φ s i k Z
              rwa [abs_of_nonneg hnn] at habs
            have hBbd : bareLin row N flow.Φ s n i j Z C0
                (fun q => if q = p then (1 : ℝ) else 0) k ≤ B :=
              bareLin_basis_le hbase hframe hχ hrow hα hd hs hC0 hN Z p hk
            have hF0 : 0 ≤ bareLin row N flow.Φ s n i j Z C0
                (fun q => if q = p then (1 : ℝ) else 0) k :=
              bareLin_nonneg row flow.Φ s n i j Z hN hrow hC0
                (fun q => by split_ifs <;> norm_num) hk
            exact mul_le_mul hJbd hBbd hF0 hCJ00
        _ = ((predictionIndexSet i j).card : ℝ) * (CJ0 * B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (CJ0 * B) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCJ00 hB0)
            have hc : (predictionIndexSet i j).card ≤ N := by
              have := Finset.card_le_univ (predictionIndexSet i j)
              simpa using this
            exact_mod_cast hc
        _ = (N : ℝ) * CJ0 * B := by ring
    nlinarith [hif, hsum]
  exact hle

end RieszChaos.ProofsB.S11.M2
