module

public import RieszChaos.ProofsB.S5.SharpScale.SharpS11Canonical

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
/-- Pointwise deterministic comparison of the soft term with the row mean of
the propagated remainder:
`∑_k J^b_{ik} E_k ≤ 65 N signH² (1 + b^{-3+d}) · mean(E)`. -/
lemma sharpSoftRemainder_le_coeff_mul_mean
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {R : Fin N → ℝ} (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p) (Z : Config N) :
    sharpSoftRemainder α (row := row) flow s (n := n) i j R Z ≤
      (65 * (N : ℝ) * (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z := by
  let I := predictionIndexSet i j
  let Q : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hHnn hNpos.le
    exact mul_nonneg (mul_nonneg (by norm_num) hdiv)
      (mul_nonneg hHnn (by linarith))
  have hmean_nn : 0 ≤
      sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z :=
    sharpPropRemainderMean_nonneg (row := row) hrow hN hR
  have hterm : ∀ k ∈ I,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k ≤
        Q * ((N : ℝ) *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z) := by
    intro k hk
    have hJnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
        flow.Φ s i k Z :=
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
    have hEnn : 0 ≤ sharpPropRemainderVector α (row := row) flow s (n := n)
        i j R Z k :=
      sharpPropRemainderVector_nonneg (row := row) hrow hN hR k hk
    have hJle : RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
        flow.Φ s i k Z ≤ Q := by
      dsimp [Q]
      exact predictionJ_le_const hframe hs row hrow hN (Or.inl rfl) i k Z
    have hEmean := sharpPropRemainderVector_le_mul_mean (α := α) (T := T) (f := f)
      (row := row) (flow := flow) (s := s) (N := N) (i := i) (j := j) (n := n)
      (R := R) (Z := Z) hrow hN hR hk
    calc RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k
        ≤ Q * sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k :=
          mul_le_mul_of_nonneg_right hJle hEnn
      _ ≤ Q * ((N : ℝ) * sharpPropRemainderMean α (row := row) flow s (n := n)
            i j R Z) :=
          mul_le_mul_of_nonneg_left hEmean hQ0
  have hsum_le : sharpSoftRemainder α (row := row) flow s (n := n) i j R Z ≤
      (I.card : ℝ) * (Q * ((N : ℝ) *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z)) := by
    unfold sharpSoftRemainder
    calc ∑ k ∈ I,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
            sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k
        ≤ ∑ k ∈ I, Q * ((N : ℝ) *
            sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z) :=
          Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (Q * ((N : ℝ) *
            sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (I.card : ℝ) ≤ (N : ℝ) := by
    have hcard : I.card ≤ N := by simpa using Finset.card_le_univ I
    exact_mod_cast hcard
  have hinner0 : 0 ≤ Q * ((N : ℝ) *
      sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    positivity
  calc sharpSoftRemainder α (row := row) flow s (n := n) i j R Z
      ≤ (I.card : ℝ) * (Q * ((N : ℝ) *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z)) := hsum_le
    _ ≤ (N : ℝ) * (Q * ((N : ℝ) *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z)) :=
        mul_le_mul_of_nonneg_right hcard_le hinner0
    _ = (65 * (N : ℝ) * (signH row N) ^ 2 *
          (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z := by
        dsimp [Q]
        field_simp [hNpos.ne']

/-- Integrability of the propagated remainder mean under a global
deterministic domination by `C * ∑_p (1 + |v_p|)`. -/
lemma sharpPropRemainderMean_integrable_of_dom
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (R : Config N → Fin N → ℝ)
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p))
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    {C : ℝ} (_hC0 : 0 ≤ C)
    (hdom : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        C * (∑ p : Fin N, (1 + ‖velocity (Z p)‖))) :
    Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) := by
  have hsprof : s ∈ profileTimeInterval T := by
    refine ⟨hs.1, ?_⟩
    have hT := hbase.hT
    linarith [hs.2]
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  have hS0_int : Integrable S0 (productLaw f s N) :=
    integrable_productLaw_sum_one_add_velocity hbase hsprof N
  have hmeas : Measurable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) :=
    measurable_sharpPropRemainderMean (row := row) flow s hN hRmeas
  have hnn : ∀ Z : Config N, 0 ≤
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpPropRemainderMean_nonneg (row := row) hrow hN (hRnn Z)
  have hdom_int : Integrable (fun Z : Config N => C * S0 Z) (productLaw f s N) :=
    hS0_int.const_mul C
  refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z)]
  simpa [S0] using hdom Z

/-- Integral comparison between the soft term and its row mean, assuming
integrability of the row mean. -/
lemma integral_sharpSoftRemainder_le_mul_mean
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (R : Config N → Fin N → ℝ)
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p))
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    (hmean_int : Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N)) :
    (∫ Z : Config N,
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
      ∂(productLaw f s N)) ≤
      (65 * (N : ℝ) * (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) *
        (∫ Z : Config N,
          sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
          ∂(productLaw f s N)) := by
  let coeff : ℝ := 65 * (N : ℝ) * (signH row N) ^ 2 *
    (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hcoeff0 : 0 ≤ coeff := by
    dsimp [coeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      (pow_nonneg hHnn 2)) (by linarith)
  have hsoft_meas : Measurable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z) :=
    measurable_sharpSoftRemainder (α := α) (T := T) (f := f) (row := row)
      (flow := flow) (s := s) (N := N) hN (i := i) (j := j) (n := n)
      (R := R) hRmeas
  have hsoft_nn : ∀ Z : Config N, 0 ≤
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpSoftRemainder_nonneg (row := row) hrow hN (R := R) hRnn Z
  have hdom_int : Integrable (fun Z : Config N =>
      coeff * sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) :=
    hmean_int.const_mul coeff
  have hsoft_int : Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) := by
    refine hdom_int.mono' hsoft_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hsoft_nn Z)]
    exact sharpSoftRemainder_le_coeff_mul_mean hframe hrow hN hs (hRnn Z) Z
  have hmono := integral_mono hsoft_int hdom_int
    (fun Z => sharpSoftRemainder_le_coeff_mul_mean hframe hrow hN hs (hRnn Z) Z)
  calc (∫ Z : Config N,
        sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N))
      ≤ ∫ Z : Config N,
          coeff * sharpPropRemainderMean α (row := row) flow s (n := n)
            i j (R Z) Z ∂(productLaw f s N) := hmono
    _ = coeff * (∫ Z : Config N,
          sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
          ∂(productLaw f s N)) := by rw [integral_const_mul]


end RieszChaos.ProofsB.S5Additive
