module

public import RieszChaos.ProofsB.S11Pair
public import RieszChaos.ProofsB.S3.GoodMainArithmetic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Splitting `transcostLHS` into good and bad parts -/

lemma eventually_transcostLHS_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hIn : S11Input α T f χ row flow n s C0) :
    ∀ᶠ N : ℕ in atTop,
      transcostLHS α T f χ row flow n s N =
        transcostGoodPart α T f χ row flow n s N +
          transcostBadPart α T f χ row flow n s N := by
  filter_upwards [eventually_ge_atTop 1, hIn.integrable_LT,
    hIn.interval_integrable_LT] with N hN1 hIntLTN hIIntN
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hgoodmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    hIn.good_meas N
  have hterm : ∀ (i j : Fin N), i ≠ j →
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|
          ∂(productLaw f s N)) =
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) +
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) := by
    intro i j hij
    have hu_eq : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|
          ∂(productLaw f s N)) =
        (∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) +
        (∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) := by
      intro u hu
      let F : Config N → ℝ := fun Z =>
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|
      have hIntTotal : Integrable F (productLaw f s N) := hIntLTN i j hij u hu
      have hIntGood : Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z * F Z) (productLaw f s N) :=
        goodInd_mul_integrable hgoodmeas hIntTotal
      have hIntBad : Integrable (fun Z : Config N =>
          (1 - goodInd α T f χ flow s N Z) * F Z) (productLaw f s N) :=
        one_sub_goodInd_mul_integrable hgoodmeas hIntTotal
      have heq : F = fun Z : Config N =>
          goodInd α T f χ flow s N Z * F Z +
            (1 - goodInd α T f χ flow s N Z) * F Z := by
        funext Z; ring
      calc (∫ Z : Config N, F Z ∂(productLaw f s N))
          = ∫ Z : Config N, goodInd α T f χ flow s N Z * F Z +
              (1 - goodInd α T f χ flow s N Z) * F Z ∂(productLaw f s N) := by
              conv_lhs => rw [heq]
        _ = (∫ Z : Config N, goodInd α T f χ flow s N Z * F Z ∂(productLaw f s N)) +
              (∫ Z : Config N, (1 - goodInd α T f χ flow s N Z) * F Z
                ∂(productLaw f s N)) := integral_add hIntGood hIntBad
    have hint := hIIntN i j hij
    have hIntTotalU : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|
        ∂(productLaw f s N)) volume 0 (signH row N) := hint.1
    have hIntGoodU : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        goodInd α T f χ flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N) := hint.2.1
    have hIntBadU : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        (1 - goodInd α T f χ flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N) := hint.2.2
    rw [intervalIntegral_congr_Icc hh0 hu_eq,
      intervalIntegral.integral_add hIntGoodU hIntBadU]
  have hsum_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|
            ∂(productLaw f s N)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - goodInd α T f χ flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) := by
    -- avoid diagonal via filter membership
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hijlt : i < j := (Finset.mem_filter.mp hj).2
    exact hterm i j (ne_of_lt hijlt)
  unfold transcostLHS transcostGoodPart transcostBadPart
  rw [hsum_eq]
  ring


/-- The transcendence-cost estimate `eq:transcost` in `O_*` form: the left
side is bounded by `transcostBound` with an arbitrary fixed `N^η` loss. -/
theorem eq_transcost_StarBound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0)
    (hIn : S11Input α T f χ row flow n s C0) :
    StarBound (fun N => transcostLHS α T f χ row flow n s N)
      (fun N => transcostBound row N) := by
  intro η hη
  obtain ⟨Cg, hCg0, hGood⟩ :=
    transcostGoodPart_starbound hbase hframe hχ hrow hα hd hs hC0 hIn η hη
  obtain ⟨Cb, hCb0, hBad⟩ := hIn.good_complement η hη
  refine ⟨Cg + Cb, add_nonneg hCg0 hCb0, ?_⟩
  filter_upwards [hGood, hBad, eventually_transcostLHS_eq hχ hrow hIn] with N hGN hBN hEq
  have hBN' : ‖transcostBadPart α T f χ row flow n s N‖ ≤
      Cb * (N : ℝ) ^ η * ‖transcostBound row N‖ := by
    simpa [transcostBadPart] using hBN
  calc ‖transcostLHS α T f χ row flow n s N‖
      = ‖transcostGoodPart α T f χ row flow n s N +
          transcostBadPart α T f χ row flow n s N‖ := by rw [hEq]
    _ ≤ ‖transcostGoodPart α T f χ row flow n s N‖ +
          ‖transcostBadPart α T f χ row flow n s N‖ := norm_add_le _ _
    _ ≤ Cg * (N : ℝ) ^ η * ‖transcostBound row N‖ +
          Cb * (N : ℝ) ^ η * ‖transcostBound row N‖ := add_le_add hGN hBN'
    _ = (Cg + Cb) * (N : ℝ) ^ η * ‖transcostBound row N‖ := by ring


/-! ## Scale arithmetic for `ll H` -/

lemma lengthScale_rpow_eq (p q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N) ^ q = lengthScale (p * q) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  rw [← Real.rpow_mul hN0]
  congr 1
  ring

lemma lengthScale_pow_eq (p : ℝ) (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N) ^ k = lengthScale ((k : ℝ) * p) N := by
  rw [← Real.rpow_natCast (lengthScale p N) k, lengthScale_rpow_eq p (k : ℝ) hN]
  congr 1
  ring

lemma lengthScale_neg_one_eq (N : ℕ) :
    lengthScale (-1) N = (N : ℝ) := by
  unfold lengthScale
  rw [neg_neg, Real.rpow_one]

lemma inv_natCast_eq_lengthScale_one (N : ℕ) :
    (N : ℝ)⁻¹ = lengthScale 1 N := by
  unfold lengthScale
  rw [Real.rpow_neg_one]

lemma signRstar_rpow_d_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signRstar row N ^ (row.d : ℝ) =
      lengthScale ((row.Rstar : ℝ) * (row.d : ℝ)) N := by
  unfold signRstar
  exact lengthScale_rpow_eq _ _ hN

lemma signH_rpow_d_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    (signH row N) ^ (row.d : ℝ) =
      lengthScale ((row.h : ℝ) * (row.d : ℝ)) N := by
  unfold signH
  exact lengthScale_rpow_eq _ _ hN

lemma signH_pow_eq (row : ScalesRow) (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (signH row N) ^ k = lengthScale ((k : ℝ) * (row.h : ℝ)) N := by
  unfold signH
  exact lengthScale_pow_eq _ k hN

lemma signm_sq_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signm row N ^ 2 = lengthScale (2 * (row.m : ℝ)) N := by
  unfold signm
  have h := lengthScale_pow_eq (row.m : ℝ) 2 hN
  simpa using h

lemma signB_rpow_one_add_d_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signB row N ^ (1 + (row.d : ℝ)) =
      lengthScale ((row.b : ℝ) * (1 + (row.d : ℝ))) N := by
  unfold signB
  exact lengthScale_rpow_eq _ _ hN

lemma signBPrime_rpow_one_add_d_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N ^ (1 + (row.d : ℝ)) =
      lengthScale ((row.bPrime : ℝ) * (1 + (row.d : ℝ))) N := by
  unfold signBPrime
  exact lengthScale_rpow_eq _ _ hN

lemma lengthScale_le_of_le {p q : ℝ} {N : ℕ} (hN : 1 ≤ N) (hpq : q ≤ p) :
    lengthScale p N ≤ lengthScale q N := by
  unfold lengthScale
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)


lemma inv_lengthScale_eq (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N)⁻¹ = lengthScale (-p) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  exact (Real.rpow_neg hN0 (-p)).symm


end RieszChaos.ProofsB.S11
