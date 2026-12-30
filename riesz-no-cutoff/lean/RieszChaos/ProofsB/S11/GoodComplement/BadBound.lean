module

public import RieszChaos.ProofsB.S11.GoodComplement.BadBoundCore
public import RieszChaos.ProofsB.S11.GoodComplement.CrudeMain
public import RieszChaos.ProofsB.S11Aux
public import RieszChaos.ProofsB.S11TermsBase
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S10.R1.R1Bad

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S5Additive

/-! ## Elementary arithmetic helpers -/

theorem transcostBadPart_poly_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      transcostBadPart α T f χ row flow n s N ≤ C * (N : ℝ) ^ K := by
  obtain ⟨C0, K0, hC0, hCrudeEv⟩ :=
    eventually_predictionLT_crude_poly (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) hbase hχ hα hrow hd hs n
  have hα2 : α ≤ 2 := alpha_le_two_of_row_d_le hrow hd
  obtain ⟨M, P, hM0, hMom⟩ :=
    exists_productLaw_crudeH_rpow43_le (f := f) hbase hα hα2
  refine ⟨C0 * M, K0 + 1 + P, mul_nonneg hC0 hM0, ?_⟩
  filter_upwards [hCrudeEv, eventually_ge_atTop 2] with N hCrudeN hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hN0 : 0 ≤ (N : ℝ) := hNpos.le
  let μ := productLaw f s N
  obtain ⟨hL43, hCrudeInt⟩ := hMom s hs N hN1
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase (profileTimeInterval_subset hs)
  have hprob0 : IsProbabilityMeasure (productLaw f s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  have hpow_meas : Measurable (fun Z : Config N => (crudeH α Z) ^ (4 / 3 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).measurable.comp measurable_crudeH
  have hpow_int : Integrable (fun Z : Config N => (crudeH α Z) ^ (4 / 3 : ℝ)) μ := by
    refine ⟨hpow_meas.aestronglyMeasurable, ?_⟩
    have hL43μ : ∫⁻ Z : Config N,
        ENNReal.ofReal ((crudeH α Z) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal (M * (N : ℝ) ^ P) := by
      simpa [μ] using hL43
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun Z => Real.rpow_nonneg (crudeH_nonneg α Z) _)]
    exact lt_of_le_of_lt hL43μ ENNReal.ofReal_lt_top
  have hIntPow : ∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ ≤
      M * (N : ℝ) ^ P :=
    RieszChaos.ProofsB.S10.M1.integral_rpow_le_of_lintegral
      (f := fun Z : Config N => crudeH α Z) (μ := μ) (p := (4 / 3 : ℝ))
      (C := M * (N : ℝ) ^ P) (by norm_num) measurable_crudeH
      (fun Z => crudeH_nonneg α Z)
      (mul_nonneg hM0 (Real.rpow_nonneg hN0 _))
      (by simpa [μ] using hL43)
  have hle_pow : ∀ Z : Config N, crudeH α Z ≤ (crudeH α Z) ^ (4 / 3 : ℝ) := by
    intro Z
    have h1 : 1 ≤ crudeH α Z := by
      dsimp [crudeH]
      have hnn : 0 ≤ ∑ k : Fin N,
          (‖velocity (Z k)‖ + ‖newtonAccel α N Z k‖) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
    have h := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
    simpa [Real.rpow_one] using h
  have hIntCrude : ∫ Z : Config N, crudeH α Z ∂μ ≤ M * (N : ℝ) ^ P := by
    calc ∫ Z : Config N, crudeH α Z ∂μ
        ≤ ∫ Z : Config N, (crudeH α Z) ^ (4 / 3 : ℝ) ∂μ :=
          integral_mono hCrudeInt hpow_int hle_pow
      _ ≤ M * (N : ℝ) ^ P := hIntPow
  let bad : Set (Config N) := {Z | ¬ PredictionGood 1 α T f χ flow s N Z}
  let Ibad : ℝ := ∫ Z in bad, crudeH α Z ∂μ
  have hIbad0 : 0 ≤ Ibad := integral_nonneg fun Z => crudeH_nonneg α Z
  have hIbad_le : Ibad ≤ M * (N : ℝ) ^ P := by
    have hset : Ibad ≤ ∫ Z : Config N, crudeH α Z ∂μ := by
      simpa [Ibad, bad] using setIntegral_le_integral (μ := μ)
        (f := fun Z : Config N => crudeH α Z) hCrudeInt
        (Eventually.of_forall fun Z => crudeH_nonneg α Z)
    exact le_trans hset hIntCrude
  let X : ℝ := C0 * (N : ℝ) ^ K0 * (M * (N : ℝ) ^ P)
  have hcoeff0 : 0 ≤ C0 * (N : ℝ) ^ K0 :=
    mul_nonneg hC0 (Real.rpow_nonneg hN0 _)
  have hX0 : 0 ≤ X := mul_nonneg hcoeff0
    (mul_nonneg hM0 (Real.rpow_nonneg hN0 _))
  let pairInt : Fin N → Fin N → ℝ := fun i j =>
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        (1 - goodInd α T f χ flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)
  have hpairInt_nonneg : ∀ i j : Fin N, 0 ≤ pairInt i j := by
    intro i j
    refine intervalIntegral.integral_nonneg (signH_pos'' row hN1).le fun u hu => ?_
    refine integral_nonneg fun Z => ?_
    have hgI := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN1 hu.1 i j Z
    have hleft : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgI.1]
    exact mul_nonneg hleft (mul_nonneg hcut.1 (abs_nonneg _))
  have hpair_le_X : ∀ i j : Fin N, i ≠ j → pairInt i j ≤ X := by
    intro i j hij
    have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) ≤ X := by
      intro u hu
      have hb := bad_inner_integral_le (f := f) (s := s) (N := N)
        hbase hα hχ hrow (hs := hs) hN1 i j hij hu hC0
        (hCrudeN i j hij u hu) hCrudeInt
      calc (∫ Z : Config N,
            (1 - goodInd α T f χ flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N))
          ≤ C0 * (N : ℝ) ^ K0 * Ibad := by simpa [Ibad, bad, μ] using hb
        _ ≤ C0 * (N : ℝ) ^ K0 * (M * (N : ℝ) ^ P) :=
            mul_le_mul_of_nonneg_left hIbad_le hcoeff0
        _ = X := rfl
    have hint := intervalIntegral_le_of_pointwise_le_Ioo
      (a := (0 : ℝ)) (b := signH row N) (signH_pos'' row hN1).le
      hinner (fun _ _ => hX0) intervalIntegrable_const
    have hconstle : (∫ _u in (0 : ℝ)..(signH row N), X) ≤ X := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      calc signH row N * X ≤ 1 * X :=
            mul_le_mul_of_nonneg_right (signH_le_one'' row hrow hN1) hX0
        _ = X := one_mul X
    exact le_trans hint hconstle
  have hfilter_le : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j ≤
        (N : ℝ) * X := by
    intro i
    have hleX : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact hpair_le_X i j (ne_of_lt (Finset.mem_filter.mp hj).2)
    have hcardle : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
        (N : ℝ) := by
      have h1 := Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => i < j))
      have h2 : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
          ((Finset.univ : Finset (Fin N)).card : ℝ) := by exact_mod_cast h1
      simpa using h2
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X := hleX
      _ = ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) * X := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * X := mul_le_mul_of_nonneg_right hcardle hX0
  have hsum_le : (∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * ((N : ℝ) * X) := by
    calc (∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j)
        ≤ ∑ _i : Fin N, (N : ℝ) * X :=
          Finset.sum_le_sum fun i _ => hfilter_le i
      _ = (N : ℝ) * ((N : ℝ) * X) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hBad_le_NX : transcostBadPart α T f χ row flow n s N ≤ (N : ℝ) * X := by
    unfold transcostBadPart
    change (1 / (N : ℝ)) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * X
    calc (1 / (N : ℝ)) *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j)
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) * X)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) * X := by field_simp [hNpos.ne']
  have hpow_eq : (N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ P =
      (N : ℝ) ^ (K0 + 1 + P) := by
    calc (N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ P
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ P := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 + K0) * (N : ℝ) ^ P := by rw [← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ ((1 + K0) + P) := by rw [← Real.rpow_add hNpos]
      _ = (N : ℝ) ^ (K0 + 1 + P) := by congr 1; ring
  calc transcostBadPart α T f χ row flow n s N
      ≤ (N : ℝ) * X := hBad_le_NX
    _ = (N : ℝ) * (C0 * (N : ℝ) ^ K0 * (M * (N : ℝ) ^ P)) := rfl
    _ = (C0 * M) * ((N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ P) := by ring
    _ = (C0 * M) * (N : ℝ) ^ (K0 + 1 + P) := by rw [hpow_eq]

theorem transcostBadPart_starBound_of_badProb
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hBadProb : ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
        (N : ℝ) ^ (-D)) :
    StarBound
      (fun N : ℕ => transcostBadPart α T f χ row flow n s N)
      (fun N : ℕ => transcostBound row N) := by
  obtain ⟨C0, K, hC0, hCrudeEv⟩ :=
    eventually_predictionLT_crude_poly (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) hbase hχ hα hrow hd hs n
  have hα2 : α ≤ 2 := alpha_le_two_of_row_d_le hrow hd
  obtain ⟨M, P, hM0, hMom⟩ :=
    exists_productLaw_crudeH_rpow43_le (f := f) hbase hα hα2
  intro η hη
  let Cst : ℝ := C0 * M ^ (3 / 4 : ℝ)
  have hCst0 : 0 ≤ Cst :=
    mul_nonneg hC0 (Real.rpow_nonneg hM0 _)
  refine ⟨Cst, hCst0, ?_⟩
  let D : ℝ := 3 * P + 4 * (3 + K - η)
  filter_upwards [hCrudeEv, hBadProb D, eventually_ge_atTop 2] with N hCrudeN hBadN hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hN0 : 0 ≤ (N : ℝ) := hNpos.le
  let μ := productLaw f s N
  let bad : Set (Config N) := {Z | ¬ PredictionGood 1 α T f χ flow s N Z}
  obtain ⟨hL43, hCrudeInt⟩ := hMom s hs N hN1
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase (profileTimeInterval_subset hs)
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob0 : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  have hprob : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  haveI : IsProbabilityMeasure μ := hprob
  have hgoodmeasN : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hbadmeasN : MeasurableSet bad := hgoodmeasN.compl
  have hL43μ : ∫⁻ Z : Config N,
      ENNReal.ofReal ((crudeH α Z) ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (M * (N : ℝ) ^ P) := by
    simpa [μ] using hL43
  have hBadNμ : μ.real bad ≤ (N : ℝ) ^ (-D) := by
    simpa [μ, bad] using hBadN
  have hCnonneg : 0 ≤ M * (N : ℝ) ^ P :=
    mul_nonneg hM0 (Real.rpow_nonneg hN0 _)
  have hMpnonneg : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hN0 _
  have hIbad_holder : ∫ Z in bad, crudeH α Z ∂μ ≤
      (M * (N : ℝ) ^ P) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (-D)) ^ (1 / 4 : ℝ) :=
    integral_bad_crudeH_le (μ := μ) (B := bad) hbadmeasN measurable_crudeH
      (crudeH_nonneg α) hCnonneg hMpnonneg hL43μ hBadNμ
  have hIbad_bound : ∫ Z in bad, crudeH α Z ∂μ ≤
      M ^ (3 / 4 : ℝ) * (N : ℝ) ^ ((3 * P - D) / 4) := by
    refine le_trans hIbad_holder ?_
    exact le_of_eq (holder_pow_eq (M := M) (N := (N : ℝ)) (P := P) (D := D)
      hM0 hNpos)
  let Ibad : ℝ := ∫ Z in bad, crudeH α Z ∂μ
  have hIbad0 : 0 ≤ Ibad := integral_nonneg fun Z => crudeH_nonneg α Z
  let X : ℝ := C0 * (N : ℝ) ^ K * Ibad
  have hcoeff0 : 0 ≤ C0 * (N : ℝ) ^ K :=
    mul_nonneg hC0 (Real.rpow_nonneg hN0 _)
  have hX0 : 0 ≤ X := mul_nonneg hcoeff0 hIbad0
  let pairInt : Fin N → Fin N → ℝ := fun i j =>
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        (1 - goodInd α T f χ flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)
  have hpairInt_nonneg : ∀ i j : Fin N, 0 ≤ pairInt i j := by
    intro i j
    refine intervalIntegral.integral_nonneg (signH_pos'' row hN1).le fun u hu => ?_
    refine integral_nonneg fun Z => ?_
    have hgI := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_mem_Icc (χ := χ) hχ row hN1 hu.1 i j Z
    have hleft : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgI.1]
    exact mul_nonneg hleft (mul_nonneg hcut.1 (abs_nonneg _))
  have hpair_le_X : ∀ i j : Fin N, i ≠ j → pairInt i j ≤ X := by
    intro i j hij
    have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) ≤ X := by
      intro u hu
      have hb := bad_inner_integral_le (f := f) (s := s) (N := N)
        hbase hα hχ hrow (hs := hs) hN1 i j hij hu hC0
        (hCrudeN i j hij u hu) hCrudeInt
      simpa [X, Ibad, μ, bad] using hb
    have hint := intervalIntegral_le_of_pointwise_le_Ioo
      (a := (0 : ℝ)) (b := signH row N) (signH_pos'' row hN1).le
      hinner (fun _ _ => hX0) intervalIntegrable_const
    have hconstle : (∫ _u in (0 : ℝ)..(signH row N), X) ≤ X := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      calc signH row N * X ≤ 1 * X :=
            mul_le_mul_of_nonneg_right (signH_le_one'' row hrow hN1) hX0
        _ = X := one_mul X
    exact le_trans hint hconstle
  have hfilter_le : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j ≤
        (N : ℝ) * X := by
    intro i
    have hleX : ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact hpair_le_X i j (ne_of_lt (Finset.mem_filter.mp hj).2)
    have hcardle : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
        (N : ℝ) := by
      have h1 := Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => i < j))
      have h2 : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
          ((Finset.univ : Finset (Fin N)).card : ℝ) := by exact_mod_cast h1
      simpa using h2
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), X := hleX
      _ = ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) * X := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * X := mul_le_mul_of_nonneg_right hcardle hX0
  have hsum_le : (∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * ((N : ℝ) * X) := by
    calc (∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j)
        ≤ ∑ _i : Fin N, (N : ℝ) * X :=
          Finset.sum_le_sum fun i _ => hfilter_le i
      _ = (N : ℝ) * ((N : ℝ) * X) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hBad_le_NX : transcostBadPart α T f χ row flow n s N ≤ (N : ℝ) * X := by
    unfold transcostBadPart
    change (1 / (N : ℝ)) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * X
    calc (1 / (N : ℝ)) *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j)
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) * X)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) * X := by
          field_simp [hNpos.ne']
  have hIbad_sub : Ibad ≤ M ^ (3 / 4 : ℝ) * (N : ℝ) ^ ((3 * P - D) / 4) := by
    simpa [Ibad] using hIbad_bound
  have hBad_exp_le : transcostBadPart α T f χ row flow n s N ≤
      Cst * (N : ℝ) ^ (η - 2) := by
    have hstep1 : transcostBadPart α T f χ row flow n s N ≤
        (N : ℝ) * (C0 * (N : ℝ) ^ K * Ibad) := by
      simpa [X] using hBad_le_NX
    have hstep2 : (N : ℝ) * (C0 * (N : ℝ) ^ K * Ibad) ≤
        (N : ℝ) * (C0 * (N : ℝ) ^ K *
          (M ^ (3 / 4 : ℝ) * (N : ℝ) ^ ((3 * P - D) / 4))) := by
      refine mul_le_mul_of_nonneg_left ?_ hN0
      refine mul_le_mul_of_nonneg_left hIbad_sub hcoeff0
    have hpow_eq : (N : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ ((3 * P - D) / 4) =
        (N : ℝ) ^ (η - 2) := by
      calc (N : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ ((3 * P - D) / 4)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ K *
              (N : ℝ) ^ ((3 * P - D) / 4) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + K) * (N : ℝ) ^ ((3 * P - D) / 4) := by
            rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ ((1 + K) + (3 * P - D) / 4) := by
            rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (η - 2) := by
            congr 1
            dsimp [D]
            ring
    calc transcostBadPart α T f χ row flow n s N
        ≤ (N : ℝ) * (C0 * (N : ℝ) ^ K * Ibad) := hstep1
      _ ≤ (N : ℝ) * (C0 * (N : ℝ) ^ K *
            (M ^ (3 / 4 : ℝ) * (N : ℝ) ^ ((3 * P - D) / 4))) := hstep2
      _ = (C0 * M ^ (3 / 4 : ℝ)) *
            ((N : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ ((3 * P - D) / 4)) := by ring
      _ = (C0 * M ^ (3 / 4 : ℝ)) * (N : ℝ) ^ (η - 2) := by rw [hpow_eq]
      _ = Cst * (N : ℝ) ^ (η - 2) := by rfl
  have hTB := transcostBound_ge_pow_neg row hrow (N := N) hN1
  have hTB0 : 0 ≤ transcostBound row N :=
    le_trans (Real.rpow_nonneg hN0 _) hTB
  have hnormTB : ‖transcostBound row N‖ = transcostBound row N := by
    rw [Real.norm_eq_abs, abs_of_nonneg hTB0]
  have htarget : Cst * (N : ℝ) ^ (η - 2) ≤
      Cst * (N : ℝ) ^ η * ‖transcostBound row N‖ := by
    rw [hnormTB]
    have hCη0 : 0 ≤ Cst * (N : ℝ) ^ η :=
      mul_nonneg hCst0 (Real.rpow_nonneg hN0 _)
    have hmul := mul_le_mul_of_nonneg_left hTB hCη0
    have heqpow : (N : ℝ) ^ η * (N : ℝ) ^ (-2 : ℝ) = (N : ℝ) ^ (η - 2) := by
      rw [← Real.rpow_add hNpos]
      congr 1
    calc Cst * (N : ℝ) ^ (η - 2)
        = Cst * ((N : ℝ) ^ η * (N : ℝ) ^ (-2 : ℝ)) := by rw [heqpow]
      _ = (Cst * (N : ℝ) ^ η) * (N : ℝ) ^ (-2 : ℝ) := by ring
      _ ≤ (Cst * (N : ℝ) ^ η) * transcostBound row N := hmul
      _ = Cst * (N : ℝ) ^ η * transcostBound row N := by ring
  have hBadNonneg := transcostBadPart_nonneg (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) hχ hrow hN1
  have hnormBad : ‖transcostBadPart α T f χ row flow n s N‖ =
      transcostBadPart α T f χ row flow n s N := by
    rw [Real.norm_eq_abs, abs_of_nonneg hBadNonneg]
  rw [hnormBad]
  exact le_trans hBad_exp_le htarget

end RieszChaos.ProofsB.S11
