module

public import RieszChaos.ProofsB.S11.Fields.TinyBounds

/-!
# m2: the `tiny_regular` and `tiny_delta` fields of `S11Input`

Unconditional proofs of two remaining S11 fields, using only the
hypotheses of the frozen `eq:transcost` statement.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## `tiny_regular` -/

theorem m2_tiny_regular_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd : (row.d : ℝ) ≤ 2 - α) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta α f s N Z i‖ +
                  ‖predictionDelta α f s N Z j‖))))
          (productLaw f s N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ :=
    m2_predictionDelta_L1_uniform hbase hα hα2
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro i j hij u hu
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hΔi := hΔunif s hsprof N i hs
  have hΔj := hΔunif s hsprof N j hs
  have hsum_int : Integrable (fun Z : Config N =>
      (N : ℝ) ^ (-100 : ℝ) *
        (‖predictionDelta α f s N Z i‖ +
          ‖predictionDelta α f s N Z j‖)) (productLaw f s N) :=
    (hΔi.1.add hΔj.1).const_mul _
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  let M : ℝ := u * c1 + c2
  have hc10 : 0 ≤ c1 := by
    dsimp [c1]
    exact (Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _).le
  have hc20 : 0 ≤ c2 := by
    dsimp [c2]
    exact (Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _).le
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (mul_nonneg hu.1 hc10) hc20
  have hDmeas : AEStronglyMeasurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z))
      (productLaw f s N) :=
    (m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j u).aestronglyMeasurable
  have hDbdd : ∀ᵐ Z ∂(productLaw f s N),
      ‖derivFactor row N u (predRelPos χ row flow n s N i j u Z)‖ ≤ M := by
    filter_upwards with Z
    have hnn : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
      derivFactor_nonneg (row := row) hN hu.1 _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp [M, c1, c2]
    exact m2_derivFactor_le hrow hN hu.1 _
  have hprod : Integrable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        ((N : ℝ) ^ (-100 : ℝ) *
          (‖predictionDelta α f s N Z i‖ +
            ‖predictionDelta α f s N Z j‖))) (productLaw f s N) := by
    have h := hsum_int.bdd_mul hDmeas hDbdd
    refine h.congr (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  exact m2_goodInd_mul_integrable hgoodmeas hprod

/-! ## Lower bound on `transcostBound` -/

lemma m2_lengthScale_le_of_le {p q : ℝ} {N : ℕ} (hN : 1 ≤ N) (hpq : q ≤ p) :
    lengthScale p N ≤ lengthScale q N := by
  unfold lengthScale
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma m2_transcostBound_rest_nonneg (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) +
      (N : ℝ) * signH row N ^ 2 *
        (signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
          signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
  have h1 : 0 ≤ (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) := by
    have hm : 0 ≤ signm row N := (signm_pos row hN).le
    have hb : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    positivity
  have h2 : 0 ≤ (N : ℝ) * signH row N ^ 2 *
      (signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
        signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have hbr : 0 ≤ signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
        signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
      have hs1 : 0 ≤ signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) :=
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (signBPrime_pos' row hN).le _)
      have hs2 : 0 ≤ signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (signB_pos' row hN).le _)
      have hs3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
      linarith
    positivity
  linarith

lemma m2_transcostBound_ge_inv (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ ≤ transcostBound row N := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrest := m2_transcostBound_rest_nonneg row hrow hN
  have hRd0 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg (lengthScale_pos (row.Rstar : ℝ) hN).le _
  have hHd0 : 0 ≤ signH row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg (signH_pos'' row hN).le _
  have hfirst : 0 ≤ signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) :=
    mul_nonneg hRd0 hHd0
  have hsecond : 0 ≤ signRstar row N ^ (row.d : ℝ) *
      ((N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) +
        (N : ℝ) * signH row N ^ 2 *
          (signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) :=
    mul_nonneg hRd0 hrest
  have hsplit : transcostBound row N =
      signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) +
        signRstar row N ^ (row.d : ℝ) *
          ((N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ) * signH row N ^ 2 *
              (signH row N ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
                signH row N ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) := by
    unfold transcostBound
    ring
  have hge_first : signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) ≤
      transcostBound row N := by
    rw [hsplit]
    linarith
  have hRd_eq : signRstar row N ^ (row.d : ℝ) =
      lengthScale ((row.Rstar : ℝ) * (row.d : ℝ)) N := by
    unfold signRstar lengthScale
    have hN0 : 0 ≤ (N : ℝ) := hNpos.le
    rw [← Real.rpow_mul hN0]
    congr 1
    ring
  have hHd_eq : signH row N ^ (row.d : ℝ) =
      lengthScale ((row.h : ℝ) * (row.d : ℝ)) N := by
    unfold signH lengthScale
    have hN0 : 0 ≤ (N : ℝ) := hNpos.le
    rw [← Real.rpow_mul hN0]
    congr 1
    ring
  have hprod_eq : signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) =
      lengthScale ((row.Rstar : ℝ) * (row.d : ℝ) +
        (row.h : ℝ) * (row.d : ℝ)) N := by
    rw [hRd_eq, hHd_eq]
    exact lengthScale_mul _ _ hN
  have hexp_le : (row.Rstar : ℝ) * (row.d : ℝ) + (row.h : ℝ) * (row.d : ℝ) ≤ 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlen_le : lengthScale (1 : ℝ) N ≤
      lengthScale ((row.Rstar : ℝ) * (row.d : ℝ) +
        (row.h : ℝ) * (row.d : ℝ)) N :=
    m2_lengthScale_le_of_le hN hexp_le
  have hlen_one : lengthScale (1 : ℝ) N = (N : ℝ)⁻¹ := by
    unfold lengthScale
    rw [Real.rpow_neg_one]
  calc (N : ℝ)⁻¹ = lengthScale (1 : ℝ) N := hlen_one.symm
    _ ≤ lengthScale ((row.Rstar : ℝ) * (row.d : ℝ) +
        (row.h : ℝ) * (row.d : ℝ)) N := hlen_le
    _ = signRstar row N ^ (row.d : ℝ) * signH row N ^ (row.d : ℝ) := hprod_eq.symm
    _ ≤ transcostBound row N := hge_first

/-! ## `tiny_delta` -/

lemma m2_four_mul_rpow_le_inv {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * (N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcombine : (N : ℝ) * (N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ) =
      (N : ℝ) ^ (-96 : ℝ) := by
    have hconv : (N : ℝ) * (N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-100 : ℝ) := by
      have h1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
      have h3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by
        exact_mod_cast (Real.rpow_natCast (N : ℝ) 3)
      rw [h1, h3]
    have hpow : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-100 : ℝ) =
        (N : ℝ) ^ (-96 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    exact hconv.trans hpow
  rw [hcombine]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

theorem m2_tiny_delta_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    StarBound
      (fun N : ℕ =>
        (1 / (N : ℝ)) *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ∫ u in (0 : ℝ)..(signH row N),
              ∫ Z : Config N,
                goodInd α T f χ flow s N Z *
                  (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                    ((N : ℝ) ^ (-100 : ℝ) *
                      (‖predictionDelta α f s N Z i‖ +
                        ‖predictionDelta α f s N Z j‖)))
                ∂(productLaw f s N))
      (fun N : ℕ => transcostBound row N) := by
  intro η hη
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ :=
    m2_predictionDelta_L1_uniform hbase hα hα2
  let C : ℝ := 4 * CΔ
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), m2_transcostBound_ge_inv row hrow]
    with N hN hTB
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hpow := m2_signA_rpow_le hrow hN
  obtain ⟨hc1le, hc2le⟩ := hpow
  have hΔall : ∀ k : Fin N,
      Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
          (productLaw f s N) ∧
        (∫ Z : Config N, ‖predictionDelta α f s N Z k‖
            ∂(productLaw f s N)) ≤ CΔ :=
    fun k => hΔunif s hsprof N k hs
  let Bpair : ℝ := signH row N *
    ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
        (signA row N) ^ (-2 + (row.d : ℝ))) *
      (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ))
  have hpair : ∀ (i j : Fin N), i < j →
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N)) ≤ Bpair := by
    intro i j hij
    exact m2_pair_tiny_bound hbase hχ hrow hα hα2 hs N hN i j CΔ hCΔ0 hΔall
  let S : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)
  have hpairSum : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
            ∂(productLaw f s N)) ≤ (N : ℝ) * Bpair := by
    intro i
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
              ∂(productLaw f s N))
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Bpair := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hij : i < j := (Finset.mem_filter.mp hj).2
          exact hpair i j hij
      _ = ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) * Bpair := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Bpair := by
          refine mul_le_mul_of_nonneg_right ?_ (by
            have hBpair0 : 0 ≤ Bpair := by
              dsimp [Bpair]
              have hc10 : 0 ≤ (signA row N) ^ (-3 + (row.d : ℝ)) := by
                exact (Real.rpow_pos_of_pos
                  (lengthScale_pos (row.a : ℝ) hN) _).le
              have hc20 : 0 ≤ (signA row N) ^ (-2 + (row.d : ℝ)) := by
                exact (Real.rpow_pos_of_pos
                  (lengthScale_pos (row.a : ℝ) hN) _).le
              have hsum0 : 0 ≤ signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
                  (signA row N) ^ (-2 + (row.d : ℝ)) :=
                add_nonneg (mul_nonneg hHnonneg hc10) hc20
              have hN1000 : 0 ≤ (N : ℝ) ^ (-100 : ℝ) :=
                Real.rpow_nonneg hNpos.le _
              exact mul_nonneg hHnonneg (mul_nonneg (mul_nonneg hsum0 hN1000)
                (by linarith))
            exact hBpair0)
          have hcard : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
              (N : ℝ) := by
            have h := Finset.card_filter_le (Finset.univ : Finset (Fin N))
              (fun j : Fin N => i < j)
            have h' : (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N := by
              simpa using h
            exact_mod_cast h'
          exact hcard
  have hS_le : S ≤ (N : ℝ)^2 * Bpair := by
    dsimp [S]
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
              ∂(productLaw f s N))
        ≤ ∑ _i : Fin N, ((N : ℝ) * Bpair) :=
          Finset.sum_le_sum fun i _ => hpairSum i
      _ = ((Finset.univ : Finset (Fin N)).card : ℝ) * ((N : ℝ) * Bpair) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ)^2 * Bpair := by
          rw [Finset.card_univ, Fintype.card_fin]
          ring
  have hc10 : 0 ≤ (signA row N) ^ (-3 + (row.d : ℝ)) := by
    exact (Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _).le
  have hc20 : 0 ≤ (signA row N) ^ (-2 + (row.d : ℝ)) := by
    exact (Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _).le
  have hbc0 : 0 ≤ signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
      (signA row N) ^ (-2 + (row.d : ℝ)) :=
    add_nonneg (mul_nonneg hHnonneg hc10) hc20
  have hN2le3 : (N : ℝ)^2 ≤ (N : ℝ)^3 := by
    calc (N : ℝ)^2 = (N : ℝ)^2 * 1 := by ring
      _ ≤ (N : ℝ)^2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN1 (sq_nonneg _)
      _ = (N : ℝ)^3 := by ring
  have hbc_le : signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
      (signA row N) ^ (-2 + (row.d : ℝ)) ≤ 2 * (N : ℝ)^3 := by
    have h1 : signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ)^3 := by
      calc signH row N * (signA row N) ^ (-3 + (row.d : ℝ))
          ≤ 1 * (signA row N) ^ (-3 + (row.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hHle hc10
        _ = (signA row N) ^ (-3 + (row.d : ℝ)) := one_mul _
        _ ≤ (N : ℝ)^3 := hc1le
    have h2 : (signA row N) ^ (-2 + (row.d : ℝ)) ≤ (N : ℝ)^3 :=
      le_trans hc2le hN2le3
    linarith
  let E : ℝ := (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (by linarith)
  have hBpair_le : Bpair ≤ 4 * CΔ * ((N : ℝ)^3 * (N : ℝ) ^ (-100 : ℝ)) := by
    dsimp [Bpair]
    have hstep : (signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
        (signA row N) ^ (-2 + (row.d : ℝ))) * E ≤ (2 * (N : ℝ)^3) * E :=
      mul_le_mul_of_nonneg_right hbc_le hE0
    calc signH row N *
          ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
              (signA row N) ^ (-2 + (row.d : ℝ))) *
            (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ))
        = signH row N *
            ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
              (signA row N) ^ (-2 + (row.d : ℝ))) * E) := by dsimp [E]; ring
      _ ≤ 1 * ((2 * (N : ℝ)^3) * E) := by
          exact mul_le_mul hHle hstep (mul_nonneg hbc0 hE0) (by norm_num)
      _ = 4 * CΔ * ((N : ℝ)^3 * (N : ℝ) ^ (-100 : ℝ)) := by
          dsimp [E]; ring
  have hSeq_le1 : (1 / (N : ℝ)) * S ≤ (N : ℝ) * Bpair := by
    have h := mul_le_mul_of_nonneg_left hS_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    calc (1 / (N : ℝ)) * S
        ≤ (1 / (N : ℝ)) * ((N : ℝ)^2 * Bpair) := h
      _ = (N : ℝ) * Bpair := by field_simp [hNpos.ne']
  have hSeq_le2 : (N : ℝ) * Bpair ≤ 4 * CΔ * (N : ℝ)⁻¹ := by
    have hNnn : 0 ≤ (N : ℝ) := hNpos.le
    have hfour := m2_four_mul_rpow_le_inv hN
    have hfour' : (N : ℝ) * (N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ) ≤ (N : ℝ)⁻¹ := by
      simpa [Real.rpow_neg_one] using hfour
    calc (N : ℝ) * Bpair
        ≤ (N : ℝ) * (4 * CΔ * ((N : ℝ)^3 * (N : ℝ)^(-100 : ℝ))) :=
          mul_le_mul_of_nonneg_left hBpair_le hNnn
      _ = 4 * CΔ * ((N : ℝ) * ((N : ℝ)^3 * (N : ℝ)^(-100 : ℝ))) := by ring
      _ = 4 * CΔ * ((N : ℝ) * (N : ℝ)^3 * (N : ℝ)^(-100 : ℝ)) := by ring
      _ ≤ 4 * CΔ * (N : ℝ)⁻¹ := by
          exact mul_le_mul_of_nonneg_left hfour' (by positivity)
  have hSeq_nonneg : 0 ≤ (1 / (N : ℝ)) * S := by
    have hSum_nonneg : 0 ≤ S := by
      dsimp [S]
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      refine intervalIntegral.integral_nonneg hHnonneg fun u hu => ?_
      refine integral_nonneg fun Z => ?_
      unfold goodTinyTerm
      exact mul_nonneg (m2_goodInd_mem_Icc Z).1
        (mul_nonneg (derivFactor_nonneg (row := row) hN hu.1 _)
          (mul_nonneg (Real.rpow_nonneg hNpos.le _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    exact mul_nonneg (by positivity) hSum_nonneg
  have hTB0 : 0 ≤ transcostBound row N :=
    le_trans (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹) hTB
  have hNeta_ge1 : 1 ≤ (N : ℝ)^η := Real.one_le_rpow hN1 hη.le
  have hTB_le_pow : (N : ℝ)⁻¹ ≤ (N : ℝ)^η * transcostBound row N := by
    calc (N : ℝ)⁻¹ ≤ transcostBound row N := hTB
      _ = 1 * transcostBound row N := (one_mul _).symm
      _ ≤ (N : ℝ)^η * transcostBound row N :=
          mul_le_mul_of_nonneg_right hNeta_ge1 hTB0
  have hFinal0 : (1 / (N : ℝ)) * S ≤ C * (N : ℝ)^η * transcostBound row N := by
    calc (1 / (N : ℝ)) * S
        ≤ (N : ℝ) * Bpair := hSeq_le1
      _ ≤ 4 * CΔ * (N : ℝ)⁻¹ := hSeq_le2
      _ = C * (N : ℝ)⁻¹ := by dsimp [C]
      _ ≤ C * ((N : ℝ)^η * transcostBound row N) := by
          exact mul_le_mul_of_nonneg_left hTB_le_pow hC0
      _ = C * (N : ℝ)^η * transcostBound row N := by ring
  have hSeq_eq : (1 / (N : ℝ)) * S =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              goodInd α T f χ flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  ((N : ℝ) ^ (-100 : ℝ) *
                    (‖predictionDelta α f s N Z i‖ +
                      ‖predictionDelta α f s N Z j‖)))
              ∂(productLaw f s N) := by
    rfl
  rw [← hSeq_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg hSeq_nonneg,
    Real.norm_eq_abs, abs_of_nonneg hTB0]
  exact hFinal0

end RieszChaos.ProofsB.S11
