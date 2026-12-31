module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.RowUniformTiny
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowPairTiny
public import RieszChaos.ProofsB.TwoLaw.S11FieldsTinySupport
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.RowUniformTiny`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

theorem tiny_regular_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α)
    (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (goodTinyTermRow α T f χ row flow n s N i j u)
          (productLaw (lawN N) s N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ :=
    m2_predictionDelta_L1_uniform_gen hbase hα hα2
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j hij u hu
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hbase.toGPath hχ row hrow flow hs N
  have hΔi := hΔunif s hsprof N i hs
  have hΔj := hΔunif s hsprof N j hs
  have hsum_int : Integrable (fun Z : Config N =>
      (N : ℝ) ^ (-100 : ℝ) *
        (‖predictionDelta α f s N Z i‖ +
          ‖predictionDelta α f s N Z j‖)) (productLaw (lawN N) s N) :=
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
      (productLaw (lawN N) s N) :=
    (m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) hχ N i j u).aestronglyMeasurable
  have hDbdd : ∀ᵐ Z ∂(productLaw (lawN N) s N),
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
            ‖predictionDelta α f s N Z j‖))) (productLaw (lawN N) s N) := by
    have h := hsum_int.bdd_mul hDmeas hDbdd
    refine h.congr (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  have hprodrow : Integrable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        ((N : ℝ) ^ (-100 : ℝ) *
          (‖predictionDelta α f s N Z i‖ +
            ‖predictionDelta α f s N Z j‖))) (productLaw (lawN N) s N) := hprod
  have hfinal := goodIndRow_mul_integrable_gen (lawN := lawN) hgoodmeas hprodrow
  unfold goodTinyTermRow
  exact hfinal

theorem tiny_delta_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖(1 / (N : ℝ)) *
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              ∫ u in (0 : ℝ)..(signH row N),
                ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
                  ∂(productLaw (lawN N) s N)‖ ≤
          C * (N : ℝ) ^ η * ‖transcostBound row N‖ := by
  intro η hη
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ :=
    m2_predictionDelta_L1_uniform_gen hbase hα hα2
  let C : ℝ := 4 * CΔ
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), m2_transcostBound_ge_inv row hrow]
    with N hN hTB
  intro s hs
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hHnonneg : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hpow := m2_signA_rpow_le hrow hN
  obtain ⟨hc1le, hc2le⟩ := hpow
  have hΔall : ∀ k : Fin N,
      Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
          (productLaw (lawN N) s N) ∧
        (∫ Z : Config N, ‖predictionDelta α f s N Z k‖
            ∂(productLaw (lawN N) s N)) ≤ CΔ :=
    fun k => hΔunif s hsprof N k hs
  let Bpair : ℝ := signH row N *
    ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
        (signA row N) ^ (-2 + (row.d : ℝ))) *
      (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ))
  have hpair : ∀ (i j : Fin N), i < j →
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
          ∂(productLaw (lawN N) s N)) ≤ Bpair := by
    intro i j hij
    exact pair_tiny_bound_row_gen hbase hχ hrow hα hα2 hs N hN i j CΔ hCΔ0 hΔall
  let S : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
        ∂(productLaw (lawN N) s N)
  have hpairSum : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
            ∂(productLaw (lawN N) s N)) ≤ (N : ℝ) * Bpair := by
    intro i
    calc (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
              ∂(productLaw (lawN N) s N))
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
            ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
              ∂(productLaw (lawN N) s N))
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
      unfold goodTinyTermRow
      exact mul_nonneg (goodIndRow_mem_Icc Z).1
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
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  ((N : ℝ) ^ (-100 : ℝ) *
                    (‖predictionDelta α f s N Z i‖ +
                      ‖predictionDelta α f s N Z j‖)))
              ∂(productLaw (lawN N) s N) := by
    rfl
  have hval : (1 / (N : ℝ)) *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N, goodTinyTermRow α T f χ row flow n s N i j u Z
            ∂(productLaw (lawN N) s N) = (1 / (N : ℝ)) * S := rfl
  rw [hval, Real.norm_eq_abs, abs_of_nonneg hSeq_nonneg,
    Real.norm_eq_abs, abs_of_nonneg hTB0]
  exact hFinal0

end RieszChaos.ProofsB.S11RowMigrate
