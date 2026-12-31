module

public import RieszChaos.ProofsB.CutBIII.TailDelta
public import RieszChaos.ProofsB.CutAssembly.CutTransportDefs
public import RieszChaos.ProofsB.S11.Fields.TinyBounds
public import RieszChaos.ProofsB.S11.GoodComplement.BadBoundCore

/-!
# The `N^{-100}|Δ|` tail bound `m5_tail_bound`

The tiny part of `cut_transcost` is bounded pointwise in `u` and `Z` using
the truncated-kernel derivative bound `derivFactor ≤ 2 N^3`, the one-row
indicator bound and a uniform first moment of `predictionDelta` under the
general law `D.F`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.CutAssembly

lemma integral_le_of_pointwise_le_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x)
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]
    exact integral_nonneg hg0

lemma intervalIntegral_le_of_pointwise_le_of_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfg : ∀ u ∈ Set.Icc a b, f u ≤ g u)
    (hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0

set_option maxHeartbeats 600000 in
theorem cutTinyPart_le_neg96 (D : CutTrial) (n : ℕ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cutTinyPart D n s N ≤ C0 * (N : ℝ) ^ (-96 : ℝ) := by
  have hDecay : CutLawDecay D.T D.F := cutLawDecay_of_cutTrial D
  obtain ⟨CΔ, hCΔ0, hΔ⟩ := predictionDelta_integral_bound D hDecay
  let C0 : ℝ := 4 * CΔ
  have hC00 : 0 ≤ C0 := by dsimp [C0]; positivity
  refine ⟨C0, hC00, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  intro s hs
  have hsP : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    hDecay.probability N hN1 s hs
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  let μ := productLaw (D.F N) s N
  let hH : ℝ := signH D.row N
  have hH0 : 0 ≤ hH := (signH_pos'' D.row hN1).le
  have hHle1 : hH ≤ 1 := signH_le_one'' D.row D.hrow hN1
  let Mderiv : ℝ := 2 * (N : ℝ) ^ 3
  have hMderiv0 : 0 ≤ Mderiv := by dsimp [Mderiv]; positivity
  have hN1000 : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hderiv_bound : ∀ u ∈ Set.Icc (0 : ℝ) hH, ∀ Y : Pos,
      derivFactor D.row N u Y ≤ Mderiv := by
    intro u hu Y
    have h1 := RieszChaos.ProofsB.S11.m2_derivFactor_le (row := D.row) D.hrow hN1 hu.1 Y
    have h2 := RieszChaos.ProofsB.S11.m2_signA_rpow_le (row := D.row) D.hrow hN1
    let c1 : ℝ := (signA D.row N) ^ (-3 + (D.row.d : ℝ))
    let c2 : ℝ := (signA D.row N) ^ (-2 + (D.row.d : ℝ))
    have hc10 : 0 ≤ c1 := Real.rpow_nonneg (lengthScale_pos (D.row.a : ℝ) hN1).le _
    have hc20 : 0 ≤ c2 := Real.rpow_nonneg (lengthScale_pos (D.row.a : ℝ) hN1).le _
    have hmul : u * c1 ≤ c1 := by
      have h := mul_le_mul_of_nonneg_right (le_trans hu.2 hHle1) hc10
      simpa using h
    have hN2le3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      have h := pow_le_pow_right₀ hNge1 (by norm_num : 2 ≤ 3)
      simpa using h
    calc derivFactor D.row N u Y ≤ u * c1 + c2 := h1
      _ ≤ c1 + c2 := by linarith
      _ ≤ (N : ℝ) ^ 3 + (N : ℝ) ^ 2 := by
          have hc1le : c1 ≤ (N : ℝ) ^ 3 := h2.1
          have hc2le : c2 ≤ (N : ℝ) ^ 2 := h2.2
          linarith
      _ ≤ (N : ℝ) ^ 3 + (N : ℝ) ^ 3 := by linarith
      _ = Mderiv := by dsimp [Mderiv]; ring
  have hderiv_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) hH, ∀ Y : Pos,
      0 ≤ derivFactor D.row N u Y :=
    fun u hu Y => RieszChaos.ProofsB.S11.derivFactor_nonneg (row := D.row) hN1 hu.1 Y
  let tiny : Fin N → Fin N → Config N → ℝ := fun i j Z =>
    (N : ℝ) ^ (-100 : ℝ) *
      (‖S10.predictionDelta D.α D.g s N Z i‖ +
        ‖S10.predictionDelta D.α D.g s N Z j‖)
  have htiny_nonneg : ∀ i j Z, 0 ≤ tiny i j Z := by
    intro i j Z
    exact mul_nonneg hN1000 (add_nonneg (norm_nonneg _) (norm_nonneg _))
  let Kconst : ℝ := 4 * CΔ * (N : ℝ) ^ (-97 : ℝ)
  have hKconst0 : 0 ≤ Kconst := by dsimp [Kconst]; positivity
  have hinner_base : ∀ i j : Fin N, i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) hH,
      (∫ Z : Config N, goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
          tiny i j Z) ∂μ) ≤ Kconst := by
    intro i j hij u hu
    let f : Config N → ℝ := fun Z =>
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
          tiny i j Z)
    let gmaj : Config N → ℝ := fun Z => Mderiv * tiny i j Z
    have hfg : ∀ Z, f Z ≤ gmaj Z := by
      intro Z
      have hgI := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g)
        (χ := D.χ) (row := D.row) (flow := D.flow) (s := s) (N := N) Z
      have hD0 := hderiv_nonneg u hu (predRelPos D.χ D.row D.flow n s N i j u Z)
      have hDle := hderiv_bound u hu (predRelPos D.χ D.row D.flow n s N i j u Z)
      have ht0 := htiny_nonneg i j Z
      have hmid : derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
            tiny i j Z ≤ Mderiv * tiny i j Z :=
        mul_le_mul_of_nonneg_right hDle ht0
      have hprod0 : 0 ≤ derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
            tiny i j Z := mul_nonneg hD0 ht0
      calc f Z ≤ 1 * (derivFactor D.row N u
              (predRelPos D.χ D.row D.flow n s N i j u Z) * tiny i j Z) :=
            mul_le_mul_of_nonneg_right hgI.2 hprod0
        _ = derivFactor D.row N u
              (predRelPos D.χ D.row D.flow n s N i j u Z) * tiny i j Z := one_mul _
        _ ≤ gmaj Z := hmid
    have hgmaj0 : ∀ Z, 0 ≤ gmaj Z :=
      fun Z => mul_nonneg hMderiv0 (htiny_nonneg i j Z)
    have hiInt : Integrable (fun Z : Config N =>
        ‖S10.predictionDelta D.α D.g s N Z i‖) μ := (hΔ N hN1 s hs i).1
    have hjInt : Integrable (fun Z : Config N =>
        ‖S10.predictionDelta D.α D.g s N Z j‖) μ := (hΔ N hN1 s hs j).1
    have hgmajInt : Integrable gmaj μ := by
      have hsum := hiInt.add hjInt
      have h1 := hsum.const_mul ((N : ℝ) ^ (-100 : ℝ))
      have h2 := h1.const_mul Mderiv
      refine h2.congr ?_
      filter_upwards with Z
      dsimp [gmaj, tiny]
    have hle := integral_le_of_pointwise_le_of_nonneg hfg hgmaj0 hgmajInt
    have hgmaj_le : ∫ Z : Config N, gmaj Z ∂μ ≤ Kconst := by
      have hInt : (∫ Z : Config N, gmaj Z ∂μ) =
          Mderiv * ((N : ℝ) ^ (-100 : ℝ) *
            ((∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖ ∂μ) +
              (∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z j‖ ∂μ))) := by
        dsimp [gmaj, tiny]
        rw [integral_const_mul, integral_const_mul, integral_add hiInt hjInt]
      rw [hInt]
      have hsumle : (∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖ ∂μ) +
          (∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z j‖ ∂μ) ≤
            2 * CΔ := by
        linarith [(hΔ N hN1 s hs i).2, (hΔ N hN1 s hs j).2]
      have hstep : Mderiv * ((N : ℝ) ^ (-100 : ℝ) *
            ((∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z i‖ ∂μ) +
              (∫ Z : Config N, ‖S10.predictionDelta D.α D.g s N Z j‖ ∂μ))) ≤
          Mderiv * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hMderiv0
        exact mul_le_mul_of_nonneg_left hsumle hN1000
      have hpow : (N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ) = (N : ℝ) ^ (-97 : ℝ) := by
        rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNpos]
        norm_num
      have hfinal : Mderiv * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) = Kconst := by
        dsimp [Mderiv, Kconst]
        calc (2 * (N : ℝ) ^ 3) * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ))
            = 4 * CΔ * ((N : ℝ) ^ 3 * (N : ℝ) ^ (-100 : ℝ)) := by ring
          _ = 4 * CΔ * (N : ℝ) ^ (-97 : ℝ) := by rw [hpow]
      exact hstep.trans (le_of_eq hfinal)
    exact hle.trans hgmaj_le
  let pairInt : Fin N → Fin N → ℝ := fun i j =>
    ∫ u in (0 : ℝ)..hH, ∫ Z : Config N,
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
          tiny i j Z) ∂μ
  have hpair_le : ∀ i j : Fin N, i ≠ j → pairInt i j ≤ Kconst := by
    intro i j hij
    have hint := intervalIntegral_le_of_pointwise_le_of_nonneg hH0
      (fun u hu => hinner_base i j hij u hu)
      (fun _ _ => hKconst0) (intervalIntegrable_const (c := Kconst))
    have hc : (∫ _u in (0 : ℝ)..hH, Kconst) = hH * Kconst := by
      rw [intervalIntegral.integral_const]
      simp
    calc pairInt i j ≤ ∫ _u in (0 : ℝ)..hH, Kconst := hint
      _ = hH * Kconst := hc
      _ ≤ 1 * Kconst := mul_le_mul_of_nonneg_right hHle1 hKconst0
      _ = Kconst := one_mul _
  have hcut_eq : cutTinyPart D n s N =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j := by
    unfold cutTinyPart
    dsimp [pairInt, tiny, μ]
  have hfilter_le : ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j ≤
        (N : ℝ) * Kconst := by
    intro i
    have hcard : ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) ≤
        (N : ℝ) := by
      have h1 : (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N := by
        simpa using (Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => i < j)))
      exact_mod_cast h1
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => i < j), Kconst := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact hpair_le i j (ne_of_lt (Finset.mem_filter.mp hj).2)
      _ = ((Finset.univ.filter (fun j : Fin N => i < j)).card : ℝ) * Kconst := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Kconst := mul_le_mul_of_nonneg_right hcard hKconst0
  have hsum_le : (∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * ((N : ℝ) * Kconst) := by
    calc ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j
        ≤ ∑ _i : Fin N, (N : ℝ) * Kconst :=
          Finset.sum_le_sum fun i _ => hfilter_le i
      _ = (N : ℝ) * ((N : ℝ) * Kconst) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN96 : (N : ℝ) * (N : ℝ) ^ (-97 : ℝ) = (N : ℝ) ^ (-96 : ℝ) := by
    calc (N : ℝ) * (N : ℝ) ^ (-97 : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-97 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-97 : ℝ)) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ (-96 : ℝ) := by norm_num
  calc cutTinyPart D n s N
      = (1 / (N : ℝ)) * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j := hcut_eq
    _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) * Kconst)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (N : ℝ) * Kconst := by field_simp [hNpos.ne']
    _ = C0 * (N : ℝ) ^ (-96 : ℝ) := by
        dsimp [C0, Kconst]
        calc (N : ℝ) * (4 * CΔ * (N : ℝ) ^ (-97 : ℝ))
            = 4 * CΔ * ((N : ℝ) * (N : ℝ) ^ (-97 : ℝ)) := by ring
          _ = 4 * CΔ * (N : ℝ) ^ (-96 : ℝ) := by rw [hN96]

/-- The `m5_tail_bound` field of `CutTransportField`, conditional on nothing
beyond the `CutTrial` data (in particular valid in the mixture regime). -/
theorem m5_tail_bound_of_cutTrial (D : CutTrial) (K : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          cutTinyPart D n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N := by
  refine Filter.Eventually.of_forall fun n => ?_
  intro η hη
  obtain ⟨C0, hC00, hC0⟩ := cutTinyPart_le_neg96 D n
  refine ⟨C0, hC00, 0, ?_⟩
  filter_upwards [hC0, eventually_ge_atTop (1 : ℕ)] with N hCN hN1
  intro s hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hTB := RieszChaos.ProofsB.S11.transcostBound_ge_pow_neg D.row D.hrow hN1
  have hTB0 : 0 ≤ transcostBound D.row N :=
    le_trans (Real.rpow_nonneg hNpos.le _) hTB
  have hpowle : (N : ℝ) ^ (-96 : ℝ) ≤ (N : ℝ) ^ η * transcostBound D.row N := by
    have hexp : (-96 : ℝ) ≤ η - 2 := by linarith
    have h1 : (N : ℝ) ^ (-96 : ℝ) ≤ (N : ℝ) ^ (η - 2) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 hexp
    have h2 : (N : ℝ) ^ (η - 2) = (N : ℝ) ^ η * (N : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      congr 1
    have h3 : (N : ℝ) ^ η * (N : ℝ) ^ (-2 : ℝ) ≤
        (N : ℝ) ^ η * transcostBound D.row N :=
      mul_le_mul_of_nonneg_left hTB (Real.rpow_nonneg hNpos.le _)
    linarith
  have hNeta0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
  have hbound := hCN s hs
  calc cutTinyPart D n s N
      ≤ C0 * (N : ℝ) ^ (-96 : ℝ) := hbound
    _ ≤ C0 * ((N : ℝ) ^ η * transcostBound D.row N) :=
        mul_le_mul_of_nonneg_left hpowle hC00
    _ = C0 * (K N + 1) ^ 0 * (N : ℝ) ^ η * transcostBound D.row N := by
        rw [pow_zero, mul_one]
        ring

end RieszChaos.ProofsB.CutBIII
