module

public import RieszChaos.ProofsB.CutBIII.BadInt
public import RieszChaos.ProofsB.CutBIII.MomentCrude
public import RieszChaos.ProofsB.CutBIII.MomentWeight

/-!
# Exact bad-part `StarBound` for the general-D `cut_LT`

Combines the deterministic crude majorant (with the polynomial symbol
weight), the weighted-decay moments and the one-row bad-event probability
bound through a weighted Hölder inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- The bad part of the general-D `eq:transcost` integrand. -/
noncomputable def cut_badPart (α T : ℝ) (g : ℝ → Phase → ℝ)
    (F : ℕ → ℝ → Phase → ℝ) (a : ℕ → ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T g)
    (n : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodIndRow α T g χ row flow s N Z) *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (a N) χ row n s i j u Z|)
          ∂(productLaw (F N) s N)

lemma cut_transcostBadPart_eq (D : CutTrial) (n N : ℕ) (s : ℝ) :
    cut_transcostBadPart D n N s =
      cut_badPart D.α D.T D.g D.F D.a D.χ D.row D.flow n s N := rfl

/-- **Exact bad-part `StarBound`** from a supplied uniform deterministic
crude majorant for `cut_LT`. -/
theorem cut_badPart_starBound_of_crude
    {α T : ℝ} {g : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T g} {n : ℕ}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    {a : ℕ → ℝ → Phase → Pos} (exp : ℕ)
    (hCrude : ∃ C0 K0 : ℝ, 0 ≤ C0 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          |cut_LT flow (a N) χ row n s i j u Z| ≤
            C0 * (N : ℝ) ^ K0 * cutCrudeWeight exp Z * crudeH α Z)
    (hDecay : CutLawDecay T F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T g χ row flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      cut_badPart α T g F a χ row flow n s N ≤
        C * (N : ℝ) ^ η * transcostBound row N := by
  have hα2 : α ≤ 2 := alpha_le_two_of_row_d_le hrow hd
  obtain ⟨C0, K0, hC0, hCrudeEv⟩ := hCrude
  obtain ⟨M0, P0, hM0, hMomEv⟩ := cut_crudeH_rpow43_le_of_decay hDecay hα hα2
  obtain ⟨Mw, hMw0, hWmomEv⟩ := cut_crudeWeight_eight_lintegral_le_of_decay hDecay exp
  let Cst : ℝ := C0 * Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ)
  have hCst0 : 0 ≤ Cst := by
    dsimp [Cst]
    have h1 : 0 ≤ Mw ^ (1 / 8 : ℝ) := Real.rpow_nonneg hMw0 _
    have h2 : 0 ≤ M0 ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM0 _
    positivity
  let D : ℝ := 8 * (K0 + 3 * P0 / 4 + 4)
  intro η hη
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hCrudeEv, hBadProb D] with N hN2 hCrudeN hBadN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  intro s hs
  let μ := productLaw (F N) s N
  have hprobv : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    hDecay.probability N hN1 s hs
  haveI := hprobv
  have hprodprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (F N) s)
    infer_instance
  haveI := hprodprob
  obtain ⟨hL43, hCrudeInt⟩ := hMomEv s hs N hN1
  have hP8 := hWmomEv N hN1 s hs
  have hBadN' := hBadN s hs
  let Pw : Config N → ℝ := fun Z => cutCrudeWeight exp Z
  let Hh : Config N → ℝ := fun Z => crudeH α Z
  let bad : Set (Config N) :=
    {Z | ¬ PredictionGoodRow 1 α T g χ row flow s N Z}
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T g χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hbadmeas : MeasurableSet bad := hgoodmeas.compl
  have hPwmeas : Measurable Pw := measurable_cutCrudeWeight exp
  have hHhmeas : Measurable Hh := measurable_crudeH
  have hPwnn : ∀ Z, 0 ≤ Pw Z := cutCrudeWeight_nonneg exp
  have hHhnn : ∀ Z, 0 ≤ Hh Z := crudeH_nonneg α
  have hCp0 : 0 ≤ Mw * (N : ℝ) ^ 8 :=
    mul_nonneg hMw0 (pow_nonneg hNpos.le 8)
  have hCH0 : 0 ≤ M0 * (N : ℝ) ^ P0 :=
    mul_nonneg hM0 (Real.rpow_nonneg hNpos.le _)
  have hMp0 : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
  have hP8' : ∫⁻ Z : Config N, ENNReal.ofReal (Pw Z ^ 8) ∂μ ≤
      ENNReal.ofReal (Mw * (N : ℝ) ^ 8) := by
    simpa [μ, Pw] using hP8
  have hL43' : ∫⁻ Z : Config N, ENNReal.ofReal (Hh Z ^ (4 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (M0 * (N : ℝ) ^ P0) := by
    simpa [μ, Hh] using hL43
  have hPH := cut_weighted_crudeH_integrable_and_bound hPwmeas hHhmeas hPwnn hHhnn
    hCp0 hCH0 hP8' hL43' hbadmeas hMp0 (by simpa [μ, bad] using hBadN')
  have hIntWeight : Integrable (fun Z : Config N => Pw Z * Hh Z) μ := by
    simpa [Pi.mul_apply] using hPH.1
  let Ibad : ℝ := ∫ Z in bad, Pw Z * Hh Z ∂μ
  have hIbad0 : 0 ≤ Ibad :=
    integral_nonneg fun Z => mul_nonneg (hPwnn Z) (hHhnn Z)
  let X : ℝ := C0 * (N : ℝ) ^ K0 * Ibad
  have hcoeff0 : 0 ≤ C0 * (N : ℝ) ^ K0 :=
    mul_nonneg hC0 (Real.rpow_nonneg hNpos.le _)
  have hX0 : 0 ≤ X := mul_nonneg hcoeff0 hIbad0
  let pairInt : Fin N → Fin N → ℝ := fun i j =>
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        (1 - goodIndRow α T g χ row flow s N Z) *
          ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (a N) χ row n s i j u Z|)
        ∂μ
  have hpairInt_nonneg : ∀ i j : Fin N, 0 ≤ pairInt i j := by
    intro i j
    refine intervalIntegral.integral_nonneg (signH_pos'' row hN1).le fun u hu => ?_
    refine integral_nonneg fun Z => ?_
    have hgI := goodIndRow_mem_Icc (α := α) (T := T) (f := g) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    have hcut := oneMinus_cut_mem_Icc (χ := χ) hχ row hN1 hu.1 i j Z
    have hleft : 0 ≤ 1 - goodIndRow α T g χ row flow s N Z := by
      linarith [hgI.1]
    exact mul_nonneg hleft (mul_nonneg hcut.1 (abs_nonneg _))
  have hpair_le_X : ∀ i j : Fin N, i ≠ j → pairInt i j ≤ X := by
    intro i j hij
    have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - goodIndRow α T g χ row flow s N Z) *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (a N) χ row n s i j u Z|)
          ∂μ) ≤ X := by
      intro u hu
      have hCrude_u : ∀ Z : Config N,
          |cut_LT flow (a N) χ row n s i j u Z| ≤
            C0 * (N : ℝ) ^ K0 * cutCrudeWeight exp Z * crudeH α Z :=
        fun Z => hCrudeN s hs i j hij u hu Z
      have hb := cut_bad_inner_integral_le (n := n) (s := s) (N := N)
        (a := a) (exp := exp) hbase hα hχ hrow (hs := hs) hN1 i j hij
        (u := u) hu hC0 hCrude_u (by simpa [Pw, Hh] using hIntWeight)
      simpa [X, Ibad, μ, bad, Pw, Hh] using hb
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
  have hBad_le_NX : cut_badPart α T g F a χ row flow n s N ≤ (N : ℝ) * X := by
    unfold cut_badPart
    change (1 / (N : ℝ)) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j) ≤
      (N : ℝ) * X
    calc (1 / (N : ℝ)) *
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), pairInt i j)
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((N : ℝ) * X)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (N : ℝ) * X := by field_simp [hNpos.ne']
  -- Exponent algebra for `Ibad`.
  have hIbad_bound : Ibad ≤ Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) *
      (N : ℝ) ^ (-(3 + K0)) := by
    have h := hPH.2
    have h' : Ibad ≤ (Mw * (N : ℝ) ^ 8) ^ (1 / 8 : ℝ) *
        (M0 * (N : ℝ) ^ P0) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (-D)) ^ (1 / 8 : ℝ) := by
      simpa [Ibad, μ, bad, Pw, Hh] using h
    refine h'.trans_eq ?_
    have hcp : (Mw * (N : ℝ) ^ 8) ^ (1 / 8 : ℝ) =
        Mw ^ (1 / 8 : ℝ) * (N : ℝ) := by
      rw [Real.mul_rpow hMw0 (pow_nonneg hNpos.le 8)]
      congr 1
      rw [show (N : ℝ) ^ 8 = (N : ℝ) ^ (((8 : ℕ) : ℝ)) by rw [Real.rpow_natCast]]
      rw [← Real.rpow_mul hNpos.le,
        show (((8 : ℕ) : ℝ) * (1 / 8 : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hch : (M0 * (N : ℝ) ^ P0) ^ (3 / 4 : ℝ) =
        M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) := by
      rw [Real.mul_rpow hM0 (Real.rpow_nonneg hNpos.le _), Real.rpow_mul hNpos.le]
    have hmp : ((N : ℝ) ^ (-D)) ^ (1 / 8 : ℝ) = (N : ℝ) ^ ((-D) * (1 / 8)) :=
      (Real.rpow_mul hNpos.le _ _).symm
    rw [hcp, hch, hmp]
    have hexp : (1 : ℝ) + P0 * (3 / 4) + (-D) * (1 / 8) = -(3 + K0) := by
      dsimp [D]; ring
    have hcomb : (N : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) *
          (N : ℝ) ^ ((-D) * (1 / 8)) =
        (N : ℝ) ^ ((1 : ℝ) + P0 * (3 / 4) + (-D) * (1 / 8)) := by
      symm
      rw [show (1 : ℝ) + P0 * (3 / 4) + (-D) * (1 / 8) =
          (1 + P0 * (3 / 4)) + (-D) * (1 / 8) by ring,
        Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
    calc Mw ^ (1 / 8 : ℝ) * (N : ℝ) * (M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (P0 * (3 / 4))) *
          (N : ℝ) ^ ((-D) * (1 / 8))
        = Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) *
            ((N : ℝ) * (N : ℝ) ^ (P0 * (3 / 4)) * (N : ℝ) ^ ((-D) * (1 / 8))) := by ring
      _ = Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) *
            (N : ℝ) ^ ((1 : ℝ) + P0 * (3 / 4) + (-D) * (1 / 8)) := by rw [hcomb]
      _ = Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(3 + K0)) := by
          rw [hexp]
  -- Assemble and compare with `transcostBound`.
  have hbad_exp : cut_badPart α T g F a χ row flow n s N ≤ Cst * (N : ℝ) ^ (-2 : ℝ) := by
    have hstep1 : cut_badPart α T g F a χ row flow n s N ≤
        (N : ℝ) * (C0 * (N : ℝ) ^ K0 * Ibad) := by
      simpa [X] using hBad_le_NX
    have hcoef1 : 0 ≤ (N : ℝ) * (C0 * (N : ℝ) ^ K0) := by positivity
    have hstep2 : (N : ℝ) * (C0 * (N : ℝ) ^ K0 * Ibad) ≤
        (N : ℝ) * (C0 * (N : ℝ) ^ K0 *
          (Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(3 + K0)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hNpos.le
      refine mul_le_mul_of_nonneg_left hIbad_bound hcoeff0
    have hpow : (N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0)) = (N : ℝ) ^ (-2 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0))
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0)) := by
              rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + K0) * (N : ℝ) ^ (-(3 + K0)) := by
              rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ ((1 + K0) + (-(3 + K0))) := by
              rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (-2 : ℝ) := by congr 1; ring
    calc cut_badPart α T g F a χ row flow n s N
        ≤ (N : ℝ) * (C0 * (N : ℝ) ^ K0 * Ibad) := hstep1
      _ ≤ (N : ℝ) * (C0 * (N : ℝ) ^ K0 *
            (Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-(3 + K0)))) := hstep2
      _ = (C0 * Mw ^ (1 / 8 : ℝ) * M0 ^ (3 / 4 : ℝ)) *
            ((N : ℝ) * (N : ℝ) ^ K0 * (N : ℝ) ^ (-(3 + K0))) := by ring
      _ = Cst * (N : ℝ) ^ (-2 : ℝ) := by rw [hpow]
  have hTB := transcostBound_ge_pow_neg row hrow (N := N) hN1
  have hNeta1 : (1 : ℝ) ≤ (N : ℝ) ^ η := by
    exact Real.one_le_rpow (by exact_mod_cast hN1) hη.le
  calc cut_badPart α T g F a χ row flow n s N
      ≤ Cst * (N : ℝ) ^ (-2 : ℝ) := hbad_exp
    _ ≤ Cst * ((N : ℝ) ^ η * transcostBound row N) := by
        refine mul_le_mul_of_nonneg_left ?_ hCst0
        calc (N : ℝ) ^ (-2 : ℝ) = 1 * (N : ℝ) ^ (-2 : ℝ) := (one_mul _).symm
          _ ≤ (N : ℝ) ^ η * transcostBound row N := by
              refine mul_le_mul hNeta1 hTB (Real.rpow_nonneg hNpos.le _) ?_
              linarith
    _ = Cst * (N : ℝ) ^ η * transcostBound row N := by ring


/-- **Exact bad-part `StarBound`** for general `a`, `F`, uniform in `s`:
wrapper taking the flow-analytic input `CutTsDerivativeBound`. -/
theorem cut_badPart_starBound_of_badProb
    {α T : ℝ} {g : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T g} {n : ℕ}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    {a : ℕ → ℝ → Phase → Pos} (hSym : CutSymbolGrowth T a)
    (hTs : CutTsDerivativeBound α T g χ row flow n)
    (hDecay : CutLawDecay T F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T g χ row flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      cut_badPart α T g F a χ row flow n s N ≤
        C * (N : ℝ) ^ η * transcostBound row N :=
  cut_badPart_starBound_of_crude (n := n) (a := a) hbase hχ hα hrow hd
    hSym.exp (cut_LT_crude_poly_uniform (n := n) hbase hχ hα hrow hd hSym hTs)
    hDecay hBadProb

/-- Same bad-part `StarBound`, taking directly a uniform crude bound on
`testedVariationTs`. -/
theorem cut_badPart_starBound_of_var
    {α T : ℝ} {g : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T g} {n : ℕ}
    (hbase : BaseProfile α T g) (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    {a : ℕ → ℝ → Phase → Pos} (hSym : CutSymbolGrowth T a)
    (hvar : ∃ Cvar Kvar : ℝ, 0 ≤ Cvar ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∀ (start : Fin N), ∀ u ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ Z : Config N,
          ‖S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j start n u Z‖ ≤
            Cvar * (N : ℝ) ^ Kvar * crudeH α Z)
    (hDecay : CutLawDecay T F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (productLaw (F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T g χ row flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      cut_badPart α T g F a χ row flow n s N ≤
        C * (N : ℝ) ^ η * transcostBound row N :=
  cut_badPart_starBound_of_crude (n := n) (a := a) hbase hχ hα hrow hd
    hSym.exp (cut_LT_crude_poly_uniform_of_var (n := n) hbase hχ hα hrow hd hSym hvar)
    hDecay hBadProb

/-- The same bound for `cut_transcostBadPart` of an arbitrary `CutTrial`. -/
theorem cut_transcostBadPart_starBound_of_badProb
    (D : CutTrial) (n : ℕ)
    (hbase : BaseProfile D.α D.T D.g)
    (hSym : CutSymbolGrowth D.T D.a)
    (hTs : CutTsDerivativeBound D.α D.T D.g D.χ D.row D.flow n)
    (hDecay : CutLawDecay D.T D.F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cut_transcostBadPart D n N s ≤
        C * (N : ℝ) ^ η * transcostBound D.row N := by
  have h := cut_badPart_starBound_of_badProb (n := n)
    (flow := D.flow) hbase D.hχ D.hα D.hrow D.hd hSym hTs hDecay hBadProb
  intro η hη
  obtain ⟨C, hC0, hN⟩ := h η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hN] with N hN
  intro s hs
  rw [cut_transcostBadPart_eq]
  exact hN s hs


/-- The same bound for `cut_transcostBadPart` of an arbitrary `CutTrial`,
from a direct crude `testedVariationTs` bound. -/
theorem cut_transcostBadPart_starBound_of_var
    (D : CutTrial) (n : ℕ)
    (hbase : BaseProfile D.α D.T D.g)
    (hSym : CutSymbolGrowth D.T D.a)
    (hvar : ∃ Cvar Kvar : ℝ, 0 ≤ Cvar ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ (start : Fin N), ∀ u ∈ Set.Ioo (0 : ℝ) (signH D.row N), ∀ Z : Config N,
          ‖S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j start n u Z‖ ≤
            Cvar * (N : ℝ) ^ Kvar * crudeH D.α Z)
    (hDecay : CutLawDecay D.T D.F)
    (hBadProb : ∀ r : ℝ, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ≤
        (N : ℝ) ^ (-r)) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cut_transcostBadPart D n N s ≤
        C * (N : ℝ) ^ η * transcostBound D.row N := by
  have h := cut_badPart_starBound_of_var (n := n)
    (flow := D.flow) hbase D.hχ D.hα D.hrow D.hd hSym hvar hDecay hBadProb
  intro η hη
  obtain ⟨C, hC0, hN⟩ := h η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hN] with N hN
  intro s hs
  rw [cut_transcostBadPart_eq]
  exact hN s hs

end RieszChaos.ProofsB.CutBIII
