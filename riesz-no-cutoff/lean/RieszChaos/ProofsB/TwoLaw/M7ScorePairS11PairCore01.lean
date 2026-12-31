module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11PairCore01
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM7ScoreInput
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11Assembly01
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11Assembly02
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11PairDefs
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11Terms
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11TermsBase
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11TermsSwap
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11UIntegral

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11PairCore01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`.
The file contains one long proof, which follows the original one line by line. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

theorem m7sc_transcost_pair_eventually_gen {symA : ℕ → ℝ → Phase → Pos} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0)
    (hIn : M7ScoreInput_gen lawN symA α T f χ row flow n C0)
    (hLT : GLT symA α T f χ row flow n) :
    ∀ η : ℝ, 0 < η →
      ∃ Ctr : ℝ, 0 ≤ Ctr ∧ ∃ (Cdet Cm1u Cm1w Cs Cbg Cbare Cr : ℝ),
        0 ≤ Cdet ∧ 0 ≤ Cm1u ∧ 0 ≤ Cm1w ∧ 0 ≤ Cs ∧ 0 ≤ Cbg ∧ 0 ≤ Cbare ∧ 0 ≤ Cr ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∀ (i j : Fin N), i ≠ j →
            (∫ u in (0 : ℝ)..(signH row N),
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                    |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
                ∂(productLaw (lawN N) s N)) ≤
            Cdet * (2 * Ctr * (m7sc_pairBsrc row N (η / 4) Cm1u Cs +
                  m7sc_pairBsoft row N (η / 4) Cm1u Cbg +
                  m7sc_pairBbare row N (η / 4) (η / 2) Cm1w Cbare Cr) +
              (∫ u in (0 : ℝ)..(signH row N),
                ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                  ∂(productLaw (lawN N) s N))) := by
  intro η hη
  let η0 : ℝ := η / 4
  let η1 : ℝ := η / 2
  have hη0pos : 0 < η0 := by dsimp [η0]; positivity
  have hη1pos : 0 < η1 := by dsimp [η1]; positivity
  have hη0nn : 0 ≤ η0 := hη0pos.le
  have hη1nn : 0 ≤ η1 := hη1pos.le
  obtain ⟨Cdet, hCdet0, hdet_ev⟩ := hLT
  obtain ⟨Cm1u, hCm1u0, hM1u_ev⟩ := hIn.m1_unweighted η0 hη0pos
  obtain ⟨Cm1w, hCm1w0, hM1w_ev⟩ := hIn.m1_weighted η0 hη0pos
  obtain ⟨Cs, hCs0, hSrc_ev⟩ := hIn.row_source η0 hη0pos
  obtain ⟨Cbg, hCbg0, hRbg_ev⟩ := hIn.row_background η0 hη0pos
  obtain ⟨Cbare, hCbare0, hBare_ev⟩ := hIn.bare_decomp η0 hη0pos
  obtain ⟨Cr, hCr0, hRpow_ev⟩ := eventually_integral_rpow_le_row row hrow hη1pos
  obtain ⟨Ctr, hCtr0, htr_ev⟩ := hIn.trpred
  refine ⟨Ctr, hCtr0, Cdet, Cm1u, Cm1w, Cs, Cbg, Cbare, Cr,
    hCdet0, hCm1u0, hCm1w0, hCs0, hCbg0, hCbare0, hCr0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hdet_ev, hM1u_ev, hM1w_ev,
    hSrc_ev, hRbg_ev, hBare_ev, hRpow_ev, htr_ev,
    hIn.soft_regular, hIn.tiny_regular, hIn.integrable_LT,
    hIn.interval_integrable_LT, hIn.interval_integrable_terms,
    hIn.integrable_bare_term, hIn.interval_integrable_source_soft]
    with N hN1 hdetU hM1uU hM1wU hSrcU hRbgU hBareU hRpowN htrU
      hsoftU htinyRegU hIntLTU hIIntU hITermU hBareIntU hITermSSU
  intro s hs i j hij
  have hdetN := hdetU s hs
  have hM1uN := hM1uU s hs
  have hM1wN := hM1wU s hs
  have hSrcN := hSrcU s hs
  have hRbgN := hRbgU s hs
  have hBareN := hBareU s hs
  have htrN := htrU s hs
  have hsoftN := hsoftU s hs
  have htinyRegN := htinyRegU s hs
  have hIntLTN := hIntLTU s hs
  have hIIntN := hIIntU s hs
  have hITermN := hITermU s hs
  have hBareIntN := hBareIntU s hs
  have hITermSS := hITermSSU s hs
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
      hbase.lawN_prob N _ hsprof
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure (lawN N) s))
    infer_instance
  haveI := hprob
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hgoodmeas : MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    hIn.good_meas N s hs
  let br : ℝ := m7sc_pairBr row N
  let Bsrc : ℝ := m7sc_pairBsrc row N η0 Cm1u Cs
  let Bsoft : ℝ := m7sc_pairBsoft row N η0 Cm1u Cbg
  let Bbare : ℝ := m7sc_pairBbare row N η0 η1 Cm1w Cbare Cr
  
  have softPkg : ∀ (a b : Fin N), a ≠ b →
      (∀ Z, 0 ≤ sourceRow α χ row N a b Z) ∧
      Measurable (fun Z : Config N => sourceRow α χ row N a b Z) ∧
      Integrable (fun Z : Config N => sourceRow α χ row N a b Z) (productLaw (lawN N) s N) ∧
      (∀ (W : Config N) (z : Phase),
        sourceRow α χ row N a b (Function.update W b z) = sourceRow α χ row N a b W) ∧
      (∀ Z, 0 ≤ softJ α f χ row N flow.Φ s n a b Z C0) ∧
      Measurable (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0) ∧
      Integrable (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0) (productLaw (lawN N) s N) ∧
      (∀ (W : Config N) (z : Phase),
        softJ α f χ row N flow.Φ s n a b (Function.update W b z) C0 =
          softJ α f χ row N flow.Φ s n a b W C0) ∧
      (∀ Z, 0 ≤ trpredSoft α f χ row N flow.Φ s n a b Z C0) ∧
      Measurable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n a b Z C0) ∧
      Integrable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n a b Z C0) (productLaw (lawN N) s N) ∧
      (∀ (W : Config N) (z : Phase),
        trpredSoft α f χ row N flow.Φ s n a b (Function.update W b z) C0 =
          trpredSoft α f χ row N flow.Φ s n a b W C0) := by
    intro a b hab
    obtain ⟨hS0, hSm, hSi, hSind, hT0, hTm, hTi, hTind⟩ := hsoftN a b hab
    have hJmeas : Measurable (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0) := by
      have heq : (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0) =
          fun Z => trpredSoft α f χ row N flow.Φ s n a b Z C0 - sourceRow α χ row N a b Z := by
        funext Z; exact m7sc_softJ_eq_sub α f χ row N flow.Φ s n a b Z C0
      rw [heq]; exact hTm.sub hSm
    have hJint : Integrable (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0)
        (productLaw (lawN N) s N) := by
      have heq : (fun Z : Config N => softJ α f χ row N flow.Φ s n a b Z C0) =
          fun Z => trpredSoft α f χ row N flow.Φ s n a b Z C0 - sourceRow α χ row N a b Z := by
        funext Z; exact m7sc_softJ_eq_sub α f χ row N flow.Φ s n a b Z C0
      rw [heq]; exact hTi.sub hSi
    have hJind : ∀ (W : Config N) (z : Phase),
        softJ α f χ row N flow.Φ s n a b (Function.update W b z) C0 =
          softJ α f χ row N flow.Φ s n a b W C0 := by
      intro W z
      exact m7sc_softJ_indep α f χ row N flow.Φ s n a b C0 hSind hTind W z
    have hJ0 : ∀ Z, 0 ≤ softJ α f χ row N flow.Φ s n a b Z C0 :=
      fun Z => m7sc_softJ_nonneg (flow := flow) hrow hN1 hC0 (i := a) (j := b) (Z := Z) (C0 := C0)
    exact ⟨hS0, hSm, hSi, hSind, hJ0, hJmeas, hJint, hJind, hT0, hTm, hTi, hTind⟩
  obtain ⟨hSrc0_i, hSrcMeas_i, hSrcInt_i, hSrcIndep_i, hSJ0_i, hSJMeas_i,
    hSJInt_i, hSJIndep_i, hTS0_i, hTSMeas_i, hTSInt_i, hTSIndep_i⟩ := softPkg i j hij
  obtain ⟨hSrc0_j, hSrcMeas_j, hSrcInt_j, hSrcIndep_j, hSJ0_j, hSJMeas_j,
    hSJInt_j, hSJIndep_j, hTS0_j, hTSMeas_j, hTSInt_j, hTSIndep_j⟩ :=
    softPkg j i (Ne.symm hij)
  have hu_bound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
        ∂(productLaw (lawN N) s N)) ≤
      Cdet * (Ctr *
        ((∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N))) +
        (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
          ∂(productLaw (lawN N) s N))) := by
    intro u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
    have hDmeas : Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)) :=
      hIn.measurable_D N s i j u
    have hcutmeas : Measurable (fun Z : Config N =>
        1 - transEta χ row N u * switchCij χ row N i j Z) :=
      hIn.measurable_cutoff N i j u
    have hcut0 : ∀ Z : Config N, 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z :=
      fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 huIcc.1 i j Z).1
    have hcut1 : ∀ Z : Config N, 1 - transEta χ row N u * switchCij χ row N i j Z ≤ 1 :=
      fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 huIcc.1 i j Z).2
    have hD0 : ∀ Z : Config N,
        0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
      fun Z => derivFactor_nonneg (row := row) hN1 huIcc.1 _
    have hm1_tsi := hM1uN i j hij u huIcc
      (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0)
      hTSMeas_i hTSIndep_i hTS0_i hTSInt_i
    have hm1_sri := hM1uN i j hij u huIcc
      (fun Z => sourceRow α χ row N i j Z)
      hSrcMeas_i hSrcIndep_i hSrc0_i hSrcInt_i
    have hm1_sji := hM1uN i j hij u huIcc
      (fun Z => softJ α f χ row N flow.Φ s n i j Z C0)
      hSJMeas_i hSJIndep_i hSJ0_i hSJInt_i
    have hm1_tsj0 := hM1uN j i (Ne.symm hij) u huIcc
      (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)
      hTSMeas_j hTSIndep_j hTS0_j hTSInt_j
    have hm1_srj0 := hM1uN j i (Ne.symm hij) u huIcc
      (fun Z => sourceRow α χ row N j i Z)
      hSrcMeas_j hSrcIndep_j hSrc0_j hSrcInt_j
    have hm1_sjj0 := hM1uN j i (Ne.symm hij) u huIcc
      (fun Z => softJ α f χ row N flow.Φ s n j i Z C0)
      hSJMeas_j hSJIndep_j hSJ0_j hSJInt_j
    
    have hm1_tsj : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          trpredSoft α f χ row N flow.Φ s n j i Z C0) (productLaw (lawN N) s N) := by
      refine hm1_tsj0.1.congr (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [m7sc_derivFactor_swap (f := f) (χ := χ) row flow n s N i j u Z]
    have hm1_srj : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          sourceRow α χ row N j i Z) (productLaw (lawN N) s N) := by
      refine hm1_srj0.1.congr (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [m7sc_derivFactor_swap (f := f) (χ := χ) row flow n s N i j u Z]
    have hm1_sjj : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n j i Z C0) (productLaw (lawN N) s N) := by
      refine hm1_sjj0.1.congr (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only
      rw [m7sc_derivFactor_swap (f := f) (χ := χ) row flow n s N i j u Z]
    have hIntTSi : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hTSMeas_i hTS0_i
        hm1_tsi.1
    have hIntSRi : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => sourceRow α χ row N i j Z)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hSrcMeas_i hSrc0_i
        hm1_sri.1
    have hIntSJi : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => softJ α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hSJMeas_i hSJ0_i
        hm1_sji.1
    have hIntTSj : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hTSMeas_j hTS0_j
        hm1_tsj
    have hIntSRj : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => sourceRow α χ row N j i Z)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hSrcMeas_j hSrc0_j
        hm1_srj
    have hIntSJj : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => softJ α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N) :=
      m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas hDmeas hcutmeas hcut0 hcut1 hD0 hSJMeas_j hSJ0_j
        hm1_sjj
    have hIntBareI : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N) :=
      (hBareIntN i j hij u huIcc).1
    have hIntBareJ : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N) :=
      (hBareIntN i j hij u huIcc).2
    have hIntTiny : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u)
        (productLaw (lawN N) s N) := htinyRegN i j hij u huIcc
    have hbase_bound := m7sc_pair_u_integral_le_gen (symA := symA) (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := u) (C0 := C0) (Cdet := Cdet) (Ctr := Ctr) hχ hrow hN1 hC0 hCdet0 hCtr0 huIcc
      (fun Z _ => hdetN i j hij u hu Z)
      (fun Z hG => htrN i j hij Z hG u huIcc)
      hIntTSi hIntBareI hIntTSj hIntBareJ hIntTiny
    exact hbase_bound
  
  let fTSi : ℝ → ℝ := fun u => ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
    (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw (lawN N) s N)
  let fTBi : ℝ → ℝ := fun u => ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
    (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0) Z ∂(productLaw (lawN N) s N)
  let fTSj : ℝ → ℝ := fun u => ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
    (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw (lawN N) s N)
  let fTBj : ℝ → ℝ := fun u => ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
    (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z ∂(productLaw (lawN N) s N)
  let fTiny : ℝ → ℝ := fun u => ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
    ∂(productLaw (lawN N) s N)
  have hIT : IntervalIntegrable fTSi volume 0 (signH row N) ∧
      IntervalIntegrable fTBi volume 0 (signH row N) ∧
      IntervalIntegrable fTSj volume 0 (signH row N) ∧
      IntervalIntegrable fTBj volume 0 (signH row N) ∧
      IntervalIntegrable fTiny volume 0 (signH row N) := by
    simpa [fTSi, fTBi, fTSj, fTBj, fTiny, RieszChaos.ProofsB.S11RowMigrate.goodTermRow, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow]
      using hITermN i j hij
  have hIT_all : IntervalIntegrable (fun u : ℝ =>
      Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u))
      volume 0 (signH row N) := by
    refine IntervalIntegrable.const_mul ?_ Cdet
    refine IntervalIntegrable.add ?_ hIT.2.2.2.2
    refine IntervalIntegrable.const_mul ?_ Ctr
    exact ((hIT.1.add hIT.2.1).add hIT.2.2.1).add hIT.2.2.2.1
  have hstep_int : (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
        ∂(productLaw (lawN N) s N)) ≤
      ∫ u in (0 : ℝ)..(signH row N),
        Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hh0 (hIIntN i j hij).2.1 hIT_all ?_
    · intro u hu
      exact (by simpa [fTSi, fTBi, fTSj, fTBj, fTiny] using
        hu_bound u ⟨hu.1, hu.2.le⟩ : (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
          ∂(productLaw (lawN N) s N)) ≤
          Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u))
  have hval : (∫ u in (0 : ℝ)..(signH row N),
        Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u)) =
      Cdet * (Ctr * ((∫ u in (0 : ℝ)..(signH row N), fTSi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTSj u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBj u)) +
        (∫ u in (0 : ℝ)..(signH row N), fTiny u)) := by
    have hInt4 : IntervalIntegrable
        (fun u : ℝ => fTSi u + fTBi u + fTSj u + fTBj u)
        volume 0 (signH row N) :=
      ((hIT.1.add hIT.2.1).add hIT.2.2.1).add hIT.2.2.2.1
    have hval4 : (∫ u in (0 : ℝ)..(signH row N),
          (fTSi u + fTBi u + fTSj u + fTBj u)) =
        (∫ u in (0 : ℝ)..(signH row N), fTSi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTSj u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBj u) := by
      rw [intervalIntegral.integral_add
            (((hIT.1.add hIT.2.1).add hIT.2.2.1)) hIT.2.2.2.1,
          intervalIntegral.integral_add (hIT.1.add hIT.2.1) hIT.2.2.1,
          intervalIntegral.integral_add hIT.1 hIT.2.1]
    calc (∫ u in (0 : ℝ)..(signH row N),
          Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u))
        = Cdet * ∫ u in (0 : ℝ)..(signH row N),
            (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u) := by
            rw [intervalIntegral.integral_const_mul]
      _ = Cdet * ((∫ u in (0 : ℝ)..(signH row N),
              Ctr * (fTSi u + fTBi u + fTSj u + fTBj u)) +
            (∫ u in (0 : ℝ)..(signH row N), fTiny u)) := by
            rw [intervalIntegral.integral_add (hInt4.const_mul Ctr) hIT.2.2.2.2]
      _ = Cdet * (Ctr * (∫ u in (0 : ℝ)..(signH row N),
              (fTSi u + fTBi u + fTSj u + fTBj u)) +
            (∫ u in (0 : ℝ)..(signH row N), fTiny u)) := by
            rw [intervalIntegral.integral_const_mul]
      _ = Cdet * (Ctr * ((∫ u in (0 : ℝ)..(signH row N), fTSi u) +
            (∫ u in (0 : ℝ)..(signH row N), fTBi u) +
            (∫ u in (0 : ℝ)..(signH row N), fTSj u) +
            (∫ u in (0 : ℝ)..(signH row N), fTBj u)) +
          (∫ u in (0 : ℝ)..(signH row N), fTiny u)) := by
            rw [hval4]
  
  have hTSi_split : (∫ u in (0 : ℝ)..(signH row N), fTSi u) ≤ Bsrc + Bsoft := by
    have hEq : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        fTSi u = (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => sourceRow α χ row N i j Z) Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) := by
      intro u hu
      have hfun : (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) =
          fun Z => sourceRow α χ row N i j Z +
            softJ α f χ row N flow.Φ s n i j Z C0 := by
        funext Z
        rw [trpredSoft_eq_sourceRow_add_softJ]
      have h1 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => sourceRow α χ row N i j Z)) (productLaw (lawN N) s N) := by
        have hm1 := hM1uN i j hij u hu (fun Z => sourceRow α χ row N i j Z)
          hSrcMeas_i hSrcIndep_i hSrc0_i hSrcInt_i
        exact m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas (hIn.measurable_D N s i j u)
          (hIn.measurable_cutoff N i j u)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).1)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).2)
          (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
          hSrcMeas_i hSrc0_i hm1.1
      have h2 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => softJ α f χ row N flow.Φ s n i j Z C0)) (productLaw (lawN N) s N) := by
        have hm1 := hM1uN i j hij u hu (fun Z => softJ α f χ row N flow.Φ s n i j Z C0)
          hSJMeas_i hSJIndep_i hSJ0_i hSJInt_i
        exact m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas (hIn.measurable_D N s i j u)
          (hIn.measurable_cutoff N i j u)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).1)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).2)
          (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
          hSJMeas_i hSJ0_i hm1.1
      dsimp [fTSi]
      rw [hfun]
      exact m7sc_integral_goodTerm_add_gen (lawN := lawN) h1 h2
    have hIntSrc : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => sourceRow α χ row N i j Z) Z
          ∂(productLaw (lawN N) s N)) volume 0 (signH row N) := (hITermSS i j hij).1
    have hIntSJ : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
          ∂(productLaw (lawN N) s N)) volume 0 (signH row N) := (hITermSS i j hij).2
    have hEqInt : (∫ u in (0 : ℝ)..(signH row N), fTSi u) =
        (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => sourceRow α χ row N i j Z) Z
            ∂(productLaw (lawN N) s N)) +
        (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) := by
      rw [m7sc_intervalIntegral_congr_Icc hh0 hEq, intervalIntegral.integral_add hIntSrc hIntSJ]
    rw [hEqInt]
    have hSrcU := m7sc_sourceRow_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (η0 := η0) (C := Cm1u * Cs) hrow hN1 (mul_nonneg hCm1u0 hCs0)
      (fun u hu => m7sc_sourceRow_term_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (η0 := η0) hχ hrow hN1 hij hu
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        hSrcMeas_i hSrcIndep_i hSrc0_i hSrcInt_i Cm1u Cs hCm1u0 hCs0 hη0nn
        (hM1uN i j hij u hu (fun Z => sourceRow α χ row N i j Z)
          hSrcMeas_i hSrcIndep_i hSrc0_i hSrcInt_i)
        (hSrcN i j hij).2)
    have hSJU := m7sc_softJ_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (C0 := C0) (η0 := η0) (C := Cm1u * Cbg) hrow hN1 (mul_nonneg hCm1u0 hCbg0)
      (fun u hu => m7sc_softJ_term_le_gen (lawN := lawN) hχ hrow hN1 hu
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        hSJ0_i hSJInt_i Cm1u Cbg hCm1u0 hCbg0 hη0nn
        (hM1uN i j hij u hu (fun Z => softJ α f χ row N flow.Φ s n i j Z C0)
          hSJMeas_i hSJIndep_i hSJ0_i hSJInt_i)
        (hRbgN i j hij).2)
    have hSrcU' : (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => sourceRow α χ row N i j Z) Z
          ∂(productLaw (lawN N) s N)) ≤ Bsrc := by
      have := hSrcU
      dsimp [Bsrc, m7sc_pairBsrc]
      simpa [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, mul_assoc, mul_left_comm, mul_comm] using this
    have hSJU' : (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
          ∂(productLaw (lawN N) s N)) ≤ Bsoft := by
      have := hSJU
      dsimp [Bsoft, br, m7sc_pairBsoft, m7sc_pairBr]
      simpa [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, mul_assoc, mul_left_comm, mul_comm] using this
    linarith
  
  have hTBi_split : (∫ u in (0 : ℝ)..(signH row N), fTBi u) ≤ Bbare := by
    obtain ⟨ci, cj, hci0, hcibd, hciind, hcimeas, hciint, hcidecomp,
      hcj0, hcjbd, hcjind, hcjmeas, hcjint, hcjdecomp⟩ := hBareN i j hij
    let bound : ℝ := Cbare * (N : ℝ) ^ η0 / (N : ℝ)
    have hbound0 : 0 ≤ bound := by
      have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
      dsimp [bound]
      exact div_nonneg (mul_nonneg hCbare0 hNp) (by positivity)
    have hM1w_i : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), ∀ p : Fin N, p ≠ j →
        Integrable (fun Z : Config N =>
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - position (Z p))‖ *
            bareWeight ci bound j p Z) (productLaw (lawN N) s N) ∧
        (∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ‖rieszKernel α (position (Z j) - position (Z p))‖ *
              bareWeight ci bound j p Z
            ∂(productLaw (lawN N) s N)) ≤
          Cm1w * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            (∫ Z : Config N, bareWeight ci bound j p Z ∂(productLaw (lawN N) s N)) := by
      intro u hu p hp
      have hζ : ∀ (W : Config N) (z : Phase),
          (fun Z : Config N => position (Z p)) (Function.update W j z) =
            (fun Z : Config N => position (Z p)) W := by
        intro W z
        dsimp
        simp [Function.update, hp]
      have hgmeas := m7sc_bareWeight_measurable ci bound j p hcimeas
      have hgind : ∀ (W : Config N) (z : Phase),
          bareWeight ci bound j p (Function.update W j z) =
            bareWeight ci bound j p W :=
        m7sc_bareWeight_indep ci bound j p hciind
      have hg0 : ∀ Z : Config N, 0 ≤ bareWeight ci bound j p Z :=
        fun Z => (m7sc_bareWeight_mem_Icc ci bound j p Z (hci0 Z) hbound0).1
      have hgint : Integrable (fun Z : Config N => bareWeight ci bound j p Z)
          (productLaw (lawN N) s N) :=
        m7sc_bareWeight_integrable_gen (lawN := lawN) hprob bound j p hci0 hcimeas hbound0
      have hm := hM1wN i j hij u hu (fun Z : Config N => position (Z p))
        hζ (measurable_fst.comp (measurable_pi_apply p)) (fun Z => bareWeight ci bound j p Z) hgmeas hgind hg0 hgint
      exact hm
    have hInnerBareI : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw (lawN N) s N)) ≤
        Cm1w * Cbare * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
      intro u hu
      exact m7sc_bare_term_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (η0 := η0) (C0 := C0) hχ hrow hN1 hij hu hprob
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        ci Cbare hCbare0 hη0nn hci0 hcibd hciind hcimeas hcidecomp
        Cm1w hCm1w0 (hM1w_i u hu)
    have hTBU := m7sc_bare_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (C0 := C0) (η0 := η0) (η1 := η1) (C := Cm1w * Cbare) (Cr := Cr)
      hrow hN1 (mul_nonneg hCm1w0 hCbare0) hCr0 hInnerBareI hRpowN
    have hTB_eq : Cm1w * Cbare * Cr * (N : ℝ) ^ (2 * η0 + η1) *
        signRstar row N ^ (row.d : ℝ) * (signH row N) ^ (row.d : ℝ) / (N : ℝ) = Bbare := by
      dsimp [Bbare, m7sc_pairBbare]
    rw [hTB_eq] at hTBU
    exact hTBU
  
  have hTBj_split : (∫ u in (0 : ℝ)..(signH row N), fTBj u) ≤ Bbare := by
    obtain ⟨ci, cj, hci0, hcibd, hciind, hcimeas, hciint, hcidecomp,
      hcj0, hcjbd, hcjind, hcjmeas, hcjint, hcjdecomp⟩ := hBareN i j hij
    let bound : ℝ := Cbare * (N : ℝ) ^ η0 / (N : ℝ)
    have hbound0 : 0 ≤ bound := by
      have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
      dsimp [bound]
      exact div_nonneg (mul_nonneg hCbare0 hNp) (by positivity)
    have hM1w_j : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), ∀ p : Fin N, p ≠ i →
        Integrable (fun Z : Config N =>
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N j i u Z) *
            ‖rieszKernel α (position (Z i) - position (Z p))‖ *
            bareWeight cj bound i p Z) (productLaw (lawN N) s N) ∧
        (∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N j i u Z) *
              ‖rieszKernel α (position (Z i) - position (Z p))‖ *
              bareWeight cj bound i p Z
            ∂(productLaw (lawN N) s N)) ≤
          Cm1w * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            (∫ Z : Config N, bareWeight cj bound i p Z ∂(productLaw (lawN N) s N)) := by
      intro u hu p hp
      have hζ : ∀ (W : Config N) (z : Phase),
          (fun Z : Config N => position (Z p)) (Function.update W i z) =
            (fun Z : Config N => position (Z p)) W := by
        intro W z
        dsimp
        simp [Function.update, hp]
      have hgmeas := m7sc_bareWeight_measurable cj bound i p hcjmeas
      have hgind : ∀ (W : Config N) (z : Phase),
          bareWeight cj bound i p (Function.update W i z) =
            bareWeight cj bound i p W :=
        m7sc_bareWeight_indep cj bound i p hcjind
      have hg0 : ∀ Z : Config N, 0 ≤ bareWeight cj bound i p Z :=
        fun Z => (m7sc_bareWeight_mem_Icc cj bound i p Z (hcj0 Z) hbound0).1
      have hgint : Integrable (fun Z : Config N => bareWeight cj bound i p Z)
          (productLaw (lawN N) s N) :=
        m7sc_bareWeight_integrable_gen (lawN := lawN) hprob bound i p hcj0 hcjmeas hbound0
      have hm := hM1wN j i (Ne.symm hij) u hu (fun Z : Config N => position (Z p))
        hζ (measurable_fst.comp (measurable_pi_apply p)) (fun Z => bareWeight cj bound i p Z) hgmeas hgind hg0 hgint
      exact hm
    have hInnerBareJ0 : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N j i Z) *
              (derivFactor row N u (predRelPos χ row flow n s N j i u Z) *
                trpredBare α f χ row N flow.Φ s n j i Z C0))
          ∂(productLaw (lawN N) s N)) ≤
        Cm1w * Cbare * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
      intro u hu
      exact m7sc_bare_term_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i)
        (u := u) (η0 := η0) (C0 := C0) hχ hrow hN1 (Ne.symm hij) hu hprob
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        cj Cbare hCbare0 hη0nn hcj0 hcjbd hcjind hcjmeas hcjdecomp
        Cm1w hCm1w0 (hM1w_j u hu)
    have hcongr : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        fTBj u = ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
          (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z
          ∂(productLaw (lawN N) s N) := by
      intro u hu
      dsimp [fTBj]
      exact m7sc_integral_goodTerm_swap_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (A := fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)
        ((hBareIntN i j hij u hu).2)
    have hint_eq : (∫ u in (0 : ℝ)..(signH row N), fTBj u) =
        ∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
            (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N) :=
      m7sc_intervalIntegral_congr_Icc hh0 hcongr
    rw [hint_eq]
    have hTBU := m7sc_bare_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i)
      (C0 := C0) (η0 := η0) (η1 := η1) (C := Cm1w * Cbare) (Cr := Cr)
      hrow hN1 (mul_nonneg hCm1w0 hCbare0) hCr0 hInnerBareJ0 hRpowN
    have hTB_eq : Cm1w * Cbare * Cr * (N : ℝ) ^ (2 * η0 + η1) *
        signRstar row N ^ (row.d : ℝ) * (signH row N) ^ (row.d : ℝ) / (N : ℝ) = Bbare := by
      dsimp [Bbare, m7sc_pairBbare]
    rw [hTB_eq] at hTBU
    exact hTBU
  
  have hTSj_split : (∫ u in (0 : ℝ)..(signH row N), fTSj u) ≤ Bsrc + Bsoft := by
    have hEq : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        fTSj u = (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
            (fun Z => sourceRow α χ row N j i Z) Z ∂(productLaw (lawN N) s N)) +
          (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
            (fun Z => softJ α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N)) := by
      intro u hu
      dsimp [fTSj]
      have hm1_tsj0 := hM1uN j i (Ne.symm hij) u hu
        (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)
        hTSMeas_j hTSIndep_j hTS0_j hTSInt_j
      have hm1_tsj : Integrable (fun Z : Config N =>
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredSoft α f χ row N flow.Φ s n j i Z C0) (productLaw (lawN N) s N) := by
        refine hm1_tsj0.1.congr (Filter.Eventually.of_forall fun Z => ?_)
        dsimp only
        rw [m7sc_derivFactor_swap (f := f) (χ := χ) row flow n s N i j u Z]
      have hIntTSj_u : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0))
          (productLaw (lawN N) s N) :=
        m7sc_integrable_cutoff_mul_gen (lawN := lawN) hgoodmeas (hIn.measurable_D N s i j u)
          (hIn.measurable_cutoff N i j u)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).1)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).2)
          (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
          hTSMeas_j hTS0_j hm1_tsj
      rw [m7sc_integral_goodTerm_swap_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
        (u := u) (A := fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0)
        hIntTSj_u]
      have hfun : (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n j i Z C0) =
          fun Z => sourceRow α χ row N j i Z +
            softJ α f χ row N flow.Φ s n j i Z C0 := by
        funext Z
        rw [trpredSoft_eq_sourceRow_add_softJ]
      have h1 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
          (fun Z => sourceRow α χ row N j i Z)) (productLaw (lawN N) s N) := by
        have hm1 := hM1uN j i (Ne.symm hij) u hu (fun Z => sourceRow α χ row N j i Z)
          hSrcMeas_j hSrcIndep_j hSrc0_j hSrcInt_j
        exact m7sc_integrable_cutoff_mul_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ) (row := row)
          (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i) (u := u)
          hgoodmeas (hIn.measurable_D N s j i u) (hIn.measurable_cutoff N j i u)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 j i Z).1)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 j i Z).2)
          (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
          hSrcMeas_j hSrc0_j hm1.1
      have h2 : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
          (fun Z => softJ α f χ row N flow.Φ s n j i Z C0)) (productLaw (lawN N) s N) := by
        have hm1 := hM1uN j i (Ne.symm hij) u hu
          (fun Z => softJ α f χ row N flow.Φ s n j i Z C0)
          hSJMeas_j hSJIndep_j hSJ0_j hSJInt_j
        exact m7sc_integrable_cutoff_mul_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ) (row := row)
          (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i) (u := u)
          hgoodmeas (hIn.measurable_D N s j i u) (hIn.measurable_cutoff N j i u)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 j i Z).1)
          (fun Z => (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 j i Z).2)
          (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
          hSJMeas_j hSJ0_j hm1.1
      rw [hfun]
      exact m7sc_integral_goodTerm_add_gen (lawN := lawN) h1 h2
    have hIntSrc_j : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u (fun Z => sourceRow α χ row N j i Z) Z
          ∂(productLaw (lawN N) s N)) volume 0 (signH row N) :=
      (hITermSS j i (Ne.symm hij)).1
    have hIntSJ_j : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
          (fun Z => softJ α f χ row N flow.Φ s n j i Z C0) Z
          ∂(productLaw (lawN N) s N)) volume 0 (signH row N) :=
      (hITermSS j i (Ne.symm hij)).2
    have hEqInt : (∫ u in (0 : ℝ)..(signH row N), fTSj u) =
        (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u (fun Z => sourceRow α χ row N j i Z) Z
            ∂(productLaw (lawN N) s N)) +
        (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
            (fun Z => softJ α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N)) := by
      rw [m7sc_intervalIntegral_congr_Icc hh0 hEq, intervalIntegral.integral_add hIntSrc_j hIntSJ_j]
    rw [hEqInt]
    have hSrcU_j := m7sc_sourceRow_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i)
      (η0 := η0) (C := Cm1u * Cs) hrow hN1 (mul_nonneg hCm1u0 hCs0)
      (fun u hu => m7sc_sourceRow_term_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i)
        (u := u) (η0 := η0) hχ hrow hN1 (Ne.symm hij) hu
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        hSrcMeas_j hSrcIndep_j hSrc0_j hSrcInt_j Cm1u Cs hCm1u0 hCs0 hη0nn
        (hM1uN j i (Ne.symm hij) u hu (fun Z => sourceRow α χ row N j i Z)
          hSrcMeas_j hSrcIndep_j hSrc0_j hSrcInt_j)
        (hSrcN j i (Ne.symm hij)).2)
    have hSJU_j := m7sc_softJ_uIntegral_le_gen (lawN := lawN) (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := j) (j := i)
      (C0 := C0) (η0 := η0) (C := Cm1u * Cbg) hrow hN1 (mul_nonneg hCm1u0 hCbg0)
      (fun u hu => m7sc_softJ_term_le_gen (lawN := lawN) hχ hrow hN1 hu
        (fun Z => derivFactor_nonneg (row := row) hN1 hu.1 _)
        hSJ0_j hSJInt_j Cm1u Cbg hCm1u0 hCbg0 hη0nn
        (hM1uN j i (Ne.symm hij) u hu (fun Z => softJ α f χ row N flow.Φ s n j i Z C0)
          hSJMeas_j hSJIndep_j hSJ0_j hSJInt_j)
        (hRbgN j i (Ne.symm hij)).2)
    have hSrcU_j' : (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u (fun Z => sourceRow α χ row N j i Z) Z
          ∂(productLaw (lawN N) s N)) ≤ Bsrc := by
      have := hSrcU_j
      dsimp [Bsrc, m7sc_pairBsrc]
      simpa [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, mul_assoc, mul_left_comm, mul_comm] using this
    have hSJU_j' : (∫ u in (0 : ℝ)..(signH row N), ∫ Z : Config N,
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u
          (fun Z => softJ α f χ row N flow.Φ s n j i Z C0) Z
          ∂(productLaw (lawN N) s N)) ≤ Bsoft := by
      have := hSJU_j
      dsimp [Bsoft, br, m7sc_pairBsoft, m7sc_pairBr]
      simpa [RieszChaos.ProofsB.S11RowMigrate.goodTermRow, mul_assoc, mul_left_comm, mul_comm] using this
    linarith
  have hsum4 : (∫ u in (0 : ℝ)..(signH row N), fTSi u) +
      (∫ u in (0 : ℝ)..(signH row N), fTBi u) +
      (∫ u in (0 : ℝ)..(signH row N), fTSj u) +
      (∫ u in (0 : ℝ)..(signH row N), fTBj u) ≤
      2 * (Bsrc + Bsoft + Bbare) := by
    linarith [hTSi_split, hTBi_split, hTSj_split, hTBj_split]
  calc (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
          ∂(productLaw (lawN N) s N))
      ≤ ∫ u in (0 : ℝ)..(signH row N),
          Cdet * (Ctr * (fTSi u + fTBi u + fTSj u + fTBj u) + fTiny u) := hstep_int
    _ = Cdet * (Ctr * ((∫ u in (0 : ℝ)..(signH row N), fTSi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBi u) +
          (∫ u in (0 : ℝ)..(signH row N), fTSj u) +
          (∫ u in (0 : ℝ)..(signH row N), fTBj u)) +
        (∫ u in (0 : ℝ)..(signH row N), fTiny u)) := hval
    _ ≤ Cdet * (2 * Ctr * (Bsrc + Bsoft + Bbare) +
        (∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
            ∂(productLaw (lawN N) s N))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCdet0
      dsimp only [Bsrc, Bsoft, Bbare, η0, η1]
      nlinarith [hsum4, hCtr0]

end RieszChaos.ProofsB.S11
