module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11Pair
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM7ScoreInput
public import RieszChaos.ProofsB.TwoLaw.M7ScorePairS11PairCore01
public import RieszChaos.ProofsB.TwoLaw.M7ScoreScorePartsRow

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11Pair`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

theorem m7sc_transcostGoodPart_starbound_gen {symA : ℕ → ℝ → Phase → Pos} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0)
    (hIn : M7ScoreInput_gen lawN symA α T f χ row flow n C0)
    (hLT : GLT symA α T f χ row flow n) :
    ∀ η : ℝ, 0 < η → ∃ Ctot : ℝ, 0 ≤ Ctot ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N‖ ≤
          Ctot * (N : ℝ) ^ η * ‖transcostBound row N‖ := by
  intro η hη
  let η0 : ℝ := η / 4
  let η1 : ℝ := η / 2
  obtain ⟨Ctr, hCtr0, Cdet, Cm1u, Cm1w, Cs, Cbg, Cbare, Cr,
    hCdet0, hCm1u0, hCm1w0, hCs0, hCbg0, hCbare0, hCr0, hpair_ev⟩ :=
    m7sc_transcost_pair_eventually_gen hbase hframe hχ hrow hα hd hC0 hIn hLT η hη
  let C4 : ℝ := 2 * Ctr
  have hC40 : 0 ≤ C4 := by dsimp [C4]; positivity
  obtain ⟨Ctiny, hCtiny0, hTiny_ev⟩ := hIn.tiny_delta η hη
  let K : ℝ := 1640 * Cm1u * Cs + 2 * Cm1u * Cbg + Cm1w * Cbare * Cr
  have hK0 : 0 ≤ K := by
    dsimp [K]
    refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm1u0) hCs0)
      (mul_nonneg (mul_nonneg (by norm_num) hCm1u0) hCbg0)) ?_
    exact mul_nonneg (mul_nonneg hCm1w0 hCbare0) hCr0
  let Ctot : ℝ := Cdet * (C4 * K + Ctiny)
  have hCtot0 : 0 ≤ Ctot :=
    mul_nonneg hCdet0 (add_nonneg (mul_nonneg hC40 hK0) hCtiny0)
  refine ⟨Ctot, hCtot0, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hpair_ev, hTiny_ev]
    with N hN1 hpairU hTinyU
  intro s hs
  have hpairN := hpairU s hs
  have hTinyN := hTinyU s hs
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hRd0 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg (lengthScale_pos (row.Rstar : ℝ) hN1).le _
  have hBd0 : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN1).le _
  have hHd0 : 0 ≤ (signH row N) ^ (row.d : ℝ) :=
    Real.rpow_nonneg hh0 _
  have hbr0 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (signBPrime_pos' row hN1).le _)
    have h2 : 0 ≤ (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (by positivity) hBd0
    have h3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  let br : ℝ := m7sc_pairBr row N
  have hbr0' : 0 ≤ br := by dsimp [br, m7sc_pairBr]; exact hbr0
  let Bsrc : ℝ := m7sc_pairBsrc row N η0 Cm1u Cs
  let Bsoft : ℝ := m7sc_pairBsoft row N η0 Cm1u Cbg
  let Bbare : ℝ := m7sc_pairBbare row N η0 η1 Cm1w Cbare Cr
  have hBsrc0 : 0 ≤ Bsrc := by
    dsimp [Bsrc, m7sc_pairBsrc]
    have hm2 : 0 ≤ signm row N ^ 2 := sq_nonneg _
    positivity
  have hBsoft0 : 0 ≤ Bsoft := by dsimp [Bsoft, m7sc_pairBsoft, m7sc_pairBr]; positivity
  have hBbare0 : 0 ≤ Bbare := by dsimp [Bbare, m7sc_pairBbare]; positivity
  let tinySeq : ℝ := (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z ∂(productLaw (lawN N) s N)
  have hTB_nonneg : 0 ≤ transcostBound row N := by
    unfold transcostBound
    refine mul_nonneg hRd0 (add_nonneg (add_nonneg hHd0 ?_) ?_)
    · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hBd0
    · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hbr0
  have hTinyBd : tinySeq ≤ Ctiny * (N : ℝ) ^ η * transcostBound row N := by
    have hnorm := hTinyN
    rw [Real.norm_eq_abs, abs_of_nonneg ?_, Real.norm_eq_abs, abs_of_nonneg hTB_nonneg] at hnorm
    · exact hnorm
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      refine Finset.sum_nonneg fun j _ => ?_
      refine intervalIntegral.integral_nonneg hh0 fun u hu => ?_
      exact integral_nonneg fun Z =>
        m7sc_goodTinyTerm_nonneg (row := row) hrow hN1 hu Z
  
  let I : Fin N → Fin N → ℝ := fun i j =>
    ∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
        ∂(productLaw (lawN N) s N)
  let TinySum : ℝ := ∑ i : Fin N,
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z ∂(productLaw (lawN N) s N)
  let S : ℝ := ∑ i : Fin N,
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (1 : ℝ)
  let Bsum : ℝ := Bsrc + Bsoft + Bbare
  have hGood_eq : m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), I i j := by
    unfold m7sc_scoreGoodPartRow_gen
    dsimp [I]
  have hTinySeq_eq : tinySeq = (1 / (N : ℝ)) * TinySum := by
    dsimp [tinySeq, TinySum]
  have hsumI : ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), I i j ≤
      Cdet * (C4 * Bsum * S + TinySum) := by
    have hstep : ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), I i j ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          Cdet * (C4 * (Bsrc + Bsoft + Bbare) +
            ∫ u in (0 : ℝ)..(signH row N),
              ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                ∂(productLaw (lawN N) s N)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hijlt : i < j := (Finset.mem_filter.mp hj).2
      exact hpairN i j (ne_of_lt hijlt)
    refine le_trans hstep ?_
    have halg : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          Cdet * (C4 * (Bsrc + Bsoft + Bbare) +
            ∫ u in (0 : ℝ)..(signH row N),
              ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                ∂(productLaw (lawN N) s N))) =
        Cdet * (C4 * Bsum * S + TinySum) := by
      dsimp [Bsum, S, TinySum]
      calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            Cdet * (C4 * (Bsrc + Bsoft + Bbare) +
              ∫ u in (0 : ℝ)..(signH row N),
                ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                  ∂(productLaw (lawN N) s N)))
          = ∑ i : Fin N, Cdet * ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              (C4 * (Bsrc + Bsoft + Bbare) +
                ∫ u in (0 : ℝ)..(signH row N),
                  ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                    ∂(productLaw (lawN N) s N)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
        _ = Cdet * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
              (C4 * (Bsrc + Bsoft + Bbare) +
                ∫ u in (0 : ℝ)..(signH row N),
                  ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                    ∂(productLaw (lawN N) s N)) := by
              rw [Finset.mul_sum]
        _ = Cdet * (C4 * (Bsrc + Bsoft + Bbare) * S + TinySum) := by
              congr 1
              have hadd : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                    (C4 * (Bsrc + Bsoft + Bbare) +
                      ∫ u in (0 : ℝ)..(signH row N),
                        ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                          ∂(productLaw (lawN N) s N))) =
                  (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                      (C4 * (Bsrc + Bsoft + Bbare))) +
                    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                      ∫ u in (0 : ℝ)..(signH row N),
                        ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow α T f χ row flow n s N i j u Z
                          ∂(productLaw (lawN N) s N)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_add_distrib]
              rw [hadd]
              have hconst : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
                    (C4 * (Bsrc + Bsoft + Bbare))) =
                  (C4 * (Bsrc + Bsoft + Bbare)) * S := by
                dsimp [S]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hconst]
    exact le_of_eq halg
  have hS_le : S ≤ (N : ℝ) * (N : ℝ) := by
    dsimp [S]
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (1 : ℝ))
        ≤ ∑ i : Fin N, (N : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcard : (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N := by
            calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
              _ = N := by simp
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
      _ = (N : ℝ) * (N : ℝ) := by simp
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hSdiv : S / (N : ℝ) ≤ (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    simpa [mul_comm] using hS_le
  have hNBsum : (N : ℝ) * Bsum ≤ K * (N : ℝ) ^ η * transcostBound row N := by
    let T1 : ℝ := signRstar row N ^ (row.d : ℝ) * (signH row N) ^ (row.d : ℝ)
    let T2 : ℝ := signRstar row N ^ (row.d : ℝ) *
      ((N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)))
    let T3 : ℝ := signRstar row N ^ (row.d : ℝ) *
      ((N : ℝ) * (signH row N) ^ 2 * br)
    have hT1nn : 0 ≤ T1 := by dsimp [T1]; exact mul_nonneg hRd0 hHd0
    have hT2nn : 0 ≤ T2 := by
      dsimp [T2]
      exact mul_nonneg hRd0 (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hBd0)
    have hT3nn : 0 ≤ T3 := by
      dsimp [T3]
      exact mul_nonneg hRd0 (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hbr0')
    have hTB_eq : transcostBound row N = T1 + T2 + T3 := by
      unfold transcostBound
      dsimp [T1, T2, T3, br, m7sc_pairBr]
      rw [show (N : ℝ) * signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ)) =
          (N : ℝ) * (signm row N ^ 2 * signB row N ^ (1 + (row.d : ℝ))) from by ring]
      ring
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (by positivity) _
    have hpow_le : (N : ℝ) ^ (2 * η0) ≤ (N : ℝ) ^ η := by
      refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
      dsimp [η0]
      linarith
    have hpow_split : (N : ℝ) ^ (2 * η0 + η1) = (N : ℝ) ^ η := by
      congr 1
      dsimp [η0, η1]
      ring
    have hKnn : 0 ≤ K := hK0
    have hKsrc_le : 1640 * Cm1u * Cs ≤ K := by
      dsimp [K]
      have h1 : 0 ≤ 2 * Cm1u * Cbg := by positivity
      have h2 : 0 ≤ Cm1w * Cbare * Cr := by positivity
      linarith
    have hKsoft_le : 2 * Cm1u * Cbg ≤ K := by
      dsimp [K]
      have h1 : 0 ≤ 1640 * Cm1u * Cs := by positivity
      have h2 : 0 ≤ Cm1w * Cbare * Cr := by positivity
      linarith
    have hKbare_le : Cm1w * Cbare * Cr ≤ K := by
      dsimp [K]
      have h1 : 0 ≤ 1640 * Cm1u * Cs := by positivity
      have h2 : 0 ≤ 2 * Cm1u * Cbg := by positivity
      linarith
    have hNBsrc : (N : ℝ) * Bsrc ≤ (1640 * Cm1u * Cs) * (N : ℝ) ^ η * T2 := by
      have heq : (N : ℝ) * Bsrc =
          ((1640 * Cm1u * Cs) * T2) * (N : ℝ) ^ (2 * η0) := by
        dsimp [Bsrc, m7sc_pairBsrc, T2]
        ring
      rw [heq]
      calc ((1640 * Cm1u * Cs) * T2) * (N : ℝ) ^ (2 * η0)
          ≤ ((1640 * Cm1u * Cs) * T2) * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by positivity) hT2nn)
        _ = (1640 * Cm1u * Cs) * (N : ℝ) ^ η * T2 := by ring
    have hNBsoft : (N : ℝ) * Bsoft ≤ (2 * Cm1u * Cbg) * (N : ℝ) ^ η * T3 := by
      have heq : (N : ℝ) * Bsoft =
          ((2 * Cm1u * Cbg) * T3) * (N : ℝ) ^ (2 * η0) := by
        dsimp [Bsoft, m7sc_pairBsoft, m7sc_pairBr, br, T3]
        ring
      rw [heq]
      calc ((2 * Cm1u * Cbg) * T3) * (N : ℝ) ^ (2 * η0)
          ≤ ((2 * Cm1u * Cbg) * T3) * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (by positivity) hT3nn)
        _ = (2 * Cm1u * Cbg) * (N : ℝ) ^ η * T3 := by ring
    have hNBbare : (N : ℝ) * Bbare = (Cm1w * Cbare * Cr) * (N : ℝ) ^ η * T1 := by
      dsimp [Bbare, m7sc_pairBbare, T1]
      rw [← hpow_split]
      field_simp [hNpos.ne']
    have hT2_le : T2 ≤ transcostBound row N := by
      rw [hTB_eq]
      linarith
    have hT3_le : T3 ≤ transcostBound row N := by
      rw [hTB_eq]
      linarith
    have hT1_le : T1 ≤ transcostBound row N := by
      rw [hTB_eq]
      linarith
    have hKsrc_nn : 0 ≤ 1640 * Cm1u * Cs := by positivity
    have hKsoft_nn : 0 ≤ 2 * Cm1u * Cbg := by positivity
    have hKbare_nn : 0 ≤ Cm1w * Cbare * Cr := by positivity
    have hterm1 : (1640 * Cm1u * Cs) * (N : ℝ) ^ η * T2 ≤
        (1640 * Cm1u * Cs) * (N : ℝ) ^ η * transcostBound row N :=
      mul_le_mul_of_nonneg_left hT2_le (mul_nonneg hKsrc_nn hNη0)
    have hterm2 : (2 * Cm1u * Cbg) * (N : ℝ) ^ η * T3 ≤
        (2 * Cm1u * Cbg) * (N : ℝ) ^ η * transcostBound row N :=
      mul_le_mul_of_nonneg_left hT3_le (mul_nonneg hKsoft_nn hNη0)
    have hterm3 : (Cm1w * Cbare * Cr) * (N : ℝ) ^ η * T1 ≤
        (Cm1w * Cbare * Cr) * (N : ℝ) ^ η * transcostBound row N :=
      mul_le_mul_of_nonneg_left hT1_le (mul_nonneg hKbare_nn hNη0)
    have hNBsum_eq : (N : ℝ) * Bsum =
        (N : ℝ) * Bsrc + (N : ℝ) * Bsoft + (N : ℝ) * Bbare := by
      dsimp [Bsum]; ring
    have hsum_rhs : (N : ℝ) * Bsrc + (N : ℝ) * Bsoft + (N : ℝ) * Bbare ≤
        ((1640 * Cm1u * Cs) + (2 * Cm1u * Cbg) + (Cm1w * Cbare * Cr)) *
          (N : ℝ) ^ η * transcostBound row N := by
      linarith [hNBsrc, hNBsoft, hNBbare, hterm1, hterm2, hterm3]
    rw [hNBsum_eq]
    simpa [K] using hsum_rhs
  have hBsum0 : 0 ≤ Bsum := by dsimp [Bsum]; positivity
  calc ‖m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N‖
      = m7sc_scoreGoodPartRow_gen lawN symA α T f χ row flow n s N := by
        rw [Real.norm_eq_abs, abs_of_nonneg ?_]
        unfold m7sc_scoreGoodPartRow_gen
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
        refine Finset.sum_nonneg fun j _ => ?_
        refine intervalIntegral.integral_nonneg hh0 fun u hu => ?_
        exact integral_nonneg fun Z => by
          refine mul_nonneg (goodIndRow_mem_Icc (row := row) Z).1 ?_
          exact mul_nonneg (m7sc_oneMinus_mem_Icc hχ row hN1 hu.1 i j Z).1 (abs_nonneg _)
    _ = (1 / (N : ℝ)) * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), I i j := hGood_eq
    _ ≤ (1 / (N : ℝ)) * (Cdet * (C4 * Bsum * S + TinySum)) :=
        mul_le_mul_of_nonneg_left hsumI (by positivity)
    _ = Cdet * (C4 * Bsum * (S / (N : ℝ)) + tinySeq) := by
        rw [hTinySeq_eq]
        field_simp [hNpos.ne']
    _ ≤ Cdet * (C4 * Bsum * (N : ℝ) + tinySeq) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet0
        have h4B : 0 ≤ C4 * Bsum := by positivity
        have hmul := mul_le_mul_of_nonneg_left hSdiv h4B
        linarith
    _ = Cdet * (C4 * ((N : ℝ) * Bsum) + tinySeq) := by ring
    _ ≤ Cdet * (C4 * (K * (N : ℝ) ^ η * transcostBound row N) +
          Ctiny * (N : ℝ) ^ η * transcostBound row N) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet0
        have hmul := mul_le_mul_of_nonneg_left hNBsum hC40
        linarith [hTinyBd]
    _ = Ctot * (N : ℝ) ^ η * transcostBound row N := by
        dsimp [Ctot]
        ring
    _ = Ctot * (N : ℝ) ^ η * ‖transcostBound row N‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hTB_nonneg]
end RieszChaos.ProofsB.S11
