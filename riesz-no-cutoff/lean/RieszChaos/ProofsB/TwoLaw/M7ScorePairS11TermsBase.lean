module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11TermsBase

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11TermsBase`:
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

lemma m7sc_sourceRow_term_le_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hij : i ≠ j) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (hSrcMeas : Measurable (fun Z : Config N => sourceRow α χ row N i j Z))
    (hSrcIndep : ∀ (W : Config N) (z : Phase),
      sourceRow α χ row N i j (Function.update W j z) = sourceRow α χ row N i j W)
    (hSrc0 : ∀ Z, 0 ≤ sourceRow α χ row N i j Z)
    (hSrcInt : Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
      (productLaw (lawN N) s N))
    (Cm Cs : ℝ) (hCm0 : 0 ≤ Cm) (hCs0 : 0 ≤ Cs) (hη0 : 0 ≤ η0)
    (hM1 : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          sourceRow α χ row N i j Z) (productLaw (lawN N) s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z
          ∂(productLaw (lawN N) s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N))
    (hSrcBd : (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N)) ≤
      Cs * (N : ℝ) ^ η0 * signB row N ^ (1 + (row.d : ℝ))) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z))
      ∂(productLaw (lawN N) s N)) ≤
    Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
      (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hu40 : 40 * signm row N ≤ u
  · have hzero : ∀ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z)) = 0 := by
      intro Z
      have hcut := rowSource_cutoff_eq_zero (α := α) hχ hrow hN i j Z hu40
      have : (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) = 0 := by
        calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sourceRow α χ row N i j Z)
            = ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                sourceRow α χ row N i j Z) *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) := by ring
          _ = 0 := by rw [hcut, zero_mul]
      rw [this, mul_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero]
    have hRhs0 : 0 ≤ Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
        (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
      have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row hN).le _
      have hBd : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      have hNpow : 0 ≤ (N : ℝ) ^ (2 * η0) := Real.rpow_nonneg (by positivity) _
      have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
      have hind : 0 ≤ (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      positivity
    exact hRhs0
  · push Not at hu40
    have hle40 : u ≤ 40 * signm row N := le_of_lt hu40
    have hind : (if u ≤ 40 * signm row N then (1 : ℝ) else 0) = 1 := ite_eq_left hle40
    rw [hind, mul_one]
    
    have hdom : ∀ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z)) ≤
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) := by
      intro Z
      have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow) (s := s) (N := N) Z
      have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hD := hDnn Z
      have hS := hSrc0 Z
      have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          sourceRow α χ row N i j Z := mul_nonneg hD hS
      have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) ≤
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z :=
        mul_le_of_le_one_left hprod ho.2
      exact mul_le_mul_of_nonneg_left hmul hg.1
    have hmaj0 : ∀ Z : Config N,
        0 ≤ goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z) := by
      intro Z
      exact mul_nonneg (goodIndRow_mem_Icc Z).1 (mul_nonneg (hDnn Z) (hSrc0 Z))
    have hstep : (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z))
        ∂(productLaw (lawN N) s N)) ≤
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z) ∂(productLaw (lawN N) s N) := by
      refine integral_le_of_pointwise_le hdom hmaj0 ?_
      have := hM1.1
      refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
      ring
    have hM1' : (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N) := hM1.2
    have hstep2 : (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z) ∂(productLaw (lawN N) s N)) =
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun Z => ?_))
      ring
    have hstep3 := le_trans (le_trans hstep (le_of_eq hstep2)) hM1'
    have hRpos : 0 ≤ (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw (lawN N) s N)) :=
      integral_nonneg (fun Z => hSrc0 Z)
    have hCmN : 0 ≤ Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
        signRstar row N ^ (row.d : ℝ) := by
      have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
        Real.rpow_nonneg (signRstar_pos row hN).le _
      have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
      have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
      positivity
    have hstep4 := le_trans hstep3 (mul_le_mul_of_nonneg_left hSrcBd hCmN)
    have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
      rw [← Real.rpow_add hNpos]
      congr 1; ring
    calc (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sourceRow α χ row N i j Z)) ∂(productLaw (lawN N) s N))
        ≤ (Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
            signRstar row N ^ (row.d : ℝ)) *
            (Cs * (N : ℝ) ^ η0 * signB row N ^ (1 + (row.d : ℝ))) := hstep4
      _ = Cm * Cs * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
            (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) := by
          rw [← hpow_eq]; ring

lemma m7sc_softJ_term_le_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ} {C0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (hSJ0 : ∀ Z : Config N, 0 ≤ softJ α f χ row N flow.Φ s n i j Z C0)
    (hSJint : Integrable (fun Z : Config N => softJ α f χ row N flow.Φ s n i j Z C0)
      (productLaw (lawN N) s N))
    (Cm Cb : ℝ) (hCm0 : 0 ≤ Cm) (hCb0 : 0 ≤ Cb) (hη0 : 0 ≤ η0)
    (hM1 : Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) (productLaw (lawN N) s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0
          ∂(productLaw (lawN N) s N)) ≤
        Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) *
          ∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0 ∂(productLaw (lawN N) s N))
    (hSJBd : (∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0
        ∂(productLaw (lawN N) s N)) ≤
      Cb * (N : ℝ) ^ η0 *
        ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
          (N : ℝ)⁻¹)) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw (lawN N) s N)) ≤
    Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (u + signRstar row N) *
      ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
        (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdom : ∀ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0)) ≤
      goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) := by
    intro Z
    have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (s := s) (N := N) Z
    have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
    have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
        softJ α f χ row N flow.Φ s n i j Z C0 :=
      mul_nonneg (hDnn Z) (hSJ0 Z)
    have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) ≤
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0 :=
      mul_le_of_le_one_left hprod ho.2
    exact mul_le_mul_of_nonneg_left hmul hg.1
  have hmaj0 : ∀ Z : Config N,
      0 ≤ goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0) := by
    intro Z
    exact mul_nonneg (goodIndRow_mem_Icc Z).1 (mul_nonneg (hDnn Z) (hSJ0 Z))
  have hstep : (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw (lawN N) s N)) ≤
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0) ∂(productLaw (lawN N) s N) := by
    refine integral_le_of_pointwise_le hdom hmaj0 ?_
    refine hM1.1.congr (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  have hstep2 : (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            softJ α f χ row N flow.Φ s n i j Z C0) ∂(productLaw (lawN N) s N)) =
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          softJ α f χ row N flow.Φ s n i j Z C0 ∂(productLaw (lawN N) s N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun Z => ?_))
    ring
  have hstep3 := le_trans (le_trans hstep (le_of_eq hstep2)) hM1.2
  have hSJpos : 0 ≤ ∫ Z : Config N, softJ α f χ row N flow.Φ s n i j Z C0
      ∂(productLaw (lawN N) s N) := integral_nonneg (fun Z => hSJ0 Z)
  have hCmN : 0 ≤ Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
      signRstar row N ^ (row.d : ℝ) := by
    have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN).le _
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    have hsum : 0 ≤ u + signRstar row N := by linarith [hu.1, (signRstar_pos row hN).le]
    positivity
  have hstep4 := le_trans hstep3 (mul_le_mul_of_nonneg_left hSJBd hCmN)
  have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  calc (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              softJ α f χ row N flow.Φ s n i j Z C0)) ∂(productLaw (lawN N) s N))
      ≤ (Cm * (N : ℝ) ^ η0 * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ)) *
          (Cb * (N : ℝ) ^ η0 *
            ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
              (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
              (N : ℝ)⁻¹)) := hstep4
    _ = Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (u + signRstar row N) *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹) := by
        rw [← hpow_eq]; ring
