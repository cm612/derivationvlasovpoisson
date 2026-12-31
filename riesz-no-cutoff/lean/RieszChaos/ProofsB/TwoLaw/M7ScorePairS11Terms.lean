module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11Terms

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11Terms`:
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

lemma m7sc_bare_term_le_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {η0 : ℝ} {C0 : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hij : i ≠ j) (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hprob : IsProbabilityMeasure (productLaw (lawN N) s N))
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    (ci : Config N → Fin N → ℝ)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb) (hη0 : 0 ≤ η0)
    (hci : ∀ Z p, 0 ≤ ci Z p)
    (hcibd : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      ∑ p : Fin N, ci Z p ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ))
    (hciind : ∀ (W : Config N) (z : Phase) (p : Fin N),
      ci (Function.update W j z) p = ci W p)
    (hcimeas : ∀ p : Fin N, Measurable (fun Z : Config N => ci Z p))
    (hcidecomp : ∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
      trpredBare α f χ row N flow.Φ s n i j Z C0 =
        ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j))
    (Cm : ℝ) (hCm0 : 0 ≤ Cm)
    (hM1w : ∀ p : Fin N, p ≠ j →
      Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - position (Z p))‖ *
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        (productLaw (lawN N) s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - position (Z p))‖ *
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw (lawN N) s N)) ≤
        Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N,
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
            ∂(productLaw (lawN N) s N)) :
    (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw (lawN N) s N)) ≤
    Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
  classical
  haveI := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hbound0 : 0 ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := by
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    positivity
  have hw00 : ∀ p : Fin N, ∀ Z,
      0 ≤ bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z :=
    fun p Z => (m7sc_bareWeight_mem_Icc ci _ j p Z (hci Z) hbound0).1
  have hwb : ∀ p : Fin N, ∀ Z,
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z ≤
        Cb * (N : ℝ) ^ η0 / (N : ℝ) :=
    fun p Z => (m7sc_bareWeight_mem_Icc ci _ j p Z (hci Z) hbound0).2
  have hwmeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) := by
    intro p
    have hsum_meas : Measurable (fun Z : Config N => ∑ q : Fin N, ci Z q) :=
      Finset.measurable_sum _ (fun q _ => hcimeas q)
    by_cases hp : p = j
    · have hzero : (fun Z : Config N =>
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) = fun _ => 0 := by
        funext Z
        unfold bareWeight
        simp [hp]
      rw [hzero]
      exact measurable_const
    · have heq : (fun Z : Config N =>
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) =
          fun Z => if (∑ q : Fin N, ci Z q) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ)
            then ci Z p else 0 := by
        funext Z
        unfold bareWeight
        simp [hp]
      rw [heq]
      exact Measurable.ite (measurableSet_le hsum_meas measurable_const)
        (hcimeas p) measurable_const
  have hwint : ∀ p : Fin N, Integrable (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z) (productLaw (lawN N) s N) := by
    intro p
    refine Integrable.of_bound (μ := productLaw (lawN N) s N) (f := fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
      (hwmeas p).aestronglyMeasurable (Cb * (N : ℝ) ^ η0 / (N : ℝ)) ?_
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (hw00 p Z)]
    exact hwb p Z
  
  let term : Fin N → Config N → ℝ := fun p Z =>
    goodIndRow α T f χ row flow s N Z *
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
      ‖rieszKernel α (position (Z j) - position (Z p))‖ *
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
  have hterm_int : ∀ p : Fin N, Integrable (term p) (productLaw (lawN N) s N) := by
    intro p
    by_cases hp : p = j
    · have hzero : term p = fun _ : Config N => 0 := by
        funext Z
        simp [term, hp, bareWeight, rieszKernel_zero]
      rw [hzero]
      exact integrable_zero _ _ _
    · exact (hM1w p hp).1
  have hterm_nonneg : ∀ p : Fin N, ∀ Z : Config N, 0 ≤ term p Z := by
    intro p Z
    have hgn := (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (s := s) (N := N) Z).1
    have hD := hDnn Z
    have hK := norm_nonneg (rieszKernel α (position (Z j) - position (Z p)))
    exact mul_nonneg (mul_nonneg (mul_nonneg hgn hD) hK) (hw00 p Z)
  
  have hdom : ∀ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0)) ≤
      ∑ p : Fin N, term p Z := by
    intro Z
    by_cases hG : PredictionGoodRow 1 α T f χ row flow s N Z
    · have hdec := hcidecomp Z hG
      have hgood1 : goodIndRow α T f χ row flow s N Z = 1 := by
        simp [goodIndRow, hG]
      have hsumci : (∑ q : Fin N, ci Z q) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := hcibd Z hG
      have hw_eq : ∀ p : Fin N, p ≠ j →
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z = ci Z p := by
        intro p hp
        unfold bareWeight
        classical
        simp [hp, hsumci]
      have ho := m7sc_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
      have hsum_nonneg : 0 ≤ ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := by
        refine Finset.sum_nonneg fun p _ => ?_
        exact mul_nonneg (hci Z p) (norm_nonneg _)
      have hrew : trpredBare α f χ row N flow.Φ s n i j Z C0 =
          ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := hdec
      rw [hrew]
      have hfactor_nonneg : 0 ≤ goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j) := by
        refine mul_nonneg (mul_nonneg (goodIndRow_mem_Icc Z).1 (hDnn Z)) hsum_nonneg
      calc goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)))
          = (1 - transEta χ row N u * switchCij χ row N i j Z) *
              (goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) := by ring
        _ ≤ 1 * (goodIndRow α T f χ row flow s N Z *
                derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) :=
              mul_le_mul_of_nonneg_right ho.2 hfactor_nonneg
        _ = ∑ p : Fin N, term p Z := by
              rw [one_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p = j
              · subst hp
                simp only [term, bareWeight, ite_true, mul_zero]
                simp [wbpKPair, rieszKernel_zero]
              · have hK : wbpKPair α (Z p) (Z j) =
                    ‖rieszKernel α (position (Z j) - position (Z p))‖ := by
                  unfold wbpKPair
                  have hsub : position (Z p) - position (Z j) =
                      -(position (Z j) - position (Z p)) := by abel
                  rw [hsub, rieszKernel_neg, norm_neg]
                simp only [term]
                rw [hw_eq p hp, hK]
                ring
    · have hgood0 : goodIndRow α T f χ row flow s N Z = 0 := by
        simp [goodIndRow, hG]
      rw [hgood0, zero_mul]
      exact Finset.sum_nonneg fun p _ => hterm_nonneg p Z
  
  have hBint : Integrable (fun Z : Config N => ∑ p : Fin N, term p Z)
      (productLaw (lawN N) s N) :=
    integrable_finset_sum' Finset.univ (fun p _ => hterm_int p)
  have hstep1 : (∫ Z : Config N,
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            trpredBare α f χ row N flow.Φ s n i j Z C0))
      ∂(productLaw (lawN N) s N)) ≤
      ∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw (lawN N) s N) :=
    integral_le_of_pointwise_le hdom
      (fun Z => Finset.sum_nonneg fun p _ => hterm_nonneg p Z) hBint
  have hB_eq : (∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw (lawN N) s N)) =
      ∑ p : Fin N, ∫ Z : Config N, term p Z ∂(productLaw (lawN N) s N) :=
    integral_finsetSum Finset.univ (fun p _ => hterm_int p)
  
  have hg_j_zero : (fun Z : Config N =>
      bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j j Z) = fun _ => 0 := by
    funext Z
    unfold bareWeight
    simp
  have hCconst : 0 ≤ Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
      (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
    have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
      Real.rpow_nonneg (signRstar_pos row hN).le _
    have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
    have hAp : 0 ≤ (signA row N + u) ^ (-1 + (row.d : ℝ)) :=
      Real.rpow_nonneg (by linarith [hu.1]) _
    have hNp : 0 ≤ (N : ℝ) ^ η0 := Real.rpow_nonneg (by positivity) _
    positivity
  have hterm : ∀ p : Fin N, (∫ Z : Config N, term p Z ∂(productLaw (lawN N) s N)) ≤
      Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) *
        ∫ Z : Config N,
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw (lawN N) s N) := by
    intro p
    by_cases hp : p = j
    · have hzero : term p = fun _ : Config N => 0 := by
        funext Z
        simp [term, hp, bareWeight]
      rw [hzero, integral_zero, hp, hg_j_zero, integral_zero, mul_zero]
    · exact (hM1w p hp).2
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hterm p)
  
  have hsum_g_int : (∑ p : Fin N,
        ∫ Z : Config N,
          bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
          ∂(productLaw (lawN N) s N)) =
      ∫ Z : Config N,
        (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        ∂(productLaw (lawN N) s N) :=
    (integral_finsetSum Finset.univ (fun p _ => hwint p)).symm
  have hsum_g_bound : (∫ Z : Config N,
        (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
        ∂(productLaw (lawN N) s N)) ≤ Cb * (N : ℝ) ^ η0 / (N : ℝ) := by
    have hconst : Integrable (fun _ : Config N => Cb * (N : ℝ) ^ η0 / (N : ℝ))
        (productLaw (lawN N) s N) :=
      integrable_const (c := Cb * (N : ℝ) ^ η0 / (N : ℝ))
    have hle := integral_le_of_pointwise_le
      (fun Z : Config N => sum_bareWeight_le ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j Z
        (fun q => hci Z q) hbound0) (fun _ => hbound0) hconst
    rw [integral_const, probReal_univ] at hle
    simpa using hle
  have hpow_eq : (N : ℝ) ^ η0 * (N : ℝ) ^ η0 = (N : ℝ) ^ (2 * η0) := by
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  calc (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              trpredBare α f χ row N flow.Φ s n i j Z C0)) ∂(productLaw (lawN N) s N))
      ≤ ∫ Z : Config N, (∑ p : Fin N, term p Z) ∂(productLaw (lawN N) s N) := hstep1
    _ = ∑ p : Fin N, ∫ Z : Config N, term p Z ∂(productLaw (lawN N) s N) := hB_eq
    _ ≤ ∑ p : Fin N,
          Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
            (signA row N + u) ^ (-1 + (row.d : ℝ)) *
            ∫ Z : Config N,
              bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
              ∂(productLaw (lawN N) s N) := hsum_le
    _ = Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∑ p : Fin N, ∫ Z : Config N,
            bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z
            ∂(productLaw (lawN N) s N) := by rw [Finset.mul_sum]
    _ = Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N,
            (∑ p : Fin N, bareWeight ci (Cb * (N : ℝ) ^ η0 / (N : ℝ)) j p Z)
            ∂(productLaw (lawN N) s N) := by rw [hsum_g_int]
    _ ≤ Cm * (N : ℝ) ^ η0 * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          (Cb * (N : ℝ) ^ η0 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_g_bound hCconst
    _ = Cm * Cb * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
        rw [← hpow_eq]
        field_simp [hNpos.ne']

end RieszChaos.ProofsB.S11
