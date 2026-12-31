module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase09
public import RieszChaos.ProofsB.SignCore.SgeForceVelocity

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_predictionQL_apply_iteratedFDeriv_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ W : Pos, ∀ K : Pos,
      ‖iteratedFDeriv ℝ m
          (fun W' : Pos => predictionQL row N lval W' K) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
  choose Cg hCg0 hCg using sge_predictionQGamma_iteratedFDeriv_le row hrow hd
  let Dp : ℕ → ℝ := fun r => if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 2 else 0
  have hDp0 : ∀ r, 0 ≤ Dp r := by
    intro r; unfold Dp; split_ifs <;> norm_num
  intro m
  let Cfin : ℝ := ∑ i ∈ Finset.range (m + 1),
    (Nat.choose m i : ℝ) * Cg i * Dp (m - i)
  have hCfin0 : 0 ≤ Cfin := by
    refine Finset.sum_nonneg ?_
    intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCg0 i)) (hDp0 _)
  refine ⟨Cfin, hCfin0, ?_⟩
  intro N hN lval hl hlh W K
  have hγcd : ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) :=
    contDiff_predictionQGamma row hrow hd hN hl hlh
  set s : ℝ := ‖W‖ ^ 2 with hsdef
  set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ2pos : 0 < θ2 := by rw [hθ2def]; exact pow_pos hθpos 2
  have hbasepos : 0 < θ2 + s := by
    have hs0 : 0 ≤ s := by positivity
    linarith
  -- derivative bound for P_K(W) = innerSL W K • W
  have hPbound : ∀ r : ℕ,
      ‖iteratedFDeriv ℝ r (fun W' : Pos => (innerSL ℝ W') K • W') W‖ ≤
        Dp r * (θ2 + s) ^ ((2 - (r : ℝ)) / 2) * ‖K‖ := by
    intro r
    have h := norm_iteratedFDeriv_inner_mul_le K r W
    have hsW : ‖W‖ ^ 2 = s := hsdef.symm
    by_cases h0 : r = 0
    · subst h0
      simp only [Dp, ↓reduceIte]
      have hb : ‖iteratedFDeriv ℝ 0 (fun W' : Pos => (innerSL ℝ W') K • W') W‖ ≤
          ‖W‖ ^ 2 * ‖K‖ := by simpa using h
      have hpow : (θ2 + s) ^ ((2 - ((0 : ℕ) : ℝ)) / 2) = θ2 + s := by norm_num
      rw [hpow, one_mul]
      refine hb.trans ?_
      have hle : ‖W‖ ^ 2 ≤ θ2 + s := by
        rw [← hsdef]
        exact le_add_of_nonneg_left hθ2pos.le
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg K)
    · by_cases h1 : r = 1
      · subst h1
        simp only [Dp, ite_eq_right (by norm_num : (1:ℕ) ≠ 0), ↓reduceIte]
        have hb : ‖iteratedFDeriv ℝ 1 (fun W' : Pos => (innerSL ℝ W') K • W') W‖ ≤
            2 * ‖W‖ * ‖K‖ := by simpa using h
        have hpow : (θ2 + s) ^ ((2 - ((1 : ℕ) : ℝ)) / 2) =
            (θ2 + s) ^ (1 / 2 : ℝ) := by norm_num
        rw [hpow]
        refine hb.trans ?_
        have hWle : ‖W‖ ≤ (θ2 + s) ^ (1 / 2 : ℝ) := by
          have hsq : ‖W‖ ^ 2 ≤ θ2 + s := by
            rw [← hsdef]
            exact le_add_of_nonneg_left hθ2pos.le
          have hsqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (norm_nonneg W), Real.sqrt_eq_rpow] at hsqrt
          exact hsqrt
        calc 2 * ‖W‖ * ‖K‖ ≤ 2 * (θ2 + s) ^ (1 / 2 : ℝ) * ‖K‖ := by gcongr
          _ = 2 * (θ2 + s) ^ (1 / 2 : ℝ) * ‖K‖ := rfl
      · by_cases h2 : r = 2
        · subst h2
          simp only [Dp, ite_eq_right (by norm_num : (2:ℕ) ≠ 0),
            ite_eq_right (by norm_num : (2:ℕ) ≠ 1), ↓reduceIte]
          have hb : ‖iteratedFDeriv ℝ 2 (fun W' : Pos => (innerSL ℝ W') K • W') W‖ ≤
              2 * ‖K‖ := by simpa using h
          have hpow : (θ2 + s) ^ ((2 - ((2 : ℕ) : ℝ)) / 2) = 1 := by norm_num
          rw [hpow, mul_one]
          exact hb
        · have h3 : 3 ≤ r := by omega
          have hb : ‖iteratedFDeriv ℝ r (fun W' : Pos => (innerSL ℝ W') K • W') W‖ = 0 := by
            have hne0 : r ≠ 0 := by omega
            have hne1 : r ≠ 1 := by omega
            have hne2 : r ≠ 2 := by omega
            have hh := h
            simp [hne0, hne1, hne2] at hh
            have hfun : (fun W' : Pos => (innerSL ℝ W') K • W') =
                fun W' : Pos => (inner ℝ W' K) • W' := by
              funext W'
              simp [innerSL_apply_apply]
            rw [hfun, hh]
            simp
          simp only [Dp, ite_eq_right (by omega : r ≠ 0), ite_eq_right (by omega : r ≠ 1),
            ite_eq_right (by omega : r ≠ 2)]
          rw [hb]
          simp
  have hPcd : ContDiff ℝ (⊤ : ℕ∞) (fun W' : Pos => (innerSL ℝ W') K • W') := by
    exact (contDiff_innerSL_apply K).smul contDiff_id
  have hfun_eq : (fun W' : Pos => predictionQL row N lval W' K) =
      fun W' : Pos => predictionQGamma row N lval W' • ((innerSL ℝ W') K • W') := by
    funext W'; exact predictionQL_apply row N lval W' K
  have hmul := norm_iteratedFDeriv_smul_le
    (f := predictionQGamma row N lval)
    (g := fun W' : Pos => (innerSL ℝ W') K • W')
    (hγcd.of_le (by exact_mod_cast le_top)) (hPcd.of_le (by exact_mod_cast le_top))
    W (n := m) le_rfl
  have hbound_sum : ‖iteratedFDeriv ℝ m
      (fun W' : Pos => predictionQL row N lval W' K) W‖ ≤
      ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℝ) *
          (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
          (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) := by
    rw [hfun_eq]
    refine hmul.trans (Finset.sum_le_sum ?_)
    intro i hi
    have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hγi := hCg i hN hl hlh W
    have hγi' : ‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ ≤
        Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1))) := by
      simpa [hsdef, θ2, hθ2def] using hγi
    have hP := hPbound (m - i)
    have hprod := mul_le_mul hγi' hP
      (norm_nonneg _)
      (mul_nonneg (hCg0 i) (mul_nonneg (by positivity) (Real.rpow_nonneg hbasepos.le _)))
    have hpowcomb : (θ2 + s) ^ (-((i : ℝ) / 2 + 1)) *
          (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) =
        (θ2 + s) ^ (-((m : ℝ) / 2)) := by
      rw [← Real.rpow_add hbasepos]
      congr 1
      have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub hile]
      rw [hcast]
      ring
    have hrhs : (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
          (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) =
        Cg i * Dp (m - i) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
      calc (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
            (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖)
          = Cg i * Dp (m - i) * ((1 + s)⁻¹ *
              ((θ2 + s) ^ (-((i : ℝ) / 2 + 1)) *
                (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2))) * ‖K‖ := by ring
        _ = Cg i * Dp (m - i) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
              rw [hpowcomb]
    have hmain : (Nat.choose m i : ℝ) *
          ‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (fun W'' : Pos => (innerSL ℝ W'') K • W'') W‖ ≤
        (Nat.choose m i : ℝ) *
          (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
          (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) := by
      have hstep : ‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun W'' : Pos => (innerSL ℝ W'') K • W'') W‖ ≤
          Cg i * Dp (m - i) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ :=
        calc ‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ *
              ‖iteratedFDeriv ℝ (m - i) (fun W'' : Pos => (innerSL ℝ W'') K • W'') W‖
            ≤ Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1))) *
                (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) := hprod
          _ = Cg i * Dp (m - i) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := hrhs
      calc (Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun W'' : Pos => (innerSL ℝ W'') K • W'') W‖
          = (Nat.choose m i : ℝ) *
              (‖iteratedFDeriv ℝ i (predictionQGamma row N lval) W‖ *
                ‖iteratedFDeriv ℝ (m - i) (fun W'' : Pos => (innerSL ℝ W'') K • W'') W‖) := by
            ring
        _ ≤ (Nat.choose m i : ℝ) *
              (Cg i * Dp (m - i) * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (Nat.choose m i : ℝ) *
              (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
              (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) := by
            rw [← hrhs]
            ring
    exact hmain
  calc ‖iteratedFDeriv ℝ m
        (fun W' : Pos => predictionQL row N lval W' K) W‖
      ≤ ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℝ) *
          (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
          (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖) := hbound_sum
    _ = (∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * Cg i * Dp (m - i)) *
        ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpowcomb : (θ2 + s) ^ (-((i : ℝ) / 2 + 1)) *
              (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) =
            (θ2 + s) ^ (-((m : ℝ) / 2)) := by
          rw [← Real.rpow_add hbasepos]
          congr 1
          have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub hile]
          rw [hcast]
          ring
        calc (Nat.choose m i : ℝ) *
              (Cg i * ((1 + s)⁻¹ * (θ2 + s) ^ (-((i : ℝ) / 2 + 1)))) *
              (Dp (m - i) * (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2) * ‖K‖)
            = ((Nat.choose m i : ℝ) * Cg i * Dp (m - i)) *
                ((1 + s)⁻¹ * ((θ2 + s) ^ (-((i : ℝ) / 2 + 1)) *
                  (θ2 + s) ^ ((2 - ((m - i : ℕ) : ℝ)) / 2))) * ‖K‖ := by ring
          _ = ((Nat.choose m i : ℝ) * Cg i * Dp (m - i)) *
                ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := by rw [hpowcomb]
    _ = Cfin * ((1 + s)⁻¹ * (θ2 + s) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
        simp [Cfin]

#print axioms sge_predictionQL_apply_iteratedFDeriv_le

end RieszChaos.ProofsB
