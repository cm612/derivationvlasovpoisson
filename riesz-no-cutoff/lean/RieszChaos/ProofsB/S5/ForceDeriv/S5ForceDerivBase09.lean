module
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.ProofsB.S4.S4S1First
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase08

/-!
# Recovered auxiliary estimates for the scaled force derivative layer

Compiled auxiliary development recovered from the exhausted S5 higher-order
force member (`smy3c5f10/m1`: `TestScalar3.lean` and `TestForce.lean`):
derivative bounds for `predictionRadius`, `predictionQGamma`,
`predictionQAlpha`, `predictionQL`, the weighted `WB` calculus, the explicit
formula `predictionQ_eq_explicit`, and the kernel/cross-product identities.
It is copied with provenance and mechanical deprecation renames only.
-/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma predictionQL_apply_iteratedFDeriv_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Pos, ∀ K : Pos,
      ‖iteratedFDeriv ℝ m
          (fun W' : Pos => predictionQL row N lval W' K) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) * ‖K‖ := by
  choose Cg hCg0 hCg using predictionQGamma_iteratedFDeriv_le row hrow hd hN hl hlh
  have hγcd : ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) :=
    contDiff_predictionQGamma row hrow hd hN hl hlh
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
  intro W K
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
    have hγi := hCg i W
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

end RieszChaos


@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


-- Scale relation B_l(W) ≤ signH * θ_l, and consequences
lemma predictionRadius_le_signH_mul_theta (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    predictionRadius row N lval W ≤ signH row N * predictionTheta row N lval := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hθρ : predictionTheta row N lval ≤ predictionRho row N lval W :=
    predictionTheta_le_rho hd hN hl hlh W
  have hp := predictionP_pos_s1 hd
  unfold predictionRadius
  have hrpow_le : predictionRho row N lval W ^ (-(predictionP row)) ≤
      predictionTheta row N lval ^ (-(predictionP row)) :=
    Real.rpow_le_rpow_of_nonpos hθpos hθρ (by linarith)
  calc lval * predictionRho row N lval W ^ (-(predictionP row))
      ≤ lval * predictionTheta row N lval ^ (-(predictionP row)) :=
        mul_le_mul_of_nonneg_left hrpow_le hl.le
    _ = signH row N * predictionTheta row N lval := by
        unfold predictionTheta signH
        set hhval : ℝ := lengthScale row.h N with hhdef
        set r : ℝ := lval / hhval with hrdef
        have hh : 0 < hhval := by rw [hhdef]; exact lengthScale_pos row.h hN
        have hrpos : 0 < r := by rw [hrdef]; exact div_pos hl hh
        have hl_eq : lval = hhval * r := by
          rw [hrdef]; field_simp [hh.ne']
        have hp1 : 0 < 1 + predictionP row := by linarith
        have hexp : (1 / (1 + predictionP row)) * (-(predictionP row)) =
            -(1 / (1 + predictionP row) * predictionP row) := by ring
        have hpow : ((r ^ (1 / (1 + predictionP row))) ^ (-predictionP row)) =
            r ^ (-(1 / (1 + predictionP row) * predictionP row)) := by
          rw [← Real.rpow_mul hrpos.le, hexp]
        have hcomb : r * r ^ (-(1 / (1 + predictionP row) * predictionP row)) =
            r ^ (1 / (1 + predictionP row)) := by
          have h := Real.rpow_add hrpos (1 : ℝ)
            (-(1 / (1 + predictionP row) * predictionP row))
          rw [Real.rpow_one, show (1 : ℝ) + -(1 / (1 + predictionP row) * predictionP row) =
            1 / (1 + predictionP row) by
              field_simp [hp1.ne']; ring] at h
          rw [← h]
        rw [hl_eq, hpow]
        calc hhval * r * r ^ (-(1 / (1 + predictionP row) * predictionP row))
            = hhval * (r * r ^ (-(1 / (1 + predictionP row) * predictionP row))) := by ring
          _ = hhval * r ^ (1 / (1 + predictionP row)) := by rw [hcomb]

lemma predictionTheta_inv_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (W : Pos) :
    (predictionTheta row N lval)⁻¹ ≤
      signH row N * (predictionRadius row N lval W)⁻¹ := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have h := predictionRadius_le_signH_mul_theta row hd hN hl hlh W
  have hprodpos : 0 < signH row N * predictionTheta row N lval := mul_pos hhpos hθpos
  have hBinv : (signH row N * predictionTheta row N lval)⁻¹ ≤
      (predictionRadius row N lval W)⁻¹ :=
    inv_anti₀ hBpos h
  calc (predictionTheta row N lval)⁻¹
      = signH row N * (signH row N * predictionTheta row N lval)⁻¹ := by
        field_simp [hhpos.ne', hθpos.ne']
    _ ≤ signH row N * (predictionRadius row N lval W)⁻¹ :=
        mul_le_mul_of_nonneg_left hBinv hhpos.le

lemma deriv_smoothExtend_hasCompactSupport {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    HasCompactSupport (deriv (smoothExtend χ)) := by
  have hsupp : Function.support (deriv (smoothExtend χ)) ⊆ Set.Icc (1 : ℝ) 2 := by
    intro r hr
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · have hzero := deriv_smoothExtend_eq_zero_of_le_one hχ hlt.le
      exact hr hzero
    · have hzero := deriv_smoothExtend_eq_zero_of_two_le hχ hgt.le
      exact hr hzero
  have hclosure : tsupport (deriv (smoothExtend χ)) ⊆ Set.Icc (1 : ℝ) 2 :=
    closure_minimal hsupp isClosed_Icc
  exact IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure hclosure

lemma contDiff_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (smoothExtend χ)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_smoothExtend hχ)).2

lemma exists_bound_iteratedFDeriv_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k (deriv (smoothExtend χ)) u‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (deriv_smoothExtend_hasCompactSupport hχ).exists_bound_iteratedFDeriv
    (contDiff_deriv_smoothExtend hχ) k
  exact ⟨C, hC0, fun u => hC k le_rfl u⟩

lemma exists_bound_iteratedFDeriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedFDeriv ℝ k (smoothExtend χ) u‖ ≤ C := by
  cases k with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro u
    rw [norm_iteratedFDeriv_zero]
    exact (abs_le.mpr ⟨by linarith [(smoothExtend_mem_Icc hχ u).1],
      (smoothExtend_mem_Icc hχ u).2⟩)
  | succ n =>
    obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_deriv_smoothExtend hχ n
    refine ⟨C, hC0, ?_⟩
    intro u
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      iteratedDeriv_succ']
    change |iteratedDeriv n (deriv (smoothExtend χ)) u| ≤ C
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC u



end RieszChaos
