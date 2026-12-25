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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase09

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

lemma predictionF_iteratedFDeriv_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Pos,
      ‖iteratedFDeriv ℝ m
          (fun W : Pos => predictionRadius row N lval W * predictionQGamma row N lval W) W‖ ≤
        C * (signH row N) ^ (m + 2) *
          (predictionRadius row N lval W) ^ (-(1 : ℝ) - (m : ℝ)) := by
  choose CB hCB0 hCB using predictionRadius_iteratedFDeriv_le row hd hN hl hlh
  choose CΓ hCΓ0 hCΓ using predictionQGamma_iteratedFDeriv_le row hrow hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hcdB : ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) :=
    contDiff_predictionRadius row N lval hθpos
  have hcdΓ : ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) :=
    contDiff_predictionQGamma row hrow hd hN hl hlh
  intro m
  let Csum : ℝ := ∑ i ∈ Finset.range (m + 1),
    (Nat.choose m i : ℝ) * CB i * CΓ (m - i)
  have hCsum0 : 0 ≤ Csum := by
    refine Finset.sum_nonneg ?_
    intro i hi
    exact mul_nonneg (mul_nonneg (by positivity) (hCB0 i)) (hCΓ0 _)
  refine ⟨Csum, hCsum0, ?_⟩
  intro W
  set B : ℝ := predictionRadius row N lval W with hBdef
  set ρ : ℝ := predictionRho row N lval W with hρdef
  set θ : ℝ := predictionTheta row N lval with hθdef
  set s : ℝ := ‖W‖ ^ 2 with hsdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hρpos : 0 < ρ := predictionRho_pos row N lval W hθpos
  have hρgeθ : θ ≤ ρ := predictionTheta_le_rho hd hN hl hlh W
  have hbase1 : 0 < 1 + s := by positivity
  have hbase2 : 0 < θ ^ 2 + s := by positivity
  have hsmul := norm_iteratedFDeriv_smul_le
    (f := predictionRadius row N lval) (g := predictionQGamma row N lval)
    (hcdB.of_le (by exact_mod_cast le_top)) (hcdΓ.of_le (by exact_mod_cast le_top))
    W (n := m) le_rfl
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (Nat.choose m i : ℝ) *
        ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
        ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖ ≤
      ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
        ((signH row N) ^ (m + 2) *
          B ^ (-(1 : ℝ) - (m : ℝ))) := by
    intro i hi
    have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hb1 := hCB i W
    have hb2 := hCΓ (m - i) W
    have hthρpow : ρ ^ (-(i : ℝ)) ≤ θ ^ (-(i : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos hθpos hρgeθ
        (by exact neg_nonpos.mpr (Nat.cast_nonneg i))
    have hfactor2 : (1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) ≤
        θ ^ (-(((m - i : ℕ) : ℝ)) - 2) := by
      have h1 : (1 + s)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ hbase1]; linarith [sq_nonneg ‖W‖]
      have h2 : (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) ≤
          (θ ^ 2) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) := by
        refine Real.rpow_le_rpow_of_nonpos (pow_pos hθpos 2) ?_ ?_
        · have : 0 ≤ s := by positivity
          nlinarith [sq_nonneg θ]
        · have hb_nonneg : (0 : ℝ) ≤ ((m - i : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      have h3 : (θ ^ 2) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) =
          θ ^ (-(((m - i : ℕ) : ℝ)) - 2) := by
        rw [show θ ^ 2 = θ ^ (2 : ℝ) by rw [Real.rpow_two]]
        rw [← Real.rpow_mul hθpos.le]
        congr 1
        ring
      calc (1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))
          ≤ 1 * (θ ^ 2) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) := by
            exact mul_le_mul h1 h2 (Real.rpow_nonneg hbase2.le _) zero_le_one
        _ = θ ^ (-(((m - i : ℕ) : ℝ)) - 2) := by rw [one_mul, h3]
    have hprodθ : ρ ^ (-(i : ℝ)) *
        ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))) ≤
        θ ^ (-((m : ℝ) + 2)) := by
      calc ρ ^ (-(i : ℝ)) *
            ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))
          ≤ ρ ^ (-(i : ℝ)) * θ ^ (-(((m - i : ℕ) : ℝ)) - 2) :=
            mul_le_mul_of_nonneg_left hfactor2 (Real.rpow_nonneg hρpos.le _)
        _ ≤ θ ^ (-(i : ℝ)) * θ ^ (-(((m - i : ℕ) : ℝ)) - 2) :=
            mul_le_mul_of_nonneg_right hthρpow (Real.rpow_nonneg hθpos.le _)
        _ = θ ^ (-(i : ℝ) + (-(((m - i : ℕ) : ℝ)) - 2)) := by
            rw [← Real.rpow_add hθpos]
        _ = θ ^ (-((m : ℝ) + 2)) := by
            have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
              rw [Nat.cast_sub hile]
            rw [hcast]; congr 1; ring
    have hθbound : θ ^ (-((m : ℝ) + 2)) ≤
        (signH row N) ^ (m + 2) * B ^ (-((m : ℝ) + 2)) := by
      have hinvθ := predictionTheta_inv_le row hd hN hl hlh W
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hθpos.le) hinvθ (m + 2)
      have hpowθ : (θ⁻¹) ^ (m + 2) = θ ^ (-(((m + 2 : ℕ) : ℝ))) := by
        rw [Real.rpow_neg hθpos.le, Real.rpow_natCast, inv_pow]
      have hpowB : (signH row N * B⁻¹) ^ (m + 2) =
          (signH row N) ^ (m + 2) * (B ^ (m + 2))⁻¹ := by
        rw [mul_pow, inv_pow]
      have hBpow : (B ^ (m + 2))⁻¹ = B ^ (-((m : ℝ) + 2)) := by
        rw [Real.rpow_neg hBpos.le]
        congr 1
        rw [show ((m : ℝ) + 2) = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hpowθ, hpowB, hBpow] at hpow
      have hcast2 : ((((m + 2 : ℕ)) : ℝ)) = (m : ℝ) + 2 := by push_cast; ring
      rwa [hcast2] at hpow
    have hstep : B * (ρ ^ (-(i : ℝ)) *
        ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) ≤
        (signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left (hprodθ.trans hθbound) hBpos.le
      have hBcomb : B * B ^ (-((m : ℝ) + 2)) =
          B ^ (-(1 : ℝ) - (m : ℝ)) := by
        calc B * B ^ (-((m : ℝ) + 2))
            = B ^ (1 : ℝ) * B ^ (-((m : ℝ) + 2)) := by rw [Real.rpow_one]
          _ = B ^ ((1 : ℝ) + -((m : ℝ) + 2)) := by rw [Real.rpow_add hBpos]
          _ = B ^ (-(1 : ℝ) - (m : ℝ)) := by congr 1; ring
      calc B * (ρ ^ (-(i : ℝ)) *
            ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))
          ≤ B * ((signH row N) ^ (m + 2) * B ^ (-((m : ℝ) + 2))) := hmul
        _ = (signH row N) ^ (m + 2) * (B * B ^ (-((m : ℝ) + 2))) := by ring
        _ = (signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ)) := by rw [hBcomb]
    have hprod_bound :
        ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖ ≤
        CB i * CΓ (m - i) *
          ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) := by
      have hfac_nonneg :
          0 ≤ (1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hbase2.le _)
      have hRHS1_nonneg : 0 ≤ CB i * B * ρ ^ (-(i : ℝ)) :=
        mul_nonneg (mul_nonneg (hCB0 i) hBpos.le) (Real.rpow_nonneg hρpos.le _)
      have hRHS2_nonneg : 0 ≤ CΓ (m - i) *
          ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))) :=
        mul_nonneg (hCΓ0 _) hfac_nonneg
      have hraw := mul_le_mul hb1 hb2 (norm_nonneg _) hRHS1_nonneg
      have hcombine : (CB i * B * ρ ^ (-(i : ℝ))) *
            (CΓ (m - i) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) =
          CB i * CΓ (m - i) *
            (B * (ρ ^ (-(i : ℝ)) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) := by ring
      calc ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖
          ≤ (CB i * B * ρ ^ (-(i : ℝ))) *
              (CΓ (m - i) *
                ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) := hraw
        _ = CB i * CΓ (m - i) *
              (B * (ρ ^ (-(i : ℝ)) *
                ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) := hcombine
        _ ≤ CB i * CΓ (m - i) *
              ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep (mul_nonneg (hCB0 i) (hCΓ0 _))
    have hchoose_nonneg : 0 ≤ (Nat.choose m i : ℝ) := by positivity
    calc (Nat.choose m i : ℝ) *
          ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖
        = (Nat.choose m i : ℝ) *
            (‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
              ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖) := by ring
      _ ≤ (Nat.choose m i : ℝ) *
            (CB i * CΓ (m - i) *
              ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod_bound hchoose_nonneg
      _ = ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
            ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) := by ring
  have hsum_le : ∑ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℝ) *
          ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖ ≤
      Csum * ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) := by
    calc ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖
        ≤ ∑ i ∈ Finset.range (m + 1),
            ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
              ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) :=
            Finset.sum_le_sum hterm
      _ = Csum * ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) := by
            rw [← Finset.sum_mul]
  calc ‖iteratedFDeriv ℝ m
        (fun W : Pos => predictionRadius row N lval W * predictionQGamma row N lval W) W‖
      = ‖iteratedFDeriv ℝ m
          (fun y : Pos => predictionRadius row N lval y • predictionQGamma row N lval y) W‖ := by
          rfl
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖ := hsmul
    _ ≤ Csum * ((signH row N) ^ (m + 2) * B ^ (-(1 : ℝ) - (m : ℝ))) := hsum_le
    _ = Csum * (signH row N) ^ (m + 2) *
          (predictionRadius row N lval W) ^ (-(1 : ℝ) - (m : ℝ)) := by ring

lemma norm_pow_div_le_theta (θ r : ℝ) (hθ : 0 < θ) (hr : 0 ≤ r)
    (a b : ℕ) (ha : a ≤ 2) :
    r ^ a / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) ≤
      θ ^ (-((b : ℝ) + 2 - (a : ℝ))) := by
  have hθ2pos : 0 < θ ^ 2 := pow_pos hθ 2
  have hr2nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hden_pos : 0 < (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
    have hpowpos : 0 < (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hden_ge_pow : (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) ≤
      (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
    have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
    have hpos : 0 ≤ (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
      Real.rpow_nonneg (by positivity) _
    nlinarith
  have hne : (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hge : θ ^ 2 ≤ r ^ 2 ∨ r ^ 2 ≤ θ ^ 2 := le_total _ _
  have hexp_nonneg : 0 ≤ (b : ℝ) / 2 + 1 := by positivity
  rcases hge with hcase | hcase
  · -- r^2 ≥ θ^2
    have hrpos : 0 < r := by
      by_contra hz
      push Not at hz
      have hrz : r = 0 := le_antisymm hz hr
      have : θ ^ 2 ≤ 0 := by simpa [hrz] using hcase
      linarith
    have hθler : θ ≤ r := by
      nlinarith [sq_nonneg θ, sq_nonneg r, hθ, hr]
    have hpow_ge : (r ^ 2) ^ ((b : ℝ) / 2 + 1) ≤
        (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
      refine Real.rpow_le_rpow ?_ ?_ hexp_nonneg
      · positivity
      · linarith
    have hden_ge_r : (r ^ 2) ^ ((b : ℝ) / 2 + 1) ≤
        (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
      have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
      have hpos : 0 ≤ (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
        Real.rpow_nonneg (by positivity) _
      calc (r ^ 2) ^ ((b : ℝ) / 2 + 1) ≤ (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := hpow_ge
        _ = 1 * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by rw [one_mul]
        _ ≤ (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
            mul_le_mul_of_nonneg_right h1 hpos
    have hr2pow_eq : (r ^ 2) ^ ((b : ℝ) / 2 + 1) = r ^ ((b : ℝ) + 2) := by
      rw [show r ^ 2 = r ^ (2 : ℝ) by rw [Real.rpow_two]]
      rw [← Real.rpow_mul hr]
      congr 1
      ring
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · -- a = 0
      have hnum : (1 : ℝ) / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) ≤
          (1 : ℝ) / (r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
        exact one_div_le_one_div_of_le (by positivity) hden_ge_r
      have hrpow : (1 : ℝ) / r ^ ((b : ℝ) + 2) ≤ θ ^ (-((b : ℝ) + 2)) := by
        have h := Real.rpow_le_rpow_of_nonpos hθ hθler (z := -((b : ℝ) + 2))
          (by have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b; linarith)
        have heq : (1 : ℝ) / r ^ ((b : ℝ) + 2) = r ^ (-((b : ℝ) + 2)) := by
          rw [one_div, ← Real.rpow_neg hr]
        rw [heq]; exact h
      have hpow : r ^ 0 = (1 : ℝ) := pow_zero r
      have hcast : -((b : ℝ) + 2 - ((0 : ℕ) : ℝ)) = -((b : ℝ) + 2) := by
        push_cast; ring
      rw [hpow, hcast]
      calc (1 : ℝ) / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1))
          ≤ (1 : ℝ) / (r ^ 2) ^ ((b : ℝ) / 2 + 1) := hnum
        _ = (1 : ℝ) / r ^ ((b : ℝ) + 2) := by rw [hr2pow_eq]
        _ ≤ θ ^ (-((b : ℝ) + 2)) := hrpow
    · -- a = 1
      have hpow1 : r ^ 1 = r := pow_one r
      have hθpow : -((b : ℝ) + 2 - ((1 : ℕ) : ℝ)) = -((b : ℝ) + 1) := by
        push_cast; ring
      have hden_split : (r ^ 2) ^ ((b : ℝ) / 2 + 1) = r * r ^ ((b : ℝ) + 1) := by
        rw [hr2pow_eq]
        have hpos : 0 < r := hrpos
        calc r ^ ((b : ℝ) + 2) = r ^ (1 + ((b : ℝ) + 1)) := by congr 1; ring
          _ = r ^ (1 : ℝ) * r ^ ((b : ℝ) + 1) := by rw [Real.rpow_add hpos]
          _ = r * r ^ ((b : ℝ) + 1) := by rw [Real.rpow_one]
      have hden_ge2 : r * r ^ ((b : ℝ) + 1) ≤
          (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
        rw [← hden_split]; exact hden_ge_r
      have hrpow : (1 : ℝ) / r ^ ((b : ℝ) + 1) ≤ θ ^ (-((b : ℝ) + 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos hθ hθler (z := -((b : ℝ) + 1))
          (by have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b; linarith)
        have heq : (1 : ℝ) / r ^ ((b : ℝ) + 1) = r ^ (-((b : ℝ) + 1)) := by
          rw [one_div, ← Real.rpow_neg hr]
        rw [heq]; exact h
      rw [hpow1, hθpow]
      have hstep : r / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) ≤
          r / (r * r ^ ((b : ℝ) + 1)) := by
        exact div_le_div_of_nonneg_left hr (mul_pos hrpos (Real.rpow_pos_of_pos hrpos _)) hden_ge2
      have heq : r / (r * r ^ ((b : ℝ) + 1)) = (1 : ℝ) / r ^ ((b : ℝ) + 1) := by
        field_simp [hrpos.ne']
      exact hstep.trans (by rw [heq]; exact hrpow)
    · -- a = 2
      have hcast : -((b : ℝ) + 2 - ((2 : ℕ) : ℝ)) = -(b : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hden_eq : (r ^ 2) ^ ((b : ℝ) / 2 + 1) = r ^ 2 * r ^ (b : ℝ) := by
        rw [hr2pow_eq]
        calc r ^ ((b : ℝ) + 2) = r ^ (2 + (b : ℝ)) := by congr 1; ring
          _ = r ^ (2 : ℝ) * r ^ (b : ℝ) := by rw [Real.rpow_add hrpos]
          _ = r ^ 2 * r ^ (b : ℝ) := by rw [Real.rpow_two]
      have hden_ge2 : r ^ 2 * r ^ (b : ℝ) ≤
          (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
        rw [← hden_eq]; exact hden_ge_r
      have hrpow : (1 : ℝ) / r ^ (b : ℝ) ≤ θ ^ (-(b : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos hθ hθler (z := -(b : ℝ))
          (by have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b; linarith)
        have heq : (1 : ℝ) / r ^ (b : ℝ) = r ^ (-(b : ℝ)) := by
          rw [one_div, ← Real.rpow_neg hr]
        rw [heq]; exact h
      have hstep : r ^ 2 / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) ≤
          r ^ 2 / (r ^ 2 * r ^ (b : ℝ)) := by
        exact div_le_div_of_nonneg_left hr2nn
          (mul_pos (pow_pos hrpos 2) (Real.rpow_pos_of_pos hrpos _)) hden_ge2
      have heq : r ^ 2 / (r ^ 2 * r ^ (b : ℝ)) = (1 : ℝ) / r ^ (b : ℝ) := by
        field_simp [hrpos.ne']
      exact hstep.trans (by rw [heq]; exact hrpow)
  · -- r^2 ≤ θ^2
    have hrleθ : r ≤ θ := by
      nlinarith [sq_nonneg θ, sq_nonneg r, hθ, hr]
    have hnum_le : r ^ a ≤ θ ^ a := pow_le_pow_left₀ hr hrleθ a
    have hpow_ge : θ ^ ((b : ℝ) + 2) ≤
        (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by
      have h1 : (1 : ℝ) ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
      have hbase : θ ^ 2 ≤ θ ^ 2 + r ^ 2 := by linarith
      have hp : (θ ^ 2) ^ ((b : ℝ) / 2 + 1) ≤ (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow (by positivity) hbase hexp_nonneg
      have hpowθ : (θ ^ 2) ^ ((b : ℝ) / 2 + 1) = θ ^ ((b : ℝ) + 2) := by
        rw [show θ ^ 2 = θ ^ (2 : ℝ) by rw [Real.rpow_two]]
        rw [← Real.rpow_mul hθ.le]
        congr 1
        ring
      calc θ ^ ((b : ℝ) + 2) = (θ ^ 2) ^ ((b : ℝ) / 2 + 1) := hpowθ.symm
        _ ≤ (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := hp
        _ = 1 * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) := by rw [one_mul]
        _ ≤ (1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
    have hratio : r ^ a / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) ≤
        θ ^ a / θ ^ ((b : ℝ) + 2) := by
      have hposden := hden_pos
      calc r ^ a / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1))
          ≤ θ ^ a / ((1 + r ^ 2) * (θ ^ 2 + r ^ 2) ^ ((b : ℝ) / 2 + 1)) :=
            div_le_div_of_nonneg_right hnum_le hposden.le
        _ ≤ θ ^ a / θ ^ ((b : ℝ) + 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hθ.le a) (Real.rpow_pos_of_pos hθ _) hpow_ge
    have hcomb : θ ^ a / θ ^ ((b : ℝ) + 2) = θ ^ ((a : ℝ) - ((b : ℝ) + 2)) := by
      rw [← Real.rpow_natCast θ a, ← Real.rpow_sub hθ]
    have hexp_eq : ((a : ℝ) - ((b : ℝ) + 2)) = -((b : ℝ) + 2 - (a : ℝ)) := by ring
    rw [hcomb, hexp_eq] at hratio
    exact hratio


end RieszChaos
