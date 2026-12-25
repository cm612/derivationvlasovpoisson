module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# S9 velocity shell: elementary integrals, shells and geometry

The one-variable integral bounds, the dyadic velocity shells and their
geometry, and the dyadic partition lemma.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma micJVel_min_int_bound
    {d U c A B h : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hU0 : 0 < U) (hU1 : U ≤ 1 / 2) (hc0 : 0 < c) (hh0 : 0 ≤ h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ u in (0 : ℝ)..h,
        min (A * U ^ 3 * c ^ (1 + d)) (B * c ^ 3 * (c + u) ^ (-2 + d))
      ≤ (A + B / (1 - d)) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
  set P : ℝ := A * U ^ 3 * c ^ (1 + d) with hPdef
  set Q : ℝ → ℝ := fun u => B * c ^ 3 * (c + u) ^ (-2 + d) with hQdef
  set u0 : ℝ := c * U ^ (-(3 / (2 - d))) with hu0def
  have hP0 : 0 ≤ P :=
    mul_nonneg (mul_nonneg hA (pow_nonneg hU0.le 3)) (Real.rpow_nonneg hc0.le _)
  have hQ0 : ∀ u ∈ Icc (0 : ℝ) h, 0 ≤ Q u := fun u hu =>
    mul_nonneg (mul_nonneg hB (pow_nonneg hc0.le 3))
      (Real.rpow_nonneg (by linarith [hu.1] : 0 ≤ c + u) _)
  have hu00 : 0 < u0 := by
    rw [hu0def]; positivity
  -- continuity of `Q` on `[0,h]`
  have hQcont : ContinuousOn Q (Icc (0 : ℝ) h) := by
    have hpow : ContinuousOn (fun u : ℝ => (c + u) ^ (-2 + d)) (Icc 0 h) := by
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
      intro u hu
      left
      have : 0 ≤ u := hu.1
      linarith
    exact continuousOn_const.mul hpow
  -- continuity of `min P Q`
  have hmincont : ContinuousOn (fun u : ℝ => min P (Q u)) (Icc (0 : ℝ) h) := by
    have hprod : ContinuousOn (fun u : ℝ => (P, Q u)) (Icc (0 : ℝ) h) :=
      continuousOn_const.prodMk hQcont
    exact continuous_min.comp_continuousOn hprod
  have hminint : IntervalIntegrable (fun u : ℝ => min P (Q u)) volume 0 h :=
    hmincont.intervalIntegrable_of_Icc hh0
  have hQint : IntervalIntegrable Q volume 0 h :=
    hQcont.intervalIntegrable_of_Icc hh0
  -- the elementary integral bound on `[u0,h]`
  have htail : ∫ u in u0..h, (c + u) ^ (-2 + d) ≤ u0 ^ (-1 + d) / (1 - d) := by
    by_cases hhle : h ≤ u0
    · have hneg : ∫ u in u0..h, (c + u) ^ (-2 + d) ≤ 0 := by
        have hsym : ∫ u in u0..h, (c + u) ^ (-2 + d) =
            -∫ u in h..u0, (c + u) ^ (-2 + d) :=
          intervalIntegral.integral_symm (μ := volume) (f := fun u : ℝ => (c + u) ^ (-2 + d)) h u0
        rw [hsym]
        have hnonneg : 0 ≤ ∫ u in h..u0, (c + u) ^ (-2 + d) := by
          refine intervalIntegral.integral_nonneg hhle ?_
          intro u hu
          exact Real.rpow_nonneg (by linarith [hu.1, hu00, hc0]) _
        linarith [show (0 : ℝ) ≤ u0 ^ (-1 + d) / (1 - d) by
          have hden : 0 < 1 - d := by linarith
          exact div_nonneg (Real.rpow_nonneg hu00.le _) hden.le]
      exact hneg.trans (by
        have hden : 0 < 1 - d := by linarith
        exact div_nonneg (Real.rpow_nonneg hu00.le _) hden.le)
    · push_neg at hhle
      -- compare with `u ^ (-2 + d)`
      have hcont_shift : ContinuousOn (fun u : ℝ => (c + u) ^ (-2 + d)) (Icc u0 h) := by
        refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
        intro u hu
        left
        linarith [hu.1, hu00, hc0]
      have hcont_id : ContinuousOn (fun u : ℝ => u ^ (-2 + d)) (Icc u0 h) := by
        refine ContinuousOn.rpow_const continuousOn_id ?_
        intro u hu
        left
        linarith [hu.1, hu00]
      have hint_shift : IntervalIntegrable (fun u : ℝ => (c + u) ^ (-2 + d)) volume u0 h :=
        hcont_shift.intervalIntegrable_of_Icc hhle.le
      have hint_id : IntervalIntegrable (fun u : ℝ => u ^ (-2 + d)) volume u0 h :=
        hcont_id.intervalIntegrable_of_Icc hhle.le
      have hmono_int : ∫ u in u0..h, (c + u) ^ (-2 + d) ≤ ∫ u in u0..h, u ^ (-2 + d) := by
        refine intervalIntegral.integral_mono_on hhle.le hint_shift hint_id ?_
        intro u hu
        have hbase : u ≤ c + u := by linarith [hc0]
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1, hu00]) hbase (by linarith)
      have hr : (-2 + d) ≠ (-1 : ℝ) := by linarith
      have h0not : (0 : ℝ) ∉ Set.uIcc u0 h := by
        rw [Set.uIcc_of_le hhle.le]
        intro hmem
        rw [Set.mem_Icc] at hmem
        linarith [hmem.1, hu00]
      have hpowle : ∫ u in u0..h, u ^ (-2 + d) ≤ u0 ^ (-1 + d) / (1 - d) := by
        have hpow := integral_rpow (a := u0) (b := h) (r := -2 + d) (Or.inr ⟨hr, h0not⟩)
        have hexp : (-2 + d) + 1 = -1 + d := by ring
        rw [hpow, hexp]
        have hden : 0 < 1 - d := by linarith
        have hne : (-1 + d) ≠ 0 := by linarith
        have hEq : (h ^ (-1 + d) - u0 ^ (-1 + d)) / (-1 + d) =
            (u0 ^ (-1 + d) - h ^ (-1 + d)) / (1 - d) := by
          field_simp [hne]
          ring
        rw [hEq]
        have hnonneg : 0 ≤ h ^ (-1 + d) := Real.rpow_nonneg (by linarith [hhle, hu00]) _
        refine div_le_div_of_nonneg_right ?_ hden.le
        linarith
      exact hmono_int.trans hpowle
  -- main splitting argument
  have hsplit_bound : ∫ u in (0 : ℝ)..h, min P (Q u) ≤
      P * u0 + B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := by
    by_cases hcase : h ≤ u0
    · have hle : ∫ u in (0 : ℝ)..h, min P (Q u) ≤ ∫ u in (0 : ℝ)..h, P := by
        have hPint : IntervalIntegrable (fun _ : ℝ => P) volume 0 h := intervalIntegrable_const
        refine intervalIntegral.integral_mono_on hh0 hminint hPint ?_
        intro u hu
        exact min_le_left _ _
      have hconst : ∫ u in (0 : ℝ)..h, (fun _ : ℝ => P) u = P * h := by
        rw [intervalIntegral.integral_const]
        simp [mul_comm]
      have hPh : P * h ≤ P * u0 := mul_le_mul_of_nonneg_left hcase hP0
      have htailnonneg : 0 ≤ B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := by
        have hden : 0 < 1 - d := by linarith
        positivity
      calc ∫ u in (0 : ℝ)..h, min P (Q u) ≤ P * h := hle.trans_eq hconst
        _ ≤ P * u0 := hPh
        _ ≤ P * u0 + B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := by linarith
    · push_neg at hcase
      have hmincont1 : ContinuousOn (fun u : ℝ => min P (Q u)) (Icc 0 u0) :=
        hmincont.mono (by intro u hu; exact ⟨hu.1, le_trans hu.2 hcase.le⟩)
      have hmincont2 : ContinuousOn (fun u : ℝ => min P (Q u)) (Icc u0 h) :=
        hmincont.mono (by intro u hu; exact ⟨le_trans hu00.le hu.1, hu.2⟩)
      have hint1 : IntervalIntegrable (fun u : ℝ => min P (Q u)) volume 0 u0 :=
        hmincont1.intervalIntegrable_of_Icc hu00.le
      have hint2 : IntervalIntegrable (fun u : ℝ => min P (Q u)) volume u0 h :=
        hmincont2.intervalIntegrable_of_Icc hcase.le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [← hsplit]
      have hleft : ∫ u in (0 : ℝ)..u0, min P (Q u) ≤ P * u0 := by
        calc ∫ u in (0 : ℝ)..u0, min P (Q u)
            ≤ ∫ u in (0 : ℝ)..u0, P := by
              refine intervalIntegral.integral_mono_on hu00.le hint1 intervalIntegrable_const ?_
              intro u hu
              exact min_le_left _ _
          _ = P * u0 := by rw [intervalIntegral.integral_const]; simp [mul_comm]
      have hright : ∫ u in u0..h, min P (Q u) ≤ B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := by
        have hQcont' : ContinuousOn Q (Icc u0 h) :=
          hQcont.mono (by intro u hu; exact ⟨le_trans hu00.le hu.1, hu.2⟩)
        have hQint' : IntervalIntegrable Q volume u0 h :=
          hQcont'.intervalIntegrable_of_Icc hcase.le
        calc ∫ u in u0..h, min P (Q u)
            ≤ ∫ u in u0..h, Q u := by
              refine intervalIntegral.integral_mono_on hcase.le hint2 hQint' ?_
              intro u hu
              exact min_le_right _ _
          _ = B * c ^ 3 * ∫ u in u0..h, (c + u) ^ (-2 + d) := by
              simp only [Q, hQdef]
              rw [intervalIntegral.integral_const_mul]
          _ ≤ B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := by
              have hBc : 0 ≤ B * c ^ 3 := mul_nonneg hB (pow_nonneg hc0.le 3)
              exact mul_le_mul_of_nonneg_left htail hBc
      linarith
  -- algebra to finish
  have h2d : (2 : ℝ) - d ≠ 0 := by linarith
  have hUexp : (3 : ℝ) - 3 / (2 - d) = 3 * (1 - d) / (2 - d) := by
    field_simp [h2d]
    ring
  have hu0pow : u0 ^ (-1 + d) = c ^ (-1 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
    rw [hu0def, Real.mul_rpow hc0.le (Real.rpow_nonneg hU0.le _)]
    rw [← Real.rpow_mul hU0.le]
    congr 1
    field_simp [h2d]
    ring
  have hP_u0 : P * u0 = A * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
    have hc1 : c ^ (1 + d) * c = c ^ (2 + d) := by
      have h1 : c ^ (1 + d) * c = c ^ ((1 + d) + 1) := by
        simpa [Real.rpow_one] using (Real.rpow_add hc0 (1 + d) (1 : ℝ)).symm
      calc c ^ (1 + d) * c = c ^ ((1 + d) + 1) := h1
        _ = c ^ (2 + d) := by congr 1; ring
    have hU3 : U ^ 3 * U ^ (-(3 / (2 - d))) = U ^ (3 * (1 - d) / (2 - d)) := by
      have hsum : (3 : ℝ) + (-(3 / (2 - d))) = 3 * (1 - d) / (2 - d) := by
        field_simp [h2d]
        ring
      rw [← Real.rpow_natCast U 3, ← hsum]
      exact (Real.rpow_add hU0 (3 : ℝ) (-(3 / (2 - d)))).symm
    calc P * u0 = A * (c ^ (1 + d) * c) * (U ^ 3 * U ^ (-(3 / (2 - d)))) := by
          rw [hPdef, hu0def]; ring
      _ = A * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by rw [hc1, hU3]
  have hBterm : B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) =
      B / (1 - d) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
    have hden : 1 - d ≠ 0 := by linarith
    have hc3 : c ^ 3 * c ^ (-1 + d) = c ^ (2 + d) := by
      rw [← Real.rpow_natCast c 3, ← Real.rpow_add hc0]
      congr 1
      ring
    rw [hu0pow]
    have hEq : B * c ^ 3 * (c ^ (-1 + d) * U ^ (3 * (1 - d) / (2 - d)) / (1 - d)) =
        (B * (c ^ 3 * c ^ (-1 + d)) / (1 - d)) * U ^ (3 * (1 - d) / (2 - d)) := by
      ring
    rw [hEq, hc3]
    ring
  calc ∫ u in (0 : ℝ)..h, min (A * U ^ 3 * c ^ (1 + d)) (B * c ^ 3 * (c + u) ^ (-2 + d))
      = ∫ u in (0 : ℝ)..h, min P (Q u) := by rfl
    _ ≤ P * u0 + B * c ^ 3 * (u0 ^ (-1 + d) / (1 - d)) := hsplit_bound
    _ = A * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) +
          B / (1 - d) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by
        rw [hP_u0, hBterm]
    _ = (A + B / (1 - d)) * c ^ (2 + d) * U ^ (3 * (1 - d) / (2 - d)) := by ring

/-- Tail integral bound used for the shell `k = 0`. -/
lemma micJVel_shift_rpow_int_le
    {d c h : ℝ} (hd1 : d < 1 / 2) (hc0 : 0 < c) (hh0 : 0 ≤ h) :
    ∫ u in (0 : ℝ)..h, (c + u) ^ (-2 + d) ≤ c ^ (-1 + d) / (1 - d) := by
  have hcomp : ∫ u in (0 : ℝ)..h, (c + u) ^ (-2 + d) =
      ∫ v in c..h + c, v ^ (-2 + d) := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := h)
      (f := fun v : ℝ => v ^ (-2 + d)) c
    simpa [add_comm, zero_add] using h
  rw [hcomp]
  have hr : (-2 + d) ≠ (-1 : ℝ) := by linarith
  have h0not : (0 : ℝ) ∉ Set.uIcc c (h + c) := by
    have hle : c ≤ h + c := by linarith
    rw [Set.uIcc_of_le hle]
    intro hmem
    rw [Set.mem_Icc] at hmem
    linarith [hmem.1, hc0]
  have hpow := integral_rpow (a := c) (b := h + c) (r := -2 + d) (Or.inr ⟨hr, h0not⟩)
  have hexp : (-2 + d) + 1 = -1 + d := by ring
  rw [hpow, hexp]
  have hden : 0 < 1 - d := by linarith
  have hne : (-1 + d) ≠ 0 := by linarith
  have hnonneg : 0 ≤ (h + c) ^ (-1 + d) := Real.rpow_nonneg (by linarith) _
  have hEq : ((h + c) ^ (-1 + d) - c ^ (-1 + d)) / (-1 + d) =
      (c ^ (-1 + d) - (h + c) ^ (-1 + d)) / (1 - d) := by
    field_simp [hne]
    ring
  rw [hEq]
  refine div_le_div_of_nonneg_right ?_ hden.le
  linarith



/-- The `k`-th dyadic shell `2^{-(k+1)} < ρ_l ≤ 2^{-k}` of the prediction
weight. -/
noncomputable def micJVelShellSet (row : ScalesRow) (N : ℕ) (lval : ℝ) (k : ℕ) : Set Pos :=
  {W : Pos | (1 / 2 : ℝ) ^ (k + 1) < predictionRho row N lval W ∧
    predictionRho row N lval W ≤ (1 / 2 : ℝ) ^ k}

/-- Geometry of `ρ_l`, `B_l` and the coefficient on shell `k`. -/
lemma micJVel_shell_geometry
    {row : ScalesRow} (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {k : ℕ} {W : Pos}
    (hW : W ∈ micJVelShellSet row N lval k) :
    let U : ℝ := (1 / 2 : ℝ) ^ k
    let c : ℝ := lval * U ^ (-(predictionP row))
    0 < U ∧ 0 < c ∧
      (1 / 2) * U < predictionRho row N lval W ∧
      predictionRho row N lval W ≤ U ∧
      c ≤ predictionRadius row N lval W ∧
      predictionRadius row N lval W ≤ (2 : ℝ) ^ (predictionP row) * c ∧
      (1 / 2) * U < predictionRho row N lval W ∧
      1 / (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ))) ≤
        2 * U⁻¹ * c ^ (-(2 - (row.d : ℝ))) := by
  intro U c
  have hU0 : 0 < U := by positivity
  have hp : 0 < predictionP row := predictionP_pos_s1 hd1
  have hc0 : 0 < c := mul_pos hl (Real.rpow_pos_of_pos hU0 _)
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hBpos : 0 < predictionRadius row N lval W :=
    predictionRadius_pos row hN hl W
  have hρgt : (1 / 2) * U < predictionRho row N lval W := by
    have h := hW.1
    have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * U := by
      rw [pow_succ']
    linarith
  have hρle : predictionRho row N lval W ≤ U := hW.2
  have hBge : c ≤ predictionRadius row N lval W := by
    unfold predictionRadius
    have hpow : U ^ (-(predictionP row)) ≤ predictionRho row N lval W ^ (-(predictionP row)) := by
      refine Real.rpow_le_rpow_of_nonpos hρpos hρle ?_
      linarith
    calc c = lval * U ^ (-(predictionP row)) := rfl
      _ ≤ lval * predictionRho row N lval W ^ (-(predictionP row)) :=
          mul_le_mul_of_nonneg_left hpow hl.le
  have hBle : predictionRadius row N lval W ≤ (2 : ℝ) ^ (predictionP row) * c := by
    unfold predictionRadius
    have hhalfpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hrho_ge : U * (1 / 2) ≤ predictionRho row N lval W := by linarith
    have hpow1 : predictionRho row N lval W ^ (-(predictionP row)) ≤
        (U * (1 / 2)) ^ (-(predictionP row)) := by
      refine Real.rpow_le_rpow_of_nonpos (mul_pos hU0 hhalfpos) hrho_ge ?_
      linarith
    have hpow2 : (U * (1 / 2)) ^ (-(predictionP row)) =
        (2 : ℝ) ^ (predictionP row) * U ^ (-(predictionP row)) := by
      rw [Real.mul_rpow hU0.le hhalfpos.le]
      have hhalf : ((1 / 2 : ℝ) ^ (-(predictionP row))) = (2 : ℝ) ^ (predictionP row) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        simp
      rw [hhalf]
      ring
    calc lval * predictionRho row N lval W ^ (-(predictionP row))
        ≤ lval * (U * (1 / 2)) ^ (-(predictionP row)) :=
          mul_le_mul_of_nonneg_left hpow1 hl.le
      _ = lval * ((2 : ℝ) ^ (predictionP row) * U ^ (-(predictionP row))) := by rw [hpow2]
      _ = (2 : ℝ) ^ (predictionP row) * c := by simp only [c]; ring
  have hcoeff : 1 / (predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ))) ≤
      2 * U⁻¹ * c ^ (-(2 - (row.d : ℝ))) := by
    have hexp0 : 0 ≤ 2 - (row.d : ℝ) := by linarith
    have hc_pow_pos : 0 < c ^ (2 - (row.d : ℝ)) := Real.rpow_pos_of_pos hc0 _
    have hBpow_ge : c ^ (2 - (row.d : ℝ)) ≤
        predictionRadius row N lval W ^ (2 - (row.d : ℝ)) :=
      Real.rpow_le_rpow hc0.le hBge hexp0
    have h1 : (predictionRadius row N lval W ^ (2 - (row.d : ℝ)))⁻¹ ≤
        (c ^ (2 - (row.d : ℝ)))⁻¹ := inv_anti₀ hc_pow_pos hBpow_ge
    have h2 : 1 / predictionRho row N lval W ≤ 2 * U⁻¹ := by
      have hρge : U * (1 / 2) ≤ predictionRho row N lval W := by linarith
      have h := one_div_le_one_div_of_le (mul_pos hU0 (by norm_num : (0:ℝ)<1/2)) hρge
      have h' : (predictionRho row N lval W)⁻¹ ≤ (U * (1 / 2))⁻¹ := by
        simpa [one_div] using h
      calc 1 / predictionRho row N lval W = (predictionRho row N lval W)⁻¹ := by rw [one_div]
        _ ≤ (U * (1 / 2))⁻¹ := h'
        _ = 2 * U⁻¹ := by field_simp
    have hden : 1 / (predictionRho row N lval W *
          predictionRadius row N lval W ^ (2 - (row.d : ℝ))) =
        (1 / predictionRho row N lval W) *
          (predictionRadius row N lval W ^ (2 - (row.d : ℝ)))⁻¹ := by
      field_simp
    rw [hden]
    have hnegpow : (c ^ (2 - (row.d : ℝ)))⁻¹ = c ^ (-(2 - (row.d : ℝ))) := by
      rw [Real.rpow_neg hc0.le]
    calc (1 / predictionRho row N lval W) *
          (predictionRadius row N lval W ^ (2 - (row.d : ℝ)))⁻¹
        ≤ (2 * U⁻¹) * (predictionRadius row N lval W ^ (2 - (row.d : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (Real.rpow_nonneg hBpos.le _))
      _ ≤ (2 * U⁻¹) * (c ^ (2 - (row.d : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * U⁻¹ * c ^ (-(2 - (row.d : ℝ))) := by
          rw [hnegpow]
  exact ⟨hU0, hc0, hρgt, hρle, hBge, hBle, hρgt, hcoeff⟩

/-- On a shell with `ρ_l ≤ U ≤ 1/2`, the relative velocity satisfies
`|W| ≤ 2U`. -/
lemma micJVel_norm_le_of_rho_le
    {row : ScalesRow} (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {U : ℝ} (hU0 : 0 < U) (hU1 : U ≤ 1 / 2) {W : Pos}
    (hρle : predictionRho row N lval W ≤ U) :
    ‖W‖ ≤ 2 * U := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρsq : predictionRho row N lval W ^ 2 ≤ U ^ 2 := by
    exact pow_le_pow_left₀ hρpos.le hρle 2
  rw [predictionRho_sq] at hρsq
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  have hmul : predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 ≤
      U ^ 2 * (1 + ‖W‖ ^ 2) := by
    rw [div_le_iff₀ hden] at hρsq
    linarith
  have hU2 : U ^ 2 ≤ 1 / 4 := by nlinarith [hU0, hU1]
  have hθsq : 0 ≤ predictionTheta row N lval ^ 2 := sq_nonneg _
  have hWsq : ‖W‖ ^ 2 ≤ (2 * U) ^ 2 := by
    nlinarith [hmul, hU0, hU1, hU2, hθsq]
  have hnormnn : 0 ≤ ‖W‖ := norm_nonneg _
  nlinarith [hWsq, hnormnn, hU0]


/-- Every `r ∈ (0,1]` lies in a unique dyadic shell
`(2^{-(k+1)}, 2^{-k}]`. -/
lemma micJVel_dyadic_shell_unique {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃! k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ k := by
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  let k0 : ℕ := Nat.find hex
  have hk0low : (1 / 2 : ℝ) ^ (k0 + 1) < r := Nat.find_spec hex
  have hk0high : r ≤ (1 / 2 : ℝ) ^ k0 := by
    rcases Nat.eq_zero_or_pos k0 with h0 | hpos
    · rw [h0, pow_zero]; exact hr1
    · have hkprev : k0 - 1 + 1 = k0 := Nat.sub_add_cancel hpos
      have hnot : ¬ ((1 / 2 : ℝ) ^ ((k0 - 1) + 1) < r) := by
        apply Nat.find_min hex
        omega
      rw [hkprev] at hnot
      exact not_lt.mp hnot
  refine ⟨k0, ⟨hk0low, hk0high⟩, ?_⟩
  intro m hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : m + 1 ≤ k0 := Nat.succ_le_of_lt hlt
    have hpow : (1 / 2 : ℝ) ^ k0 ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith [hm.1, hm.2, hpow]
  · have hle : k0 + 1 ≤ m := Nat.succ_le_of_lt hgt
    have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k0 + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    linarith [hm.1, hm.2, hpow]

end RieszChaos
