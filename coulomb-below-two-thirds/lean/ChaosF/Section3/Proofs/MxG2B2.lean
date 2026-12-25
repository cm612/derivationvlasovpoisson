module

public import ChaosF.Section3.Proofs.MxG2A2

/-! # Part F, Section 3: the additional test, part B2 (FILE MxG2B2, prefix `mx_`)

b5 (`mx_ge_b5`): the velocity difference of the derivative of `ge` along the segment, from b1
with `m = 2` and the mean value theorem. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

theorem mx_ge_b5 (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr hh A0 bb ε s2 κ : ℝ) (x v v' : Pos),
    0 < W → 0 < Wr → Wr ≤ W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    (∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → √(mx_c Wr (v + θ • (v' - v))) ≤ κ) →
    ‖fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u) v -
      fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u) v'‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ 3 * ‖v - v'‖ := by
  obtain ⟨C0, hC⟩ := mx_ge_b1 M
  refine ⟨|C0|, fun vs W Wr hh A0 bb ε s2 κ x v v' hW hWr hWWr hW1 hvs hA hb hh0 hε hs2 hκ => ?_⟩
  have hL0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by positivity)
    linarith
  have hκ0 : 0 ≤ κ := le_trans (Real.sqrt_nonneg _) (hκ 0 ⟨le_rfl, zero_le_one⟩)
  have hcon2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_ge vs W Wr M hh A0 bb ε s2 p.1 p.2) :=
    mx_ge_contDiff vs W Wr M hh A0 bb ε s2 hW hWr hW1 hvs hA hb hh0 hε
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => ((x, u) : Pos × Pos)) :=
    contDiff_const.prodMk contDiff_id
  have hcon : ContDiff ℝ (⊤ : ℕ∞) (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u) := by
    have h := hcon2.comp hpair
    rw [Function.comp_def] at h
    exact h
  have hF : ∀ u : Pos, DifferentiableAt ℝ
      (fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u)) u :=
    fun u => ((hcon.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) u
  have hbound : ∀ u ∈ segment ℝ v v',
      ‖fderiv ℝ (fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u)) u‖ ≤
        |C0| * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ 3 := by
    intro u hu
    rw [segment_eq_image'] at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    have h2 : ‖fderiv ℝ (fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u))
        (v + θ • (v' - v))‖ =
        ‖iteratedFDeriv ℝ 2 (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u) (v + θ • (v' - v))‖ := by
      rw [← norm_iteratedFDeriv_one]
      exact norm_iteratedFDeriv_fderiv (n := 1)
    rw [h2]
    have hb1 := hC vs W Wr hh A0 bb ε s2 x (v + θ • (v' - v)) 2 hW hWr hWWr hW1 hvs hA hb hh0 hε
      hs2 (by norm_num)
    have hsk : √(mx_c Wr (v + θ • (v' - v))) ≤ κ := hκ θ hθ
    have hG : mx_Gam vs W M (v + θ • (v' - v)) ≤ 1 := mx_Gam_le_one hvs M _
    have hG0 : 0 ≤ mx_Gam vs W M (v + θ • (v' - v)) := (mx_Gam_pos hW hvs M _).le
    have hI : (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
        ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hI0 : (0 : ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
        ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hS : √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) ≤ κ ^ (2 + 1) :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsk _
    have hS0 : 0 ≤ √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) := pow_nonneg (Real.sqrt_nonneg _) _
    have hprod : mx_Gam vs W M (v + θ • (v' - v)) *
        √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
          ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0) ≤ κ ^ (2 + 1) := by
      calc _ ≤ 1 * κ ^ (2 + 1) * 1 :=
            mul_le_mul (mul_le_mul hG hS hS0 zero_le_one) hI hI0 (by positivity)
        _ = κ ^ (2 + 1) := by ring
    have hX : 0 ≤ mx_Gam vs W M (v + θ • (v' - v)) *
        √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
          ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0) :=
      mul_nonneg (mul_nonneg hG0 hS0) hI0
    have hLs : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 := mul_nonneg hL0 hs2
    have hpos : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * (mx_Gam vs W M (v + θ • (v' - v)) *
        √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
          ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0)) := mul_nonneg hLs hX
    calc _ ≤ _ := hb1
      _ = C0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * (mx_Gam vs W M (v + θ • (v' - v)) *
          √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
            ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0))) := by ring
      _ ≤ |C0| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * (mx_Gam vs W M (v + θ • (v' - v)) *
          √(mx_c Wr (v + θ • (v' - v))) ^ (2 + 1) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W (v + θ • (v' - v)) ∧
            ‖v + θ • (v' - v)‖ ≤ 2 * W then (1 : ℝ) else 0))) :=
          mul_le_mul_of_nonneg_right (le_abs_self C0) hpos
      _ ≤ |C0| * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ (2 + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hLs) (abs_nonneg _)
      _ = |C0| * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ 3 := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (fun u => mx_ge vs W Wr M hh A0 bb ε s2 x u))
    (s := segment ℝ v v') (x := v') (y := v) (C := |C0| * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ ^ 3)
    (fun u _ => hF u) (fun u hu => hbound u hu) (convex_segment v v')
    (right_mem_segment ℝ v v') (left_mem_segment ℝ v v')
  exact le_of_le_of_eq hmv (by ring)

end ChaosF.Proofs
