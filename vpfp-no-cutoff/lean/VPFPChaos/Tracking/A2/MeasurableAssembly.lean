module

public import VPFPChaos.Tracking.A2.SmoothDualLinear
public import VPFPChaos.Tracking.A2.R2Endpoint

/-!
# A2: final assembly using the accepted measurable-extension interface

This file packages `Interface.trkA2All` from:
* a weak `(1,1)` estimate uniform in the mollifier scale `a`;
* a uniform strong `L^p` estimate for smooth compact fields on `3/2 ≤ p < 2`;
* the fixed-exponent smooth-to-measurable passage (whose signature is the accepted
  `trkA2_duality_measurable_r` theorem from the m1 increment, kept here as an explicit
  parameter so that the assembly can be checked independently).

The `r = 2` endpoint is unconditional.  For `a > 0` and `r > 2`, set `p = r/(r-1)`:
on `2 < r ≤ 3` we have `3/2 ≤ p < 2` and use the near-`2` strong bound; on `r ≥ 3`
the layer-cake bound `trkA2_interp_smooth_p_bound` gives an explicit constant bounded
by `max (3 A₁ + 4 (4π)²) 1 * r`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Final conditional assembly of `Interface.trkA2All`.  The parameter `hmeas` is exactly
the statement of `trkA2_duality_measurable_r`; `hnear2` is the remaining uniform
strong-`L^p` input near the `L²` endpoint; `hweak` is the uniform weak `(1,1)` input. -/
theorem trkA2All_of_weak_near2_of_measurable
    (hweak : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ A₁ : ℝ, 0 ≤ A₁ ∧
        ∀ a : ℝ, 0 < a → trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    (hnear2 : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ E : ℝ, 0 < E ∧
        ∀ (a p : ℝ), 0 < a → 3 / 2 ≤ p → p < 2 →
          ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
            trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal E * trkA2_lp p G)
    (hmeas : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∀ {a p r : ℝ}, 0 < a → 1 < p → 2 < r → p = r / (r - 1) →
        ∀ {B : ℝ}, 0 < B →
          (∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
            trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G) →
          ∀ Q : Pos → Pos, Measurable Q →
            trkA2_lp r (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal B * trkA2_lp r Q) :
    VPFPChaos.Tracking.Interface.trkA2All := by
  intro φ hφ
  obtain ⟨A₁, hA₁, hweakA⟩ := hweak φ hφ
  obtain ⟨E, hEpos, hnearA⟩ := hnear2 φ hφ
  let K : ℝ := max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1
  let C : ℝ := max (max K E) (2 * Real.pi)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKleC : K ≤ C := le_trans (le_max_left K E) (le_max_left (max K E) (2 * Real.pi))
  have hEleC : E ≤ C := le_trans (le_max_right K E) (le_max_left (max K E) (2 * Real.pi))
  have h2pileC : 2 * Real.pi ≤ C := le_max_right (max K E) (2 * Real.pi)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * Real.pi) h2pileC
  refine ⟨C, hCpos, ?_⟩
  intro a r ha hr2 Q hQ
  by_cases hr_eq : r = 2
  · subst r
    have hbound := trkA2_l2_bound_measurable hφ ha Q hQ
    have hconst : ENNReal.ofReal (4 * Real.pi) ≤
        ENNReal.ofReal (C * (2 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [h2pileC]
    calc trkA2_lp (2 : ℝ) (trkA2_DKQ φ a Q)
        ≤ ENNReal.ofReal (4 * Real.pi) * trkA2_lp (2 : ℝ) Q := hbound
      _ ≤ ENNReal.ofReal (C * (2 : ℝ)) * trkA2_lp (2 : ℝ) Q := by
          gcongr
  · have hrgt : 2 < r := lt_of_le_of_ne hr2 (Ne.symm hr_eq)
    let p : ℝ := r / (r - 1)
    have hp_def : p = r / (r - 1) := rfl
    have hrm1 : 0 < r - 1 := by linarith
    have hp1 : 1 < p := by
      rw [hp_def, lt_div_iff₀ hrm1]
      linarith
    have hp2 : p < 2 := by
      rw [hp_def, div_lt_iff₀ hrm1]
      linarith
    have hp_sub1_pos : 0 < p - 1 := by linarith
    have hsub2_pos : 0 < 2 - p := by linarith
    by_cases hle3 : r ≤ 3
    · have hp_ge : 3 / 2 ≤ p := by
        rw [hp_def, le_div_iff₀ hrm1]
        linarith
      have hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
          trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal E * trkA2_lp p G := by
        intro G hG hGs
        exact hnearA a p ha hp_ge hp2 G hG hGs
      have hbound := hmeas φ hφ (a := a) (p := p) (r := r) ha hp1 hrgt hp_def
        (B := E) hEpos hstrong Q hQ
      have hconst : ENNReal.ofReal E ≤ ENNReal.ofReal (C * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_ge_two : 2 ≤ r := hr2
        nlinarith [hEleC, hr_ge_two]
      calc trkA2_lp r (trkA2_DKQ φ a Q)
          ≤ ENNReal.ofReal E * trkA2_lp r Q := hbound
        _ ≤ ENNReal.ofReal (C * r) * trkA2_lp r Q := by
            gcongr
    · have hge3 : 3 ≤ r := le_of_lt (lt_of_not_ge hle3)
      let Bp : ℝ :=
        (p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)
      have hinner_pos :
          0 < p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p)) := by
        have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
        have h2 : 0 < 4 * (4 * Real.pi) ^ 2 / (2 - p) := by positivity
        have hsum : 0 < 2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p) := by
          linarith
        exact mul_pos (by linarith : 0 < p) hsum
      have hBp_pos : 0 < Bp := Real.rpow_pos_of_pos hinner_pos _
      have hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
          trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal Bp * trkA2_lp p G := by
        intro G hG hGs
        exact trkA2_interp_smooth_p_bound hφ ha hA₁ (hweakA a ha) hp1 hp2 hG hGs
      have hbound := hmeas φ hφ (a := a) (p := p) (r := r) ha hp1 hrgt hp_def
        (B := Bp) hBp_pos hstrong Q hQ
      have hBp_le : Bp ≤ K * r := by
        exact trkA2_interpConstant_le_linear (A₂ := 4 * Real.pi) hA₁ (by positivity)
          hge3 hp_def
      have hconst : ENNReal.ofReal Bp ≤ ENNReal.ofReal (K * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact hBp_le
      have hKconst : ENNReal.ofReal (K * r) ≤ ENNReal.ofReal (C * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_right hKleC (by linarith)
      calc trkA2_lp r (trkA2_DKQ φ a Q)
          ≤ ENNReal.ofReal Bp * trkA2_lp r Q := hbound
        _ ≤ ENNReal.ofReal (K * r) * trkA2_lp r Q := by
            gcongr
        _ ≤ ENNReal.ofReal (C * r) * trkA2_lp r Q := by
            gcongr


/-- All-measurable linear-in-`r` dual estimate for `r ≥ 3`, conditional on a uniform
weak `(1,1)` bound and the accepted measurable extension interface.  This is the
range needed for applications such as A3 (`p' > 3`). -/
theorem trkA2_measurable_r_ge3_linear
    (hweak : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ A₁ : ℝ, 0 ≤ A₁ ∧
        ∀ a : ℝ, 0 < a → trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    (hmeas : ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∀ {a p r : ℝ}, 0 < a → 1 < p → 2 < r → p = r / (r - 1) →
        ∀ {B : ℝ}, 0 < B →
          (∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
            trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal B * trkA2_lp p G) →
          ∀ Q : Pos → Pos, Measurable Q →
            trkA2_lp r (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal B * trkA2_lp r Q) :
    ∀ (φ : Pos → ℝ), trkA2_Mollifier φ →
      ∃ K : ℝ, 0 < K ∧
        ∀ (a r : ℝ), 0 < a → 3 ≤ r → ∀ Q : Pos → Pos, Measurable Q →
          trkA2_lp r (trkA2_DKQ φ a Q) ≤
            ENNReal.ofReal (K * r) * trkA2_lp r Q := by
  intro φ hφ
  obtain ⟨A₁, hA₁, hweakA⟩ := hweak φ hφ
  refine ⟨max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · intro a r ha hr3 Q hQ
    let p : ℝ := r / (r - 1)
    have hp_def : p = r / (r - 1) := rfl
    have hrm1 : 0 < r - 1 := by linarith
    have hp1 : 1 < p := by
      rw [hp_def, lt_div_iff₀ hrm1]
      linarith
    have hp2 : p < 2 := by
      rw [hp_def, div_lt_iff₀ hrm1]
      linarith
    have hp_sub1_pos : 0 < p - 1 := by linarith
    have hsub2_pos : 0 < 2 - p := by linarith
    let Bp : ℝ :=
      (p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)
    have hinner_pos :
        0 < p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p)) := by
      have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
      have h2 : 0 < 4 * (4 * Real.pi) ^ 2 / (2 - p) := by positivity
      have hsum : 0 < 2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p) := by
        linarith
      exact mul_pos (by linarith : 0 < p) hsum
    have hBp_pos : 0 < Bp := Real.rpow_pos_of_pos hinner_pos _
    have hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
        trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal Bp * trkA2_lp p G := by
      intro G hG hGs
      exact trkA2_interp_smooth_p_bound hφ ha hA₁ (hweakA a ha) hp1 hp2 hG hGs
    have hbound := hmeas φ hφ (a := a) (p := p) (r := r) ha hp1 (by linarith)
      hp_def (B := Bp) hBp_pos hstrong Q hQ
    have hBp_le : Bp ≤ max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1 * r :=
      trkA2_interpConstant_le_linear (A₂ := 4 * Real.pi) hA₁ (by positivity) hr3 hp_def
    calc trkA2_lp r (trkA2_DKQ φ a Q)
        ≤ ENNReal.ofReal Bp * trkA2_lp r Q := hbound
      _ ≤ ENNReal.ofReal (max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1 * r) *
            trkA2_lp r Q := by
          gcongr

end VPFPChaos.Tracking.A2
