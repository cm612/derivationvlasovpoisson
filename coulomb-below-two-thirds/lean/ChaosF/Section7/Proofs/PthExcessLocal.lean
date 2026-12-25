module

public import ChaosF.Section6.PredDefs
public import ChaosF.Level1.Proofs.MarkerProperties

/-! # Local Lipschitz control of the suffix marker -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set Filter MeasureTheory PartF.Level1
open scoped Topology NNReal

theorem pth_excess_lip (P : Prof) (hp : P.Ok) :
    ∃ C : ℝ, 0 < C ∧ LipschitzWith (Real.toNNReal C) P.ωm := by
  have hd : Continuous (deriv P.ωm) := hp.ωm.1.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (3.2 : ℝ)) (b := 3.8)).exists_bound_of_continuousOn hd.continuousOn
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, lipschitzWith_of_nnNorm_deriv_le (hp.ωm.1.differentiable (by simp)) ?_⟩
  intro x
  change ‖deriv P.ωm x‖ ≤ (Real.toNNReal C : ℝ)
  rw [Real.coe_toNNReal _ hC.le]
  by_cases hx : x ∈ Icc (3.2 : ℝ) 3.8
  · exact (hB x hx).trans (le_max_right _ _)
  · by_cases hlow : x < 3.2
    · have he : P.ωm =ᶠ[𝓝 x] (fun _ : ℝ => 1) :=
        (eventually_lt_nhds hlow).mono fun y hy => hp.ωm.2.2.1 y hy.le
      simpa only [he.deriv_eq, deriv_const, norm_zero] using hC.le
    · have hhigh : 3.8 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hlow, h⟩
      have he : P.ωm =ᶠ[𝓝 x] (fun _ : ℝ => 0) :=
        (eventually_gt_nhds hhigh).mono fun y hy => hp.ωm.2.2.2 y hy.le
      simpa only [he.deriv_eq, deriv_const, norm_zero] using hC.le

theorem pth_excess_marker_local {R Cω : ℝ} (hR : 0 < R) (E : ℝ → ℝ)
    (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (P : Prof) (hp : P.Ok)
    (hωL : LipschitzWith (Real.toNNReal Cω) P.ωm) (a T : ℝ) (x x' : ℝ → Pos) (δ : ℝ)
    (hδ : 0 ≤ δ) (hd : ∀ t ∈ Icc a T, E t ≠ 0 →
      (‖x t‖ ≤ 4 * R ∨ ‖x' t‖ ≤ 4 * R) → ‖x t - x' t‖ ≤ δ) :
    |markerW E x R P.ωm P.ψm a T - markerW E x' R P.ωm P.ψm a T| ≤ Cω * δ / R := by
  let ω := P.ωm
  let ψ := P.ψm
  have hω := hp.ωm.2.1
  have hω0 := hp.ωm.2.2.2
  have hψ0 := hp.ψm.nonneg
  have hψs := hp.ψm.support
  have hψ1 : (∫ ξ, ψ ξ) = 1 := hp.ψm.one
  have hψint : Integrable ψ := by
    by_contra hi
    rw [integral_undef hi] at hψ1
    norm_num at hψ1
  have hCω : 0 ≤ Cω := by
    by_contra hn
    have h0 := Real.toNNReal_of_nonpos (le_of_not_ge hn)
    have hh := hωL.dist_le_mul 0 3.8
    rw [h0, hp.ωm.2.2.1 0 (by norm_num), hω0 3.8 le_rfl] at hh
    norm_num [Real.dist_eq] at hh
  have hLip (p q : ℝ) : |ω p - ω q| ≤ Cω * |p - q| := by
    have hh := hωL.dist_le_mul p q
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hCω] at hh
    exact hh
  have hc : 0 ≤ Cω * δ / R := div_nonneg (mul_nonneg hCω hδ) hR.le
  have hT : ∀ (ξ : Pos), ‖ξ‖ ≤ 1 / 10 → ∀ (t : ℝ), t ∈ Icc a T →
      |E t * ω (R⁻¹ * ‖x t + R • ξ‖) - E t * ω (R⁻¹ * ‖x' t + R • ξ‖)| ≤ Cω * δ / R := by
    intro ξ hξ t ht
    by_cases hEt : E t = 0
    · rw [hEt, zero_mul, zero_mul, sub_zero, abs_zero]; exact hc
    · by_cases hnear : ‖x t‖ ≤ 4 * R ∨ ‖x' t‖ ≤ 4 * R
      · have hdt := hd t ht hEt hnear
        have hAB : |R⁻¹ * ‖x t + R • ξ‖ - R⁻¹ * ‖x' t + R • ξ‖| ≤ R⁻¹ * δ := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
          calc |‖x t + R • ξ‖ - ‖x' t + R • ξ‖| ≤ ‖(x t + R • ξ) - (x' t + R • ξ)‖ := abs_norm_sub_norm_le _ _
            _ = ‖x t - x' t‖ := by congr 1; abel
            _ ≤ δ := hdt
        rw [← mul_sub, abs_mul, abs_of_nonneg (hE t).1]
        calc E t * |ω (R⁻¹ * ‖x t + R • ξ‖) - ω (R⁻¹ * ‖x' t + R • ξ‖)|
            ≤ 1 * |ω (R⁻¹ * ‖x t + R • ξ‖) - ω (R⁻¹ * ‖x' t + R • ξ‖)| :=
              mul_le_mul_of_nonneg_right (hE t).2 (abs_nonneg _)
          _ ≤ Cω * |R⁻¹ * ‖x t + R • ξ‖ - R⁻¹ * ‖x' t + R • ξ‖| := by rw [one_mul]; exact hLip _ _
          _ ≤ Cω * (R⁻¹ * δ) := mul_le_mul_of_nonneg_left hAB hCω
          _ = Cω * δ / R := by ring
      · have hoff (v : Pos) (hv : 4 * R < ‖v‖) : ω (R⁻¹ * ‖v + R • ξ‖) = 0 := by
          have hn := norm_sub_le (v + R • ξ) (R • ξ)
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le] at hn
          have hξ' := mul_le_mul_of_nonneg_left hξ hR.le
          apply hω0
          apply (le_inv_mul_iff₀ hR).mpr
          linarith
        rw [hoff (x t) (lt_of_not_ge (fun h => hnear (Or.inl h))),
          hoff (x' t) (lt_of_not_ge (fun h => hnear (Or.inr h)))]
        simpa using hc
  have hsd : ∀ ξ : Pos, ‖ξ‖ ≤ 1 / 10 → |markerSup E x R ω a T ξ - markerSup E x' R ω a T ξ| ≤ Cω * δ / R := by
    intro ξ hξ
    rw [abs_le]
    constructor
    · have := markerSup_sub_le hE hω x' x R a T ξ hc (fun t ht => by rw [abs_sub_comm]; exact hT ξ hξ t ht)
      linarith
    · have := markerSup_sub_le hE hω x x' R a T ξ hc (fun t ht => hT ξ hξ t ht)
      linarith
  have hint : ∀ y : ℝ → Pos, Integrable (fun ξ : Pos => ψ ξ * markerSup E y R ω a T ξ) := by
    intro y
    refine Integrable.mono' hψint ?_ (ae_of_all _ fun ξ => ?_)
    · exact hψint.aestronglyMeasurable.mul
        (markerSup_measurable hE hω hωL.continuous y R a T).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 ξ)]
      refine mul_le_of_le_one_right (hψ0 ξ) ?_
      rw [abs_of_nonneg (markerSup_bounds hE hω y R a T ξ).1]
      exact (markerSup_bounds hE hω y R a T ξ).2
  have hbound : ∀ ξ : Pos, ‖ψ ξ * markerSup E x R ω a T ξ - ψ ξ * markerSup E x' R ω a T ξ‖
      ≤ ψ ξ * (Cω * δ / R) := by
    intro ξ
    by_cases hξ : ‖ξ‖ ≤ 1 / 10
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hψ0 ξ)]
      exact mul_le_mul_of_nonneg_left (hsd ξ hξ) (hψ0 ξ)
    · have hz : ψ ξ = 0 := hψs ξ (lt_of_not_ge hξ)
      rw [hz, zero_mul, zero_mul, sub_zero, norm_zero, zero_mul]
  rw [markerW_eq, markerW_eq, ← integral_sub (hint x) (hint x'), ← Real.norm_eq_abs]
  calc ‖∫ ξ, (ψ ξ * markerSup E x R ω a T ξ - ψ ξ * markerSup E x' R ω a T ξ)‖
      ≤ ∫ ξ, ψ ξ * (Cω * δ / R) :=
        norm_integral_le_of_norm_le (hψint.mul_const _) (ae_of_all _ hbound)
    _ = Cω * δ / R := by rw [integral_mul_const, hψ1, one_mul]

end ChaosF.Proofs
