module

public import VPFPChaos.Tracking.A4.Measurability
public import VPFPChaos.Tracking.A4.EndpointLipschitz
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A4 support: Lipschitz in velocity of `u` and the first gradient bound

Using the velocity-Lipschitz estimate of the reference endpoint
(`trkA4_end_velocity_lipschitz`) and the Lipschitz bound for `J_a`
(`trkA4_Ja_lipschitz`), we prove that the backward function `u(s,(x,v))` is Lipschitz in
`v` with constant `C h a⁻³`, uniformly in `x` and the noise law.  Since `gradient` is the
isometric image of `fderiv` (and is `0` at non-differentiable points), this yields the
first branch of `eq:back`: `‖G(s,z)‖ ≤ C (t-s) a⁻³`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The gradient is the isometric image of the Fréchet derivative. -/
lemma trkA4_norm_gradient_eq (f : Pos → ℝ) (x : Pos) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map (fderiv ℝ f x)

/-- `u(s, (x,v))` is Lipschitz in `v` with constant `C h a⁻³`, uniformly in `x`. -/
lemma trkA4_u_velocity_lipschitz {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    {ν T C₀ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (x v v' : Pos),
      |trkA4_u φ a W Φ s t y k (x, v) - trkA4_u φ a W Φ s t y k (x, v')| ≤
        C * a ^ (-(3 : ℝ)) * (t - s) * ‖v - v'‖ := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨CJ, hCJ0, hCJ⟩ := trkA4_Ja_lipschitz hφ
  obtain ⟨Cb, hCb0, hCb⟩ := trkA4_Ja_bound hφ
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  have hK0 : 0 ≤ CJ * Real.exp (C₀ * T ^ 2) :=
    mul_nonneg hCJ0 (Real.exp_pos _).le
  refine ⟨CJ * Real.exp (C₀ * T ^ 2), hK0, fun a ha x v v' => ?_⟩
  let z : Phase := (x, v)
  let z' : Phase := (x, v')
  let F : Phase → C(ℝ≥0, Pos) → ℝ := fun q w =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t q).1) k
  have hF_ae : ∀ q : Phase, AEStronglyMeasurable (F q) W := fun q =>
    (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k q).aestronglyMeasurable
  have hF_int : ∀ q : Phase, Integrable (F q) W := fun q =>
    Integrable.of_bound (hF_ae q) (Cb * a ^ (-(2 : ℝ)))
      (Filter.Eventually.of_forall (fun w => hCb a ha y ((trkA4_end Φ w s t q).1) k))
  -- pointwise difference bound
  have hpoint : ∀ w : C(ℝ≥0, Pos),
      ‖F z w - F z' w‖ ≤
        (CJ * a ^ (-(3 : ℝ)) * (t - s)) * Real.exp (C₀ * T ^ 2) * ‖v - v'‖ := by
    intro w
    have hJ := hCJ a ha y ((trkA4_end Φ w s t z).1) ((trkA4_end Φ w s t z').1) k
    have hend := trkA4_end_velocity_lipschitz hT hν hE_meas hE_bdd hE_lip hΦ w hs hst htT
      x v v'
    have hxn : ‖(trkA4_end Φ w s t z).1 - (trkA4_end Φ w s t z').1‖ ≤
        Real.exp (C₀ * T ^ 2) * (t - s) * ‖v - v'‖ := hend
    have hcomp : |F z w - F z' w| ≤
        CJ * a ^ (-(3 : ℝ)) * ‖(trkA4_end Φ w s t z).1 - (trkA4_end Φ w s t z').1‖ := hJ
    have hCJnn : 0 ≤ CJ * a ^ (-(3 : ℝ)) := mul_nonneg hCJ0 (Real.rpow_nonneg ha.le _)
    calc ‖F z w - F z' w‖ = |F z w - F z' w| := Real.norm_eq_abs _
      _ ≤ CJ * a ^ (-(3 : ℝ)) *
            ‖(trkA4_end Φ w s t z).1 - (trkA4_end Φ w s t z').1‖ := hcomp
      _ ≤ CJ * a ^ (-(3 : ℝ)) *
            (Real.exp (C₀ * T ^ 2) * (t - s) * ‖v - v'‖) :=
          mul_le_mul_of_nonneg_left hxn hCJnn
      _ = (CJ * a ^ (-(3 : ℝ)) * (t - s)) * Real.exp (C₀ * T ^ 2) * ‖v - v'‖ := by ring
  -- integrate the difference
  have hu_diff : trkA4_u φ a W Φ s t y k z - trkA4_u φ a W Φ s t y k z' =
      ∫ w, (F z w - F z' w) ∂W := by
    rw [trkA4_u_apply, trkA4_u_apply]
    exact (integral_sub (hF_int z) (hF_int z')).symm
  have hconst_int : Integrable (fun _ : C(ℝ≥0, Pos) =>
      (CJ * a ^ (-(3 : ℝ)) * (t - s)) * Real.exp (C₀ * T ^ 2) * ‖v - v'‖) W :=
    integrable_const _
  have hint_le : ‖∫ w, (F z w - F z' w) ∂W‖ ≤
      (CJ * Real.exp (C₀ * T ^ 2)) * a ^ (-(3 : ℝ)) * (t - s) * ‖v - v'‖ := by
    calc ‖∫ w, (F z w - F z' w) ∂W‖
        ≤ ∫ w, ‖F z w - F z' w‖ ∂W := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : C(ℝ≥0, Pos),
            (CJ * a ^ (-(3 : ℝ)) * (t - s)) * Real.exp (C₀ * T ^ 2) * ‖v - v'‖ ∂W := by
          refine integral_mono (hF_int z |>.sub (hF_int z')).norm hconst_int (fun w => ?_)
          exact hpoint w
      _ = ((CJ * a ^ (-(3 : ℝ)) * (t - s)) * Real.exp (C₀ * T ^ 2) * ‖v - v'‖) *
            W.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ = (CJ * Real.exp (C₀ * T ^ 2)) * a ^ (-(3 : ℝ)) * (t - s) * ‖v - v'‖ := by
          rw [probReal_univ, mul_one]; ring
  calc |trkA4_u φ a W Φ s t y k (x, v) - trkA4_u φ a W Φ s t y k (x, v')|
      = ‖trkA4_u φ a W Φ s t y k z - trkA4_u φ a W Φ s t y k z'‖ := by
        rw [Real.norm_eq_abs]
    _ = ‖∫ w, (F z w - F z' w) ∂W‖ := by rw [hu_diff]
    _ ≤ (CJ * Real.exp (C₀ * T ^ 2)) * a ^ (-(3 : ℝ)) * (t - s) * ‖v - v'‖ := hint_le

/-- First branch of `eq:back`: `‖G(s,z)‖ ≤ C (t-s) a⁻³`, uniformly in `z`. -/
theorem trkA4_G_norm_le_h {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    {ν T C₀ : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (y : Pos) (k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ z : Phase,
      ‖trkA4_G φ a W Φ s t y k z‖ ≤ C * a ^ (-(3 : ℝ)) * (t - s) := by
  obtain ⟨K, hK0, hK⟩ := trkA4_u_velocity_lipschitz hφ hT hν hE_meas hE_bdd hE_lip
    hW hΦ hs hst htT y k
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  refine ⟨K, hK0, fun a ha z => ?_⟩
  have hKn : 0 ≤ K * a ^ (-(3 : ℝ)) * (t - s) :=
    mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg ha.le _)) hh
  let g : Pos → ℝ := fun v => trkA4_u φ a W Φ s t y k (z.1, v)
  let L : ℝ≥0 := ⟨K * a ^ (-(3 : ℝ)) * (t - s), hKn⟩
  have hL : (L : ℝ) = K * a ^ (-(3 : ℝ)) * (t - s) := rfl
  have hLip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul (fun v v' => ?_)
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, hL]
    have hv := hK a ha z.1 v v'
    calc |g v - g v'| ≤ K * a ^ (-(3 : ℝ)) * (t - s) * ‖v - v'‖ := hv
      _ = (K * a ^ (-(3 : ℝ)) * (t - s)) * ‖v - v'‖ := by ring
  have hgrad : ‖gradient g z.2‖ ≤ K * a ^ (-(3 : ℝ)) * (t - s) := by
    by_cases hd : DifferentiableAt ℝ g z.2
    · rw [trkA4_norm_gradient_eq]
      have hfd := norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := z.2)
      rwa [hL] at hfd
    · rw [gradient_eq_zero_of_not_differentiableAt hd]
      simpa using hKn
  simpa [trkA4_G, g] using hgrad

end VPFPChaos.Tracking.A4
