module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Grad1

/-!
# zsp_11: velocity gradient of the recentred truncation `Q~`

Generic form. With `a ≥ 0`, `φ ∈ [0,1]` of bounded support, `φ a ≤ K`, `|Q| ≤ W a a'`,
`‖beG Q‖ ≤ W a a'`, `a ‖∇_vφ‖ ≤ D2`, `∫ a ≤ Ca`:
`‖beG Q~ z z'‖ ≤ W (K² + D2 K + Ca K + Ca D2)`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric

namespace RieszChaos.ProofsB

variable {μ : Measure RieszChaos.Phase}

theorem zsp11_beG_Qt_bound [IsProbabilityMeasure μ] {φ a : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W Ca R K D2 : ℝ}
    (hφC : ContDiff ℝ 1 φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ R)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hW : 0 ≤ W) (ha0 : ∀ u, 0 ≤ a u) (hai : Integrable a μ) (hCa : ∫ u, a u ∂μ ≤ Ca)
    (hK : ∀ z, φ z * a z ≤ K) (hK0 : 0 ≤ K)
    (hQb : ∀ z u, |Q z u| ≤ W * a z * a u)
    (hgb : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * a z * a u)
    (hA2 : ∀ (x v : Pos), ‖fderiv ℝ (fun v' : Pos => φ (x, v')) v‖ * a (x, v) ≤ D2)
    (hD2 : 0 ≤ D2)
    (z y : RieszChaos.Phase) :
    ‖RieszChaos.Proofs.beG (zsp11_Qt μ φ Q) z y‖ ≤
      W * K * K + W * D2 * K + W * Ca * K + W * Ca * D2 := by
  have hCa0 : 0 ≤ Ca := le_trans (integral_nonneg ha0) hCa
  have hφ1' : ∀ u, |φ u| ≤ 1 := fun u => by rw [abs_of_nonneg (hφ0 u)]; exact hφ1 u
  have hIc := (zsp11_I_contDiff hφC.continuous hφ0 hφ1 hφR hQ hQi).1
  have hIdiff : Differentiable ℝ (zsp11_I μ φ Q) := hIc.differentiable (by norm_num)
  have hQdiff : Differentiable ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.differentiable (by norm_num)
  have hφdiff : Differentiable ℝ φ := hφC.differentiable (by norm_num)
  -- velocity slices are differentiable
  have hsl : ∀ x v : Pos, HasFDerivAt (fun v' : Pos => ((x, v') : RieszChaos.Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) v := fun x v => hasFDerivAt_prodMk_right x v
  have hslD : ∀ (F : RieszChaos.Phase → ℝ), Differentiable ℝ F → ∀ x v : Pos,
      DifferentiableAt ℝ (fun v' : Pos => F (x, v')) v := fun F hF x v =>
    ((hF (x, v)).hasFDerivAt.comp v (hsl x v)).differentiableAt
  have hAd := hslD φ hφdiff
  have hIad := hslD (zsp11_I μ φ Q) hIdiff
  have hBd : ∀ x v : Pos, DifferentiableAt ℝ (fun v' : Pos => Q (x, v') y) v := by
    intro x v
    have h1 : HasFDerivAt (fun u : Pos => ((x, u), y))
        ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) v :=
      (hasFDerivAt_prodMk_right x v).prodMk (hasFDerivAt_const y v)
    exact ((hQdiff ((x, v), y)).hasFDerivAt.comp v h1).differentiableAt
  -- the velocity-slice function of `Q~`
  have hfun : (fun v' : Pos => zsp11_Qt μ φ Q (z.1, v') y) = fun v' : Pos =>
      φ y * (φ (z.1, v') * Q (z.1, v') y) - φ (z.1, v') * zsp11_I μ φ Q (z.1, v')
        - zsp11_c μ φ Q y + zsp11_c0 μ φ Q := by
    funext v'
    unfold zsp11_Qt zsp11_c
    ring
  rw [RieszChaos.Proofs.beG, zsp11_norm_gradient, hfun]
  have hA' := (hAd z.1 z.2).hasFDerivAt
  have hB' := (hBd z.1 z.2).hasFDerivAt
  have hI' := (hIad z.1 z.2).hasFDerivAt
  have hAB : HasFDerivAt (fun v' : Pos => φ (z.1, v') * Q (z.1, v') y) _ z.2 := hA'.mul hB'
  have hAI : HasFDerivAt (fun v' : Pos => φ (z.1, v') * zsp11_I μ φ Q (z.1, v')) _ z.2 :=
    hA'.mul hI'
  have hDf : HasFDerivAt (fun v' : Pos => φ y * (φ (z.1, v') * Q (z.1, v') y)
      - φ (z.1, v') * zsp11_I μ φ Q (z.1, v') - zsp11_c μ φ Q y + zsp11_c0 μ φ Q) _ z.2 :=
    (((hAB.const_mul (φ y)).sub hAI).sub_const (zsp11_c μ φ Q y)).add_const (zsp11_c0 μ φ Q)
  rw [hDf.fderiv]
  -- numeric facts
  have hP0 : 0 ≤ φ y := hφ0 y
  have hA0 : 0 ≤ φ z := hφ0 z
  have hay : 0 ≤ a y := ha0 y
  have haz : 0 ≤ a z := ha0 z
  have hKφy : φ y * a y ≤ K := hK y
  have hKφz : φ z * a z ≤ K := hK z
  have hdBn : ‖fderiv ℝ (fun v' : Pos => Q (z.1, v') y) z.2‖ = ‖RieszChaos.Proofs.beG Q z y‖ := by
    rw [← zsp11_norm_gradient]; rfl
  have hdB_le : ‖fderiv ℝ (fun v' : Pos => Q (z.1, v') y) z.2‖ ≤ W * a z * a y := by
    rw [hdBn]; exact hgb z y
  have hdA2 : ‖fderiv ℝ (fun v' : Pos => φ (z.1, v')) z.2‖ * a z ≤ D2 := hA2 z.1 z.2
  have hdI_le : ‖fderiv ℝ (fun v' : Pos => zsp11_I μ φ Q (z.1, v')) z.2‖ ≤ W * a z * Ca :=
    zsp11_Ia_slice_bound hφC.continuous hφ0 hφ1 hφR hQ hQi hW ha0 hai hCa hgb z.1 z.2
  have hI_le : |zsp11_I μ φ Q z| ≤ W * a z * Ca :=
    zsp11_I_bound hW ha0 hai hCa hφ1' hQb z
  have hQ_le : |Q z y| ≤ W * a z * a y := hQb z y
  set dA := fderiv ℝ (fun v' : Pos => φ (z.1, v')) z.2 with hdA
  set dB := fderiv ℝ (fun v' : Pos => Q (z.1, v') y) z.2 with hdB
  set dI := fderiv ℝ (fun v' : Pos => zsp11_I μ φ Q (z.1, v')) z.2 with hdI
  -- triangle inequality
  have h1 : ‖φ y • (φ z • dB + Q z y • dA)‖ ≤ φ y * (φ z * ‖dB‖ + |Q z y| * ‖dA‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA0]
  have h2 : ‖φ z • dI + zsp11_I μ φ Q z • dA‖ ≤ φ z * ‖dI‖ + |zsp11_I μ φ Q z| * ‖dA‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA0]
  have htri : ‖φ y • (φ z • dB + Q z y • dA) - (φ z • dI + zsp11_I μ φ Q z • dA)‖ ≤
      φ y * (φ z * ‖dB‖ + |Q z y| * ‖dA‖) + (φ z * ‖dI‖ + |zsp11_I μ φ Q z| * ‖dA‖) :=
    (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- the four products
  have q1 : φ y * (φ z * ‖dB‖) ≤ W * K * K := by
    calc φ y * (φ z * ‖dB‖) ≤ φ y * (φ z * (W * a z * a y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdB_le hA0) hP0
      _ = W * (φ z * a z) * (φ y * a y) := by ring
      _ ≤ W * K * K := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hKφz hW) hKφy
            (mul_nonneg hP0 hay) (mul_nonneg hW hK0)
  have q2 : φ y * (|Q z y| * ‖dA‖) ≤ W * D2 * K := by
    have hstep : W * (‖dA‖ * a z) ≤ W * D2 := mul_le_mul_of_nonneg_left hdA2 hW
    calc φ y * (|Q z y| * ‖dA‖) ≤ φ y * ((W * a z * a y) * ‖dA‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le (norm_nonneg _)) hP0
      _ = W * (‖dA‖ * a z) * (φ y * a y) := by ring
      _ ≤ W * D2 * K := mul_le_mul hstep hKφy (mul_nonneg hP0 hay) (mul_nonneg hW hD2)
  have q3 : φ z * ‖dI‖ ≤ W * Ca * K := by
    calc φ z * ‖dI‖ ≤ φ z * (W * a z * Ca) := mul_le_mul_of_nonneg_left hdI_le hA0
      _ = W * Ca * (φ z * a z) := by ring
      _ ≤ W * Ca * K := mul_le_mul_of_nonneg_left hKφz (mul_nonneg hW hCa0)
  have q4 : |zsp11_I μ φ Q z| * ‖dA‖ ≤ W * Ca * D2 := by
    calc |zsp11_I μ φ Q z| * ‖dA‖ ≤ (W * a z * Ca) * ‖dA‖ :=
          mul_le_mul_of_nonneg_right hI_le (norm_nonneg _)
      _ = W * Ca * (‖dA‖ * a z) := by ring
      _ ≤ W * Ca * D2 := mul_le_mul_of_nonneg_left hdA2 (mul_nonneg hW hCa0)
  have hfin : φ y * (φ z * ‖dB‖ + |Q z y| * ‖dA‖) + (φ z * ‖dI‖ + |zsp11_I μ φ Q z| * ‖dA‖)
      ≤ W * K * K + W * D2 * K + W * Ca * K + W * Ca * D2 := by
    have e1 : φ y * (φ z * ‖dB‖ + |Q z y| * ‖dA‖) = φ y * (φ z * ‖dB‖) + φ y * (|Q z y| * ‖dA‖) := by
      ring
    linarith [q1, q2, q3, q4]
  exact htri.trans hfin

end RieszChaos.ProofsB
