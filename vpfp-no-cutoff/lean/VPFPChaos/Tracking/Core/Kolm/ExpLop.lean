module

public import VPFPChaos.Tracking.Core.Kolm.ExpGauss
public import VPFPChaos.Tracking.Core.Kolm.ExpPoint
public import VPFPChaos.Tracking.Core.Kolm.Bridge

/-!
# The Gaussian mean of the second-order kick polynomial equals the generator

For `L y = (0, √(2ν) • y)` and the kick base point `b = (z.2, E s z.1)`, the polynomial
`trkCK_Fy` (the second-order Taylor polynomial of `g` at `z` evaluated at `a = L y`, with
the deterministic part `h Dg b + (h²/2) D²g(b,b)`) has Gaussian mean `h · Lop + (h²/2) D²g(b,b)`
under `gaussPos h`.  This is the identity that turns the expansion into `trkCK_Lop`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal

/-- The linear map `y ↦ (0, √(2ν) • y)` from the noise space into the phase space. -/
noncomputable def trkCK_Lmap (ν : ℝ) : Pos →L[ℝ] (Pos × Pos) :=
  (ContinuousLinearMap.inr ℝ Pos Pos).comp (Real.sqrt (2 * ν) • ContinuousLinearMap.id ℝ Pos)

lemma trkCK_Lmap_apply (ν : ℝ) (y : Pos) :
    trkCK_Lmap ν y = ((0 : Pos), Real.sqrt (2 * ν) • y) := by
  simp [trkCK_Lmap]

/-- The second-order kick polynomial at the noise point `y`. -/
noncomputable def trkCK_Fy (g : Pos × Pos → ℝ) (z : Pos × Pos) (E : ℝ → Pos → Pos) (ν s h : ℝ)
    (y : Pos) : ℝ :=
  fderiv ℝ g z (trkCK_Lmap ν y) + h * fderiv ℝ g z (z.2, E s z.1)
    + (1 / 2 : ℝ) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (trkCK_Lmap ν y) (trkCK_Lmap ν y)
    + (h / 2) * (trkCK_bil (iteratedFDeriv ℝ 2 g z) (trkCK_Lmap ν y) (z.2, E s z.1)
        + trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (trkCK_Lmap ν y))
    + (h ^ 2 / 2) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1)

/-- The generator as a derivative expression: the drift, the noise part and the basis sum. -/
lemma trkCK_Lop_formula {E : ℝ → Pos → Pos} {ν s : ℝ} {g : Pos × Pos → ℝ} (hg : ContDiff ℝ 3 g)
    (z : Pos × Pos) :
    trkCK_Lop E ν s g z = fderiv ℝ g z (z.2, E s z.1) + ν * ∑ i,
      trkCK_bil (iteratedFDeriv ℝ 2 g z) ((0 : Pos), stdOrthonormalBasis ℝ Pos i)
        ((0 : Pos), stdOrthonormalBasis ℝ Pos i) := by
  rw [trkCK_Lop_eq E ν s g (hg.of_le (by norm_num)) z]
  simp only [trkCK_bil_apply, iteratedFDeriv_one_apply]
  have hsplit : (z.2, E s z.1) = (z.2, (0 : Pos)) + ((0 : Pos), E s z.1) := by simp
  rw [hsplit, map_add]
  simp

/-- `L` applied to a basis vector gives the scaled phase-space vector `(0, √(2ν) e)`, and the
quadratic form of `L` is `2ν` times the form on `(0, e)`. -/
lemma trkCK_bil_Lmap (ν : ℝ) (hν : 0 ≤ ν) (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos × Pos) ℝ)
    (e : Pos) :
    trkCK_bil M (trkCK_Lmap ν e) (trkCK_Lmap ν e) = 2 * ν * trkCK_bil M ((0 : Pos), e) ((0 : Pos), e) := by
  have hv : ((0 : Pos), Real.sqrt (2 * ν) • e) = Real.sqrt (2 * ν) • ((0 : Pos), e) := by
    simp
  have hs : Real.sqrt (2 * ν) * Real.sqrt (2 * ν) = 2 * ν := Real.mul_self_sqrt (by linarith)
  rw [trkCK_Lmap_apply, hv]
  generalize Real.sqrt (2 * ν) = c at hs ⊢
  have hsm : ∀ (c : ℝ) (f : Pos × Pos →L[ℝ] ℝ) (v : Pos × Pos), (c • f) v = c • f v :=
    fun c f v => rfl
  simp only [map_smul, smul_eq_mul, hsm]
  rw [← hs]
  ring

/-- The Gaussian mean of the kick polynomial is `h · Lop + (h²/2) D²g(b,b)`. -/
theorem trkCK_Fy_integral {E : ℝ → Pos → Pos} {ν : ℝ} (hν : 0 ≤ ν) {g : Pos × Pos → ℝ}
    (hg : ContDiff ℝ 3 g) (z : Pos × Pos) {s h : ℝ} (hh : 0 ≤ h) :
    ∫ y, trkCK_Fy g z E ν s h y ∂(gaussPos h.toNNReal) =
      h * trkCK_Lop E ν s g z + (h ^ 2 / 2) *
        trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1) := by
  set M := iteratedFDeriv ℝ 2 g z with hM
  set b : Pos × Pos := (z.2, E s z.1) with hb
  set τ := h.toNNReal with hτdef
  have hτ : (τ : ℝ) = h := Real.coe_toNNReal h hh
  set ℓ := fderiv ℝ g z with hℓ
  set L := trkCK_Lmap ν with hL
  set B := trkCK_bil M with hBdef
  have hI1 : Integrable (fun y => ℓ (L y)) (gaussPos τ) := trkCK_integrable_lin τ (ℓ.comp L)
  have hI2 : Integrable (fun y => (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) :=
    (trkCK_integrable_bil τ B L).const_mul _
  have hI3 : Integrable (fun y => B (L y) b) (gaussPos τ) :=
    trkCK_integrable_lin τ ((ContinuousLinearMap.flip B b).comp L)
  have hI4 : Integrable (fun y => B b (L y)) (gaussPos τ) :=
    trkCK_integrable_lin τ ((B b).comp L)
  have hI12 : Integrable (fun y => ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) :=
    hI1.add hI2
  have hI34 : Integrable (fun y => ((τ : ℝ) / 2) * (B (L y) b + B b (L y))) (gaussPos τ) :=
    (hI3.add hI4).const_mul _
  have hfun : ∀ y, trkCK_Fy g z E ν s h y =
      (ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y) + ((τ : ℝ) / 2) * (B (L y) b + B b (L y)))
        + (h * ℓ b + (h ^ 2 / 2) * B b b) := by
    intro y
    simp only [trkCK_Fy, hτ, hℓ, hL, hM, hb, hBdef]
    ring
  have hP := trkCK_Pfun_integral τ (stdOrthonormalBasis ℝ Pos) L ℓ B b
  have hIP : Integrable (fun y => ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y)
      + ((τ : ℝ) / 2) * (B (L y) b + B b (L y))) (gaussPos τ) := hI12.add hI34
  have hcongr : (fun y => trkCK_Fy g z E ν s h y) =
      fun y => (ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y) + ((τ : ℝ) / 2) * (B (L y) b + B b (L y)))
        + (h * ℓ b + (h ^ 2 / 2) * B b b) := funext hfun
  have hsum : ∑ i, B (L (stdOrthonormalBasis ℝ Pos i)) (L (stdOrthonormalBasis ℝ Pos i)) =
      2 * ν * ∑ i, B ((0 : Pos), stdOrthonormalBasis ℝ Pos i) ((0 : Pos), stdOrthonormalBasis ℝ Pos i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => trkCK_bil_Lmap ν hν M _)
  rw [hcongr, integral_add hIP (integrable_const _), integral_const, hP, hsum, trkCK_Lop_formula hg z,
    hτ, probReal_univ, one_smul]
  ring

section ContBil

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

lemma trkCK_cont_bil_left (B : Φ →L[ℝ] Φ →L[ℝ] ℝ) (L : Pos →L[ℝ] Φ) (v : Φ) :
    Continuous (fun y : Pos => B (L y) v) :=
  ((ContinuousLinearMap.flip B v).continuous).comp L.continuous

lemma trkCK_cont_bil_right (B : Φ →L[ℝ] Φ →L[ℝ] ℝ) (L : Pos →L[ℝ] Φ) (v : Φ) :
    Continuous (fun y : Pos => B v (L y)) :=
  ((B v).continuous).comp L.continuous

lemma trkCK_cont_bil_diag (B : Φ →L[ℝ] Φ →L[ℝ] ℝ) (L : Pos →L[ℝ] Φ) :
    Continuous (fun y : Pos => B (L y) (L y)) :=
  B.continuous₂.comp (L.continuous.prodMk L.continuous)

end ContBil

/-- The kick polynomial is continuous in the noise variable. -/
lemma trkCK_Fy_continuous (g : Pos × Pos → ℝ) (z : Pos × Pos) (E : ℝ → Pos → Pos) (ν s h : ℝ) :
    Continuous (trkCK_Fy g z E ν s h) := by
  have hL : Continuous (trkCK_Lmap ν) := (trkCK_Lmap ν).continuous
  have c1 : Continuous (fun y : Pos => fderiv ℝ g z (trkCK_Lmap ν y)) :=
    (fderiv ℝ g z).continuous.comp hL
  have c3 : Continuous (fun y : Pos =>
      (1 / 2 : ℝ) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (trkCK_Lmap ν y) (trkCK_Lmap ν y)) :=
    continuous_const.mul (trkCK_cont_bil_diag _ _)
  have c4 : Continuous (fun y : Pos =>
      (h / 2) * (trkCK_bil (iteratedFDeriv ℝ 2 g z) (trkCK_Lmap ν y) (z.2, E s z.1)
        + trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (trkCK_Lmap ν y))) :=
    continuous_const.mul ((trkCK_cont_bil_left _ _ _).add (trkCK_cont_bil_right _ _ _))
  have c2 : Continuous (fun _ : Pos => h * fderiv ℝ g z (z.2, E s z.1)) := continuous_const
  have c5 : Continuous (fun _ : Pos =>
      (h ^ 2 / 2) * trkCK_bil (iteratedFDeriv ℝ 2 g z) (z.2, E s z.1) (z.2, E s z.1)) :=
    continuous_const
  exact (((c1.add c2).add c3).add c4).add c5

/-- The kick polynomial is integrable under the Gaussian. -/
lemma trkCK_Fy_integrable (g : Pos × Pos → ℝ) (z : Pos × Pos) (E : ℝ → Pos → Pos) (ν s h : ℝ)
    (hh : 0 ≤ h) : Integrable (trkCK_Fy g z E ν s h) (gaussPos h.toNNReal) := by
  set M := iteratedFDeriv ℝ 2 g z with hM
  set b : Pos × Pos := (z.2, E s z.1) with hb
  set τ := h.toNNReal with hτdef
  have hτ : (τ : ℝ) = h := Real.coe_toNNReal h hh
  set ℓ := fderiv ℝ g z with hℓ
  set L := trkCK_Lmap ν with hL
  set B := trkCK_bil M with hBdef
  have hI1 : Integrable (fun y => ℓ (L y)) (gaussPos τ) := trkCK_integrable_lin τ (ℓ.comp L)
  have hI2 : Integrable (fun y => (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) :=
    (trkCK_integrable_bil τ B L).const_mul _
  have hI3 : Integrable (fun y => B (L y) b) (gaussPos τ) :=
    trkCK_integrable_lin τ ((ContinuousLinearMap.flip B b).comp L)
  have hI4 : Integrable (fun y => B b (L y)) (gaussPos τ) :=
    trkCK_integrable_lin τ ((B b).comp L)
  have hI12 : Integrable (fun y => ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y)) (gaussPos τ) :=
    hI1.add hI2
  have hI34 : Integrable (fun y => ((τ : ℝ) / 2) * (B (L y) b + B b (L y))) (gaussPos τ) :=
    (hI3.add hI4).const_mul _
  have hIP : Integrable (fun y => ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y)
      + ((τ : ℝ) / 2) * (B (L y) b + B b (L y))) (gaussPos τ) := hI12.add hI34
  have hfun : trkCK_Fy g z E ν s h = fun y =>
      (ℓ (L y) + (1 / 2 : ℝ) * B (L y) (L y) + ((τ : ℝ) / 2) * (B (L y) b + B b (L y)))
        + (h * ℓ b + (h ^ 2 / 2) * B b b) := by
    funext y
    simp only [trkCK_Fy, hτ, hℓ, hL, hM, hb, hBdef]
    ring
  rw [hfun]
  exact hIP.add (integrable_const _)

end VPFPChaos.Tracking.Core
