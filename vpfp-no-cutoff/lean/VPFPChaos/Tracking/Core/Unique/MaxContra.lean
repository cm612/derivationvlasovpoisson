module

public import VPFPChaos.Tracking.Core.Unique.MaxQuad

/-!
# Interior contradiction for the maximum principle

For `w : ℝ → Phase → ℝ` and `F(s,z) = w s z − δ e^{K(t−s)} V(z) − δ/s` with
`V(z) = 1 + ‖z.1‖² + ‖z.2‖²`, a local maximum of `F` at an interior point `(s₀,z₀)`, together
with the backward equation of `w` at `(s₀,z₀)` and `‖E s₀ x‖ ≤ C₀`, is impossible when
`K ≥ 9 + C₀²`.

Main declaration: `trkCU_interior_false`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter
open scoped InnerProductSpace Topology

/-- The auxiliary function `F(s,z) = w(s,z) − δ e^{K(t−s)} V(z) − δ/s`, `V = 1+‖x‖²+‖v‖²`. -/
noncomputable def trkCU_F (w : ℝ → Phase → ℝ) (K δ t s : ℝ) (z : Phase) : ℝ :=
  w s z - δ * Real.exp (K * (t - s)) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - δ / s

/-- The gradient pairing as a directional derivative. -/
theorem trkCU_inner_gradient (f : Pos → ℝ) (x a : Pos) :
    inner ℝ a (gradient f x) = fderiv ℝ f x a := by
  rw [real_inner_comm]
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

/-- Time derivative of `r ↦ F(r, z₀)` at `s₀ > 0`. -/
theorem trkCU_time_deriv {w : ℝ → Phase → ℝ} {K δ t s₀ : ℝ} {z₀ : Phase} (hs0 : 0 < s₀)
    (hwr : DifferentiableAt ℝ (fun r => w r z₀) s₀) :
    HasDerivAt (fun r => trkCU_F w K δ t r z₀)
      (deriv (fun r => w r z₀) s₀
        - δ * (Real.exp (K * (t - s₀)) * (-K)) * (1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2)
        - -(δ / s₀ ^ 2)) s₀ := by
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (K * (t - r)))
      (Real.exp (K * (t - s₀)) * (-K)) s₀ := by
    have h1 : HasDerivAt (fun r : ℝ => K * (t - r)) (K * (-1)) s₀ :=
      ((hasDerivAt_id' s₀).const_sub t).const_mul K
    exact (h1.exp).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun r : ℝ => δ / r) (-(δ / s₀ ^ 2)) s₀ := by
    have h1 := (hasDerivAt_const s₀ δ).div (hasDerivAt_id' s₀) hs0.ne'
    convert h1 using 1
    ring
  have hw : HasDerivAt (fun r => w r z₀) (deriv (fun r => w r z₀) s₀) s₀ := hwr.hasDerivAt
  exact (hw.sub ((hexp.const_mul δ).mul_const (1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2))).sub hdiv

/-- The interior contradiction: a local maximum of `F` at an interior point is impossible. -/
theorem trkCU_interior_false {w : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos} {ν C₀ t δ K s₀ : ℝ}
    {z₀ : Phase}
    (hδ : 0 < δ) (hs0 : 0 < s₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hK : 9 + C₀ ^ 2 ≤ K)
    (hE : ∀ x : Pos, ‖E s₀ x‖ ≤ C₀)
    (hwC2 : ContDiff ℝ 2 (fun z : Phase => w s₀ z))
    (hwr : DifferentiableAt ℝ (fun r => w r z₀) s₀)
    (hpde : fderiv ℝ (fun r => w r z₀) s₀ 1
      + inner ℝ z₀.2 (gradient (fun x => w s₀ (x, z₀.2)) z₀.1)
      + inner ℝ (E s₀ z₀.1) (gradient (fun v => w s₀ (z₀.1, v)) z₀.2)
      + ν * Laplacian.laplacian (fun v => w s₀ (z₀.1, v)) z₀.2 = 0)
    (hmax : ∀ᶠ p in 𝓝 (s₀, z₀), trkCU_F w K δ t p.1 p.2 ≤ trkCU_F w K δ t s₀ z₀) :
    False := by
  -- the four slices of the local maximum
  have hLT : IsLocalMax (fun r => trkCU_F w K δ t r z₀) s₀ :=
    ((continuous_id.prodMk continuous_const).tendsto s₀).eventually hmax
  have hLX : IsLocalMax (fun x : Pos => trkCU_F w K δ t s₀ (x, z₀.2)) z₀.1 :=
    ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto z₀.1).eventually
      hmax
  have hLV : IsLocalMax (fun v : Pos => trkCU_F w K δ t s₀ (z₀.1, v)) z₀.2 :=
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto z₀.2).eventually
      hmax
  -- time derivative
  have hTd := trkCU_time_deriv (K := K) (δ := δ) (t := t) hs0 hwr
  have hT0 := hLT.hasDerivAt_eq_zero hTd
  have hD : fderiv ℝ (fun r => w r z₀) s₀ 1 = deriv (fun r => w r z₀) s₀ := rfl
  -- x-slice
  have hfx : DifferentiableAt ℝ (fun x : Pos => w s₀ (x, z₀.2)) z₀.1 :=
    ((hwC2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) z₀.1
  have hmx : IsLocalMax (fun x : Pos => w s₀ (x, z₀.2) - δ * Real.exp (K * (t - s₀)) * ‖x‖ ^ 2
      - (δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.2‖ ^ 2) + δ / s₀)) z₀.1 := by
    have hfun : (fun x : Pos => w s₀ (x, z₀.2) - δ * Real.exp (K * (t - s₀)) * ‖x‖ ^ 2
        - (δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.2‖ ^ 2) + δ / s₀))
        = fun x : Pos => trkCU_F w K δ t s₀ (x, z₀.2) := by
      funext x
      unfold trkCU_F
      ring
    rw [hfun]
    exact hLX
  have hxd := trkCU_first_order (f := fun x : Pos => w s₀ (x, z₀.2))
    (c := δ * Real.exp (K * (t - s₀)))
    (k := δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.2‖ ^ 2) + δ / s₀) hfx hmx z₀.2
  -- v-slice: first order and Laplacian
  have hfv : DifferentiableAt ℝ (fun v : Pos => w s₀ (z₀.1, v)) z₀.2 :=
    ((hwC2.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) z₀.2
  have hmv : IsLocalMax (fun v : Pos => w s₀ (z₀.1, v) - δ * Real.exp (K * (t - s₀)) * ‖v‖ ^ 2
      - (δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.1‖ ^ 2) + δ / s₀)) z₀.2 := by
    have hfun : (fun v : Pos => w s₀ (z₀.1, v) - δ * Real.exp (K * (t - s₀)) * ‖v‖ ^ 2
        - (δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.1‖ ^ 2) + δ / s₀))
        = fun v : Pos => trkCU_F w K δ t s₀ (z₀.1, v) := by
      funext v
      unfold trkCU_F
      ring
    rw [hfun]
    exact hLV
  have hvd := trkCU_first_order (f := fun v : Pos => w s₀ (z₀.1, v))
    (c := δ * Real.exp (K * (t - s₀)))
    (k := δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.1‖ ^ 2) + δ / s₀) hfv hmv (E s₀ z₀.1)
  have hCv : ContDiff ℝ 2 (fun v : Pos => w s₀ (z₀.1, v)) :=
    hwC2.comp (contDiff_const.prodMk contDiff_id)
  have hlapv := trkCU_lap_slice (f := fun v : Pos => w s₀ (z₀.1, v))
    (c := δ * Real.exp (K * (t - s₀)))
    (k := δ * Real.exp (K * (t - s₀)) * (1 + ‖z₀.1‖ ^ 2) + δ / s₀) (x₀ := z₀.2) hCv hmv
  -- the pairings of the backward equation
  have hgx := trkCU_inner_gradient (fun x => w s₀ (x, z₀.2)) z₀.1 z₀.2
  have hgv := trkCU_inner_gradient (fun v => w s₀ (z₀.1, v)) z₀.2 (E s₀ z₀.1)
  have hcomm : inner ℝ z₀.2 (E s₀ z₀.1) = inner ℝ (E s₀ z₀.1) z₀.2 := real_inner_comm _ _
  -- the quadratic inequality
  have hineq := trkCU_ineq C₀ ν z₀.1 z₀.2 (E s₀ z₀.1) hν1 (hE z₀.1)
  have hV0 : (0 : ℝ) ≤ 1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2 := by positivity
  have hKV : 2 * inner ℝ z₀.1 z₀.2 + 2 * inner ℝ (E s₀ z₀.1) z₀.2 + 6 * ν
      ≤ K * (1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2) :=
    le_trans hineq (mul_le_mul_of_nonneg_right hK hV0)
  have he : 0 < Real.exp (K * (t - s₀)) := Real.exp_pos _
  have hmain := mul_nonneg (mul_nonneg hδ.le he.le) (sub_nonneg.mpr hKV)
  have hνL := mul_le_mul_of_nonneg_left hlapv hν0
  have hpos : 0 < δ / s₀ ^ 2 := by positivity
  rw [hcomm] at hvd
  linarith [hxd, hvd, hpde, hT0, hD, hgx, hgv, hνL, hmain, hpos]

end VPFPChaos.Tracking.Core
