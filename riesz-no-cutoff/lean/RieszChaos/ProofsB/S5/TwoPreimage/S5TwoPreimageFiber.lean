module

public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageGeneric
public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
public import RieszChaos.ProofsB.S7.S7Core

/-!
# Scaling facts and convex-neighbourhood section injectivity for `fiberX`

This file records the exact relation between the scaled ball
`Metric.ball (scalePhase b' h z₀) ρ` used by the local good-event estimates
and the `fiberScaledDist` neighbourhood of `S7Core`, proves convexity of that
ball, and applies the generic mean-value/coercivity lemma to the two
sections of `fiberX` on a convex scaled neighbourhood.
-/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos
open RieszChaos.ProofsB.S7
open scoped Real BigOperators

/-! ## Scaled balls and `fiberScaledDist` -/

/-- The scale-dependent ball of radius `ρ` in the coordinates
`(X,hV)/b'`. -/
noncomputable def scaledBall (b h : ℝ) (z₀ : Phase) (ρ : ℝ) : Set Phase :=
  (scalePhaseCLM b h) ⁻¹' Metric.ball (scalePhase b h z₀) ρ

lemma mem_scaledBall_iff {b h : ℝ} {z₀ : Phase} {ρ : ℝ} {z : Phase} :
    z ∈ scaledBall b h z₀ ρ ↔ ‖scalePhase b h z - scalePhase b h z₀‖ < ρ := by
  unfold scaledBall
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, scalePhaseCLM_apply]

/-- The scaled ball is exactly the metric ball of the local good-event
theorem. -/
lemma scaledBall_eq_metric_ball (b h : ℝ) (z₀ : Phase) (ρ : ℝ) :
    scaledBall b h z₀ ρ =
      {z : Phase | scalePhase b h z ∈ Metric.ball (scalePhase b h z₀) ρ} := rfl

/-- **Missing convexity fact made explicit:** the scale-dependent
neighbourhood is convex, because it is the inverse image of a ball under the
linear scaling map `scalePhase`. -/
lemma convex_scaledBall (b h : ℝ) (z₀ : Phase) (ρ : ℝ) :
    Convex ℝ (scaledBall b h z₀ ρ) := by
  unfold scaledBall
  exact (convex_ball (scalePhase b h z₀) ρ).linear_preimage (scalePhaseCLM b h).toLinearMap

/-- The scaled phase norm of a difference is exactly `fiberScaledDist`. -/
lemma norm_scalePhase_sub_eq_fiberScaledDist (b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (z z' : Phase) :
    ‖scalePhase b h (z - z')‖ = fiberScaledDist b h z z' := by
  rw [norm_scalePhase_eq hb hh]
  unfold fiberScaledDist
  simp [position, velocity, mul_comm]

/-- Membership in a scaled ball of radius `1` is `fiberScaledDist ≤ 1`. -/
lemma fiberScaledDist_le_one_iff_mem_closedBall (b h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (z z' : Phase) :
    fiberScaledDist b h z z' ≤ 1 ↔
      scalePhase b h z ∈ Metric.closedBall (scalePhase b h z') 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← scalePhase_sub,
    norm_scalePhase_sub_eq_fiberScaledDist b h hb hh]

/-! ## Quantitative section coercivity on a convex set -/

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
  {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
  {u : ℝ} {Z : Config N}

/-- **Quantitative position-section coercivity on a convex set.** On a
convex set `S` where the position-section derivative is within `1/20` of the
identity, two points with the same velocity satisfy
`(19/20)‖x-x'‖ ≤ ‖fiberX z - fiberX z'‖`. -/
theorem fiberX_x_coercive_of_convex
    {S : Set Phase} (hS : Convex ℝ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z))
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ))
    {z z' : Phase} (hz : z ∈ S) (hz' : z' ∈ S) (hvel : velocity z = velocity z') :
    (19 / 20 : ℝ) * ‖position z - position z'‖ ≤
      ‖fiberX α χ row flow n s N i j u Z z -
        fiberX α χ row flow n s N i j u Z z'‖ := by
  let x : Pos := position z
  let x' : Pos := position z'
  let v : Pos := velocity z
  let g : Pos → Pos := fun w => fiberX α χ row flow n s N i j u Z (w, v)
  have hsegS : ∀ w ∈ segment ℝ x x', (w, v) ∈ S := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨t, ht, rfl⟩
    have hvelcomb : (1 - t) • velocity z + t • velocity z' = v := by
      dsimp [v]
      rw [hvel]
      rw [← add_smul]
      have ht' : (1 - t) + t = (1 : ℝ) := by ring
      rw [ht']
      simp
    have hcombo : (1 - t) • z + t • z' =
        ((1 - t) • position z + t • position z', v) := by
      apply Prod.ext
      · rfl
      · simpa [v, position, velocity, hvelcomb] using hvelcomb
    have hmem : (1 - t) • z + t • z' ∈ S := by
      apply hS.segment_subset hz hz'
      rw [segment_eq_image]
      exact ⟨t, ht, rfl⟩
    rwa [hcombo] at hmem
  have hgdiff : ∀ w ∈ segment ℝ x x', DifferentiableAt ℝ g w := by
    intro w hw
    have h := hdiff (w, v) (hsegS w hw)
    simpa [g, v, position, velocity] using h
  have hgderiv : ∀ w ∈ segment ℝ x x',
      ‖fderiv ℝ g w - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) := by
    intro w hw
    have h := hderiv (w, v) (hsegS w hw)
    simpa [g, v, position, velocity] using h
  have hcoerc := norm_sub_le_of_convex_fderiv_close_id
    (convex_segment x x') hgdiff (by norm_num) (by norm_num) hgderiv
    (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
  have hnum : (1 - (1 / 20 : ℝ)) = (19 / 20 : ℝ) := by norm_num
  rw [hnum] at hcoerc
  have hEqx : g x = fiberX α χ row flow n s N i j u Z z := by
    exact congrArg (fun p : Phase => fiberX α χ row flow n s N i j u Z p)
      (show (x, v) = z from Prod.eta z)
  have hp' : (x', v) = z' := by
    apply Prod.ext
    · rfl
    · exact hvel
  have hEqx' : g x' = fiberX α χ row flow n s N i j u Z z' :=
    congrArg (fun p : Phase => fiberX α χ row flow n s N i j u Z p) hp'
  simpa [x, x', hEqx, hEqx'] using hcoerc

/-- **Quantitative velocity-section coercivity on a convex set.** On a convex
set `S` where the velocity-section derivative is within `(1/20) u` of
`u • id`, two points with the same position satisfy
`(19/20) u ‖v-v'‖ ≤ ‖fiberX z - fiberX z'‖`. -/
theorem fiberX_v_coercive_of_convex
    {S : Set Phase} (hS : Convex ℝ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z))
    (hu : 0 < u)
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u)
    {z z' : Phase} (hz : z ∈ S) (hz' : z' ∈ S) (hpos : position z = position z') :
    (19 / 20 : ℝ) * u * ‖velocity z - velocity z'‖ ≤
      ‖fiberX α χ row flow n s N i j u Z z -
        fiberX α χ row flow n s N i j u Z z'‖ := by
  let v : Pos := velocity z
  let v' : Pos := velocity z'
  let x0 : Pos := position z
  let g : Pos → Pos := fun w => fiberX α χ row flow n s N i j u Z (x0, w)
  have hsegS : ∀ w ∈ segment ℝ v v', (x0, w) ∈ S := by
    intro w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨t, ht, rfl⟩
    have hposcomb : (1 - t) • position z + t • position z' = x0 := by
      dsimp [x0]
      rw [hpos]
      rw [← add_smul]
      have ht' : (1 - t) + t = (1 : ℝ) := by ring
      rw [ht']
      simp
    have hcombo : (1 - t) • z + t • z' =
        (x0, (1 - t) • velocity z + t • velocity z') := by
      apply Prod.ext
      · simpa [x0, position, velocity, hposcomb] using hposcomb
      · rfl
    have hmem : (1 - t) • z + t • z' ∈ S := by
      apply hS.segment_subset hz hz'
      rw [segment_eq_image]
      exact ⟨t, ht, rfl⟩
    rwa [hcombo] at hmem
  have hgdiff : ∀ w ∈ segment ℝ v v', DifferentiableAt ℝ g w := by
    intro w hw
    have h := hdiff (x0, w) (hsegS w hw)
    simpa [g, x0, position, velocity] using h
  have hgderiv : ∀ w ∈ segment ℝ v v',
      ‖fderiv ℝ g w - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u := by
    intro w hw
    have h := hderiv (x0, w) (hsegS w hw)
    simpa [g, x0, position, velocity] using h
  have hcoerc := norm_sub_le_of_convex_fderiv_close_scaled
    (convex_segment v v') hgdiff u hu hgderiv
    (left_mem_segment ℝ v v') (right_mem_segment ℝ v v')
  have hp : (x0, v) = z := by
    apply Prod.ext
    · rfl
    · rfl
  have hp' : (x0, v') = z' := by
    apply Prod.ext
    · exact hpos
    · rfl
  have hEqv : g v = fiberX α χ row flow n s N i j u Z z :=
    congrArg (fun p : Phase => fiberX α χ row flow n s N i j u Z p) hp
  have hEqv' : g v' = fiberX α χ row flow n s N i j u Z z' :=
    congrArg (fun p : Phase => fiberX α χ row flow n s N i j u Z p) hp'
  simpa [v, v', hEqv, hEqv'] using hcoerc

/-- **Section injectivity on a convex set** from the identity-perturbation
bound. -/
theorem fiberX_x_eq_of_convex
    {S : Set Phase} (hS : Convex ℝ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z))
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ))
    {z z' : Phase} (hz : z ∈ S) (hz' : z' ∈ S)
    (hvel : velocity z = velocity z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    position z = position z' := by
  have h := fiberX_x_coercive_of_convex hS hdiff hderiv hz hz' hvel
  have hzero : (19 / 20 : ℝ) * ‖position z - position z'‖ ≤ 0 := by
    simpa [hX] using h
  have hpos : 0 < (19 / 20 : ℝ) := by norm_num
  have hnorm0 : ‖position z - position z'‖ = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖position z - position z'‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hpos hposnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Section injectivity on a convex set** from the scaled-perturbation
bound. -/
theorem fiberX_v_eq_of_convex
    {S : Set Phase} (hS : Convex ℝ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z))
    (hu : 0 < u)
    (hderiv : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u)
    {z z' : Phase} (hz : z ∈ S) (hz' : z' ∈ S)
    (hpos : position z = position z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    velocity z = velocity z' := by
  have h := fiberX_v_coercive_of_convex hS hdiff hu hderiv hz hz' hpos
  have hzero : (19 / 20 : ℝ) * u * ‖velocity z - velocity z'‖ ≤ 0 := by
    simpa [hX] using h
  have hcoef : 0 < (19 / 20 : ℝ) * u := by positivity
  have hnorm0 : ‖velocity z - velocity z'‖ = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖velocity z - velocity z'‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hcoef hposnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Section injectivity on the scale-dependent convex neighbourhood**:
the scaled ball `scaledBall b' h z₀ ρ` is convex, so the derivative
perturbation bounds on it give equality for two good preimages lying on the
same position/velocity line. -/
theorem fiberX_x_eq_on_scaledBall
    (b h ρ : ℝ) (z₀ : Phase)
    (hdiff : ∀ z ∈ scaledBall b h z₀ ρ,
      DifferentiableAt ℝ
        (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
        (position z))
    (hderiv : ∀ z ∈ scaledBall b h z₀ ρ,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ))
    {z z' : Phase} (hz : z ∈ scaledBall b h z₀ ρ) (hz' : z' ∈ scaledBall b h z₀ ρ)
    (hvel : velocity z = velocity z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    position z = position z' :=
  fiberX_x_eq_of_convex (convex_scaledBall b h z₀ ρ) hdiff hderiv hz hz' hvel hX

theorem fiberX_v_eq_on_scaledBall
    (b h ρ : ℝ) (z₀ : Phase)
    (hdiff : ∀ z ∈ scaledBall b h z₀ ρ,
      DifferentiableAt ℝ
        (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
        (velocity z))
    (hu : 0 < u)
    (hderiv : ∀ z ∈ scaledBall b h z₀ ρ,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ) * u)
    {z z' : Phase} (hz : z ∈ scaledBall b h z₀ ρ) (hz' : z' ∈ scaledBall b h z₀ ρ)
    (hpos : position z = position z')
    (hX : fiberX α χ row flow n s N i j u Z z =
      fiberX α χ row flow n s N i j u Z z') :
    velocity z = velocity z' :=
  fiberX_v_eq_of_convex (convex_scaledBall b h z₀ ρ) hdiff hu hderiv hz hz' hpos hX

end RieszChaos.ProofsB.S5TwoPreimage
