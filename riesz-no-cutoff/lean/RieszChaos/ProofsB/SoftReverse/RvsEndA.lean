module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput
public import RieszChaos.ProofsB.SoftReverse.RvsDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- The log-scale `softLogScale σ N` equals `σ log N` for `N ≥ 1`. -/
lemma rvsEnd_softLogScale (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    softLogScale σ N = σ * Real.log N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold softLogScale softCutoffScale
  rw [one_div, Real.log_inv, Real.log_rpow hN']
  ring

/-- Lower bound `‖(1 + (1-p) h) x‖ ≥ (7/8) ‖x‖` from `‖h x‖ ≤ ‖x‖/8`. -/
lemma rvsEnd_norm_lower {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : RvsV m) :
    (7 / 8) * ‖x‖ ≤ ‖((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) x‖ := by
  have hx : ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) x = x + (1 - p) • h x := by
    simp
  rw [hx]
  have h1 : ‖(1 - p) • h x‖ ≤ (1 / 8) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p)]
    have h2 : (1 - p) ≤ 1 := by linarith
    calc (1 - p) * ‖h x‖ ≤ 1 * ‖h x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (1 / 8) * ‖x‖ := by linarith [hop x]
  have h3 := norm_sub_le (x + (1 - p) • h x) ((1 - p) • h x)
  rw [add_sub_cancel_right] at h3
  linarith

/-- If `hp ∘ (1 + (1-p) h) = p h` with `‖h x‖ ≤ ‖x‖/8`, then `‖hp‖ ≤ (8/7) p ‖h‖`. -/
theorem rvsEnd_hp_norm {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcomp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) :
    ‖hp‖ ≤ (8 / 7) * p * ‖h‖ := by
  set M : RvsV m →L[ℝ] RvsV m := (1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h with hM
  have hlow : ∀ x, ‖x‖ ≤ (8 / 7) * ‖M x‖ := fun x => by
    have := rvsEnd_norm_lower h hop hp0 hp1 x
    rw [← hM] at this
    linarith
  have hinj : Function.Injective M.toLinearMap := by
    intro x y hxy
    have hxy' : M x = M y := hxy
    have h0 : M (x - y) = 0 := by rw [map_sub, hxy', sub_self]
    have h1 := hlow (x - y)
    rw [h0, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  refine ContinuousLinearMap.opNorm_le_bound hp (by positivity) (fun y => ?_)
  obtain ⟨x, hx⟩ := hsurj y
  have hxy : M x = y := hx
  rw [← hxy]
  have hy : hp (M x) = p • h x := by
    have := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T x) hcomp
    simpa using this
  rw [hy, norm_smul, Real.norm_of_nonneg hp0]
  have hhx : ‖h x‖ ≤ ‖h‖ * ‖x‖ := h.le_opNorm x
  have hx' := hlow x
  calc p * ‖h x‖ ≤ p * (‖h‖ * ‖x‖) := mul_le_mul_of_nonneg_left hhx hp0
    _ ≤ p * (‖h‖ * ((8 / 7) * ‖M x‖)) := by
        apply mul_le_mul_of_nonneg_left _ hp0
        exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
    _ = (8 / 7) * p * ‖h‖ * ‖M x‖ := by ring

end RieszChaos.ProofsB
