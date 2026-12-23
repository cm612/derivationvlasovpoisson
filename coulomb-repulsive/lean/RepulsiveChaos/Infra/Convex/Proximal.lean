module

public import RepulsiveChaos.Infra.Convex.Support

/-! Proximal minimization and its exact characterization by supporting
slopes. The objective is coercive already on a fixed ball about the datum. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter
open scoped Topology

private noncomputable def proxObj {d : ℕ} (φ : Space d → ℝ) (y x : Space d) : ℝ :=
  φ x + ‖x-y‖^2 / 2

private theorem prox_min {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (y : Space d) :
    ∃ x, ∀ z, proxObj φ y x ≤ proxObj φ y z := by
  let B := Metric.closedBall y 3
  have hy : y ∈ B := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall y 3).exists_isMinOn ⟨y,hy⟩
    ((hφ.2.continuous.add (((continuous_id.sub continuous_const).norm.pow 2).div_const 2)).continuousOn
      : ContinuousOn (proxObj φ y) B)
  refine ⟨x,fun z => ?_⟩
  by_cases hz : z ∈ B
  · exact hmin hz
  · apply (hmin hy).trans
    have hlarge : 3 < ‖z-y‖ := by
      have h : ¬ dist z y ≤ 3 := hz
      simpa [dist_eq_norm] using lt_of_not_ge h
    have hLip := hφ.2.dist_le_mul y z
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hLip
    rw [dist_comm y z, dist_eq_norm] at hLip
    change φ y + ‖y-y‖^2/2 ≤ φ z + ‖z-y‖^2/2
    rw [sub_self,norm_zero]
    nlinarith [(abs_le.mp hLip).2,
      mul_nonneg (show 0 ≤ ‖z-y‖-3 by linarith) (norm_nonneg (z-y))]

private theorem prox_expansion {d : ℕ} (y x z : Space d) (t : ℝ) :
    ‖(x+t • (z-x))-y‖^2 =
      ‖x-y‖^2 + 2*t*inner ℝ (x-y) (z-x) + t^2*‖z-x‖^2 := by
  rw [show (x+t • (z-x))-y = (x-y)+t • (z-x) by abel,
    norm_add_sq_real, real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

private theorem prox_support {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {y x : Space d} (hmin : ∀ z, proxObj φ y x ≤ proxObj φ y z) :
    y-x ∈ supportSlopes φ x := by
  intro z
  let A := φ z-φ x + inner ℝ (x-y) (z-x)
  have h (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      0 ≤ A + (t/2)*‖z-x‖^2 := by
    have hc := hφ.1.2 (mem_univ x) (mem_univ z)
      (show 0 ≤ 1-t by linarith) ht.le (show 1-t+t=1 by ring)
    have he : (1-t) • x + t • z = x + t • (z-x) := by
      rw [sub_smul,one_smul,smul_sub]; abel
    rw [he] at hc
    simp only [smul_eq_mul] at hc
    have hmin' := hmin (x+t • (z-x))
    unfold proxObj at hmin'
    rw [prox_expansion] at hmin'
    apply nonneg_of_mul_nonneg_right ?_ ht
    dsimp [A]
    linarith
  have htend : Tendsto (fun t : ℝ => A+(t/2)*‖z-x‖^2) (𝓝[>] 0) (𝓝 A) := by
    have hc : Continuous (fun t : ℝ => A+(t/2)*‖z-x‖^2) := by fun_prop
    have ht : Tendsto (fun t : ℝ => A+(t/2)*‖z-x‖^2) (𝓝[>] (0 : ℝ))
        (𝓝 (A+((0:ℝ)/2)*‖z-x‖^2)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have hA : 0 ≤ A := by
    apply ge_of_tendsto htend
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [hp,hq] with t ht ht'
    exact h t ht ht'.le
  change φ x + inner ℝ (y-x) (z-x) ≤ φ z
  dsimp [A] at hA
  rw [show y-x = -(x-y) by abel, inner_neg_left]
  linarith

private theorem monotone_support {d : ℕ} {φ : Space d → ℝ}
    {x z ξ ζ : Space d} (hx : ξ ∈ supportSlopes φ x) (hz : ζ ∈ supportSlopes φ z) :
    0 ≤ inner ℝ (ξ-ζ) (x-z) := by
  have hx' := hx z
  have hz' := hz x
  change φ x + inner ℝ ξ (z-x) ≤ φ z at hx'
  change φ z + inner ℝ ζ (x-z) ≤ φ x at hz'
  rw [show z-x = -(x-z) by abel,inner_neg_right] at hx'
  rw [inner_sub_left]
  linarith

/-- X3: the proximal point is characterized by the support relation, and
the two support inequalities give nonexpansiveness. -/
theorem prox_exists {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ P : Space d → Space d, LipschitzWith 1 P ∧
      ∀ y, y - P y ∈ supportSlopes φ (P y) ∧
        ∀ x, y-x ∈ supportSlopes φ x → x = P y := by
  choose P hP using fun y => prox_min hφ y
  have hs (y : Space d) : y-P y ∈ supportSlopes φ (P y) := prox_support hφ (hP y)
  have hstrong (y y' x x' : Space d)
      (hx : y-x ∈ supportSlopes φ x) (hx' : y'-x' ∈ supportSlopes φ x') :
      ‖x-x'‖ ≤ ‖y-y'‖ := by
    have hmon := monotone_support hx hx'
    rw [show y-x-(y'-x') = (y-y')-(x-x') by abel,inner_sub_left,
      real_inner_self_eq_norm_sq] at hmon
    have hc := abs_real_inner_le_norm (y-y') (x-x')
    by_contra! h
    have hp : 0 < ‖x-x'‖ := (norm_nonneg (y-y')).trans_lt h
    exact (not_lt_of_ge (show ‖x-x'‖^2 ≤ ‖y-y'‖*‖x-x'‖ by linarith [(abs_le.mp hc).2]))
      (by nlinarith [mul_pos (sub_pos.mpr h) hp])
  refine ⟨P, lipschitzWith_iff_dist_le_mul.2 (fun y y' => ?_), fun y => ⟨hs y, fun x hx => ?_⟩⟩
  · simpa [dist_eq_norm] using hstrong y y' (P y) (P y') (hs y) (hs y')
  · have h : ‖x-P y‖ ≤ 0 := by simpa using hstrong y y x (P y) hx (hs y)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg (x-P y))))

end RepulsiveChaos.ConvexProof
