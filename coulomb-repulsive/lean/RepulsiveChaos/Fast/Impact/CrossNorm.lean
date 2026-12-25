module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Infra.Convex.FiniteDim

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem crossNorm_radicand_nonneg (x y : Pos) : 0 ≤ ‖x‖^2*‖y‖^2-(inner ℝ x y)^2 := by
  have h := abs_real_inner_le_norm x y
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  rw [sq_abs,mul_pow] at hsq
  linarith

theorem crossNorm_nonneg (x y : Pos) : 0 ≤ crossNorm x y := Real.sqrt_nonneg _

theorem crossNorm_residual (x ω : Pos) (hw : ‖ω‖ = 1) :
    crossNorm x ω = ‖x-(inner ℝ x ω) • ω‖ := by
  unfold crossNorm
  rw [hw,one_pow,mul_one, ← real_inner_comm x ω, ← finiteDim_residual_sq ω x hw, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

theorem crossNorm_le_norm (x ω : Pos) (hw : ‖ω‖ = 1) : crossNorm x ω ≤ ‖x‖ := by
  unfold crossNorm
  rw [hw,one_pow,mul_one]
  exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq (norm_nonneg _))

theorem crossNorm_smul_right (c : ℝ) (x y : Pos) : crossNorm x (c • y) = |c| * crossNorm x y := by
  unfold crossNorm
  rw [norm_smul,Real.norm_eq_abs,real_inner_smul_right,mul_pow,sq_abs,mul_pow]
  rw [show ‖x‖^2*(c^2*‖y‖^2)-c^2*(inner ℝ x y)^2 = c^2*(‖x‖^2*‖y‖^2-(inner ℝ x y)^2) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

theorem crossNorm_symm (x y : Pos) : crossNorm x y = crossNorm y x := by
  unfold crossNorm
  rw [mul_comm (‖x‖^2), real_inner_comm x y]

/-- P4.1: norm of the perpendicular component and elementary symmetries. -/
theorem crossNorm_facts :
    (∀ x ω : Pos, ‖ω‖ = 1 → crossNorm x ω = ‖x - (inner ℝ x ω) • ω‖) ∧
    (∀ x ω : Pos, ‖ω‖ = 1 → crossNorm x ω ≤ ‖x‖) ∧
    (∀ u v : Pos, ‖u‖ = 1 → ‖v‖ = 1 → crossNorm u v = sineAngle u v) ∧
    (∀ (c : ℝ) (x y : Pos), crossNorm x (c • y) = |c| * crossNorm x y) ∧
    (∀ x y : Pos, crossNorm x y = crossNorm y x) := by
  refine ⟨crossNorm_residual,crossNorm_le_norm,?_,crossNorm_smul_right,crossNorm_symm⟩
  intro u v hu hv
  simp [crossNorm,sineAngle,hu,hv]

/-- P4.2: the projective distance obeys the triangle inequality. -/
theorem sine_triangle {u v w : Pos} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    sineAngle u w ≤ sineAngle u v + sineAngle v w ∧ sineAngle u v ≤ ‖u - v‖ := by
  constructor
  · obtain ⟨z,hz,he⟩ := (rankOne_sine u w hu hw).2
    rw [← he]
    have hh : (inner ℝ u z) • u-(inner ℝ w z) • w =
        ((inner ℝ u z) • u-(inner ℝ v z) • v)+((inner ℝ v z) • v-(inner ℝ w z) • w) := by abel
    rw [hh]
    exact (norm_add_le _ _).trans (by simpa [hz] using add_le_add ((rankOne_sine u v hu hv).1 z) ((rankOne_sine v w hv hw).1 z))
  · have hnn : 0 ≤ 1-(inner ℝ u v)^2 := by
      simpa [hu,hv] using crossNorm_radicand_nonneg u v
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1
    change (Real.sqrt (1-(inner ℝ u v)^2))^2 ≤ ‖u-v‖^2
    rw [Real.sq_sqrt hnn,norm_sub_sq_real,hu,hv]
    nlinarith [sq_nonneg (1-inner ℝ u v)]

theorem crossNorm_continuous : Continuous (fun q : Pos × Pos => crossNorm q.1 q.2) := by
  unfold crossNorm
  fun_prop

/-- P4.8: crossed relative position and velocity is genuinely integrable. -/
theorem crossNorm_relX_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) {α β : ℝ} (h0 : 0 ≤ α) (h1 : β ≤ H * s) :
    IntegrableOn (fun τ => crossNorm (relX a (τ / H) i j) (scaledW a H τ i j)) (Icc α β) := by
  have hm : MapsTo (fun τ : ℝ => τ/H) (Icc α β) (Icc 0 p.T) := by
    intro τ ht
    exact ⟨div_nonneg (h0.trans ht.1) hH.le,((div_le_iff₀ hH).2 (by nlinarith [ht.2.trans h1])).trans hs.2⟩
  have hx (k : Fin n) : ContinuousOn (fun τ => a.x (τ/H) k) (Icc α β) :=
    (ha.continuous_x k).comp (continuousOn_id.div_const H) hm
  have hv (k : Fin n) : ContinuousOn (fun τ => scaledV a H τ k) (Icc α β) := by
    unfold scaledV
    exact (continuousOn_const (c:=H⁻¹)).smul ((ha.continuous_v k).comp (continuousOn_id.div_const H) hm)
  have hh := crossNorm_continuous.comp_continuousOn ((hx i).sub (hx j) |>.prodMk ((hv i).sub (hv j)))
  exact hh.integrableOn_Icc

end RepulsiveChaos
