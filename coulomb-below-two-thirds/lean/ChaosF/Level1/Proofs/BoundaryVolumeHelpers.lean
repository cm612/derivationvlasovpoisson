module

public import ChaosF.Setting.Basic

@[expose] public section

/-! Helpers for `boundary_volume_bound` (Part F, Level 1, 1.6c). Frozen statement: `ChaosF/Level1/LocalAction.lean`. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ChaosF.Proofs

/-- Volume of a coordinate box in `Pos`. -/
lemma vol_box (a b : Fin 3 → ℝ) :
    volume {y : Pos | y.ofLp ∈ Icc a b} = ∏ i, ENNReal.ofReal (b i - a i) := by
  have hI : NullMeasurableSet (Icc a b) (volume : Measure (Fin 3 → ℝ)) :=
    measurableSet_Icc.nullMeasurableSet
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hI
  exact h.trans Real.volume_Icc_pi

lemma coord_abs_le (y : Pos) (i : Fin 3) : |y.ofLp i| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y i
  simpa [Real.norm_eq_abs] using this

/-- Projection off a unit vector does not increase the norm. -/
lemma proj_norm_le (y e : Pos) (he : ‖e‖ = 1) : ‖y - inner ℝ y e • e‖ ≤ ‖y‖ := by
  have hae : inner ℝ (y - inner ℝ y e • e) e = (0 : ℝ) := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hsq : ‖y‖ ^ 2 = ‖y - inner ℝ y e • e‖ ^ 2 + (inner ℝ y e) ^ 2 := by
    conv_lhs => rw [show y = (y - inner ℝ y e • e) + inner ℝ y e • e by abel]
    rw [norm_add_sq_real, real_inner_smul_right, hae, norm_smul, he, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  nlinarith [norm_nonneg (y - inner ℝ y e • e), norm_nonneg y, sq_nonneg (inner ℝ y e)]

/-- Volume of the ball `{‖x‖ ≤ v}` in `Pos`, via the enclosing cube. -/
lemma vol_ball_le {v : ℝ} (hv : 0 ≤ v) :
    volume {x : Pos | ‖x‖ ≤ v} ≤ ENNReal.ofReal (8 * v ^ 3) := by
  have hsub : {x : Pos | ‖x‖ ≤ v} ⊆
      {y : Pos | y.ofLp ∈ Icc (fun _ : Fin 3 => -v) (fun _ : Fin 3 => v)} := by
    intro x hx
    have hc : ∀ i, -v ≤ x.ofLp i ∧ x.ofLp i ≤ v := fun i => abs_le.1 ((coord_abs_le x i).trans hx)
    exact ⟨fun i => (hc i).1, fun i => (hc i).2⟩
  refine (measure_mono hsub).trans ?_
  rw [vol_box, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by show (0:ℝ) ≤ v - -v; linarith)]
  apply le_of_eq
  congr 1
  simp [Fin.prod_univ_three]
  ring

/-- Volume of the cylinder `{|⟪x,e⟫| ≤ v, ‖x - ⟪x,e⟫e‖ ≤ z}` for a unit vector `e`. -/
lemma vol_cyl {e : Pos} (he : ‖e‖ = 1) {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    volume {x : Pos | |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z} ≤
      ENNReal.ofReal (8 * v * z ^ 2) := by
  set e0 : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0_def
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he0_1 : e0.ofLp 1 = 0 := by rw [he0_def]; simp
  have he0_2 : e0.ofLp 2 = 0 := by rw [he0_def]; simp
  set r := Submodule.reflection (Submodule.span ℝ {e - e0})ᗮ with hr_def
  have hre : r e = e0 := Submodule.reflection_sub (by rw [he, he0])
  have hBm : MeasurableSet {y : Pos | y.ofLp ∈ Icc ![-v, -z, -z] ![v, z, z]} :=
    measurableSet_Icc.preimage (WithLp.measurable_ofLp _ _)
  have hsub : {x : Pos | |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z} ⊆
      r ⁻¹' {y : Pos | y.ofLp ∈ Icc ![-v, -z, -z] ![v, z, z]} := by
    rintro x ⟨hc, hu⟩
    have hinr : inner ℝ (r x) e0 = inner ℝ x e := by
      rw [← hre]; exact r.inner_map_map x e
    have hru : r (x - inner ℝ x e • e) = r x - inner ℝ x e • e0 := by
      rw [map_sub, map_smul, hre]
    have hnorm : ‖r x - inner ℝ x e • e0‖ ≤ z := by
      rw [← hru, LinearIsometryEquiv.norm_map]; exact hu
    have h0 : (r x).ofLp 0 = inner ℝ x e := by
      rw [← hinr, EuclideanSpace.inner_single_right]; simp
    have h1 : |(r x).ofLp 1| ≤ z := by
      have h := (coord_abs_le (r x - inner ℝ x e • e0) 1).trans hnorm
      have hi : (r x - inner ℝ x e • e0).ofLp 1 = (r x).ofLp 1 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, he0_1]; simp
      rwa [hi] at h
    have h2 : |(r x).ofLp 2| ≤ z := by
      have h := (coord_abs_le (r x - inner ℝ x e • e0) 2).trans hnorm
      have hi : (r x - inner ℝ x e • e0).ofLp 2 = (r x).ofLp 2 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, he0_2]; simp
      rwa [hi] at h
    have h0' : |(r x).ofLp 0| ≤ v := by rw [h0]; exact hc
    have hcoord : ∀ i : Fin 3, -(![v, z, z] i) ≤ (r x).ofLp i ∧ (r x).ofLp i ≤ ![v, z, z] i := by
      intro i
      fin_cases i
      · exact abs_le.1 h0'
      · exact abs_le.1 h1
      · exact abs_le.1 h2
    show (r x).ofLp ∈ Icc ![-v, -z, -z] ![v, z, z]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hneg : (![-v, -z, -z] : Fin 3 → ℝ) i = -(![v, z, z] i) := by fin_cases i <;> simp
      rw [hneg]; exact (hcoord i).1
    · exact (hcoord i).2
  calc volume {x : Pos | |inner ℝ x e| ≤ v ∧ ‖x - inner ℝ x e • e‖ ≤ z}
      ≤ volume (r ⁻¹' {y : Pos | y.ofLp ∈ Icc ![-v, -z, -z] ![v, z, z]}) := measure_mono hsub
    _ = volume {y : Pos | y.ofLp ∈ Icc ![-v, -z, -z] ![v, z, z]} :=
        (LinearIsometryEquiv.measurePreserving r).measure_preimage hBm.nullMeasurableSet
    _ = ∏ i, ENNReal.ofReal (![v, z, z] i - ![-v, -z, -z] i) := vol_box _ _
    _ = ENNReal.ofReal (8 * v * z ^ 2) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by fin_cases i <;> norm_num <;> linarith)]
        congr 1
        simp [Fin.prod_univ_three]
        ring

end ChaosF.Proofs
