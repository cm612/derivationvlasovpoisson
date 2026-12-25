module

public import RepulsiveChaos.Stress.Chord.CorrectionDefs

/-! # Part F-I. The local field `A_b` (F1–F3). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

theorem stv_apply {d : ℕ} (t : ℝ) (x : Space d) (k : Fin (d + 1)) :
    spaceTimeVector t x k = Fin.cases t (fun j => x j) k := by
  unfold spaceTimeVector
  simp

theorem stv_split {d : ℕ} (t : ℝ) (x : Space d) :
    spaceTimeVector t x = spaceTimeVector t 0 + spaceTimeVector 0 x := by
  ext k
  rw [PiLp.add_apply, stv_apply, stv_apply, stv_apply]
  refine Fin.cases ?_ (fun j => ?_) k <;> simp

theorem stv_zero_add {d : ℕ} (x y : Space d) :
    spaceTimeVector 0 (x + y) = spaceTimeVector 0 x + spaceTimeVector 0 y := by
  ext k
  rw [PiLp.add_apply, stv_apply, stv_apply, stv_apply]
  refine Fin.cases ?_ (fun j => ?_) k <;> simp

theorem stv_zero_smul {d : ℕ} (c : ℝ) (x : Space d) :
    spaceTimeVector 0 (c • x) = c • spaceTimeVector 0 x := by
  ext k
  simp only [PiLp.smul_apply, stv_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun j => ?_) k <;> simp

/-- The linear part `x ↦ (0, x)` of `spaceTimeVector`. -/
noncomputable def stvL {d : ℕ} : Space d →L[ℝ] Space (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => spaceTimeVector 0 x
      map_add' := fun x y => stv_zero_add x y
      map_smul' := fun c x => stv_zero_smul c x }

/-- The linear map `z ↦ projection P z`. -/
noncomputable def projL {d : ℕ} (P : CoordinateProj d) : Pos →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => projection P z
      map_add' := fun x y => by
        ext i; simp [projection]
      map_smul' := fun c x => by
        ext i; simp [projection] }

theorem stvL_apply {d : ℕ} (x : Space d) : stvL x = spaceTimeVector 0 x := rfl

theorem projL_apply {d : ℕ} (P : CoordinateProj d) (z : Pos) : projL P z = projection P z := rfl

/-- The derivative of `z ↦ spaceTimeVector 1 (projection P (z - b))`. -/
theorem hasFDerivAt_stv_proj {d : ℕ} (P : CoordinateProj d) (b : Frame) (v : Pos) :
    HasFDerivAt (fun w : Pos => spaceTimeVector 1 (projection P (w - frameVec b)))
      ((stvL.comp (projL P))) v := by
  have h1 : HasFDerivAt (fun w : Pos => stvL (projL P (w - frameVec b)))
      ((stvL.comp (projL P)).comp (ContinuousLinearMap.id ℝ Pos)) v :=
    (stvL.comp (projL P)).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const (frameVec b))
  have h2 := h1.const_add (spaceTimeVector 1 0)
  have e : (fun w : Pos => spaceTimeVector 1 (projection P (w - frameVec b))) =
      fun w : Pos => spaceTimeVector 1 0 + stvL (projL P (w - frameVec b)) := by
    funext w
    rw [stv_split, stvL_apply, projL_apply]
  rw [e]
  convert h2 using 1
  ext x
  simp

theorem stv_norm_sq {d : ℕ} (t : ℝ) (x : Space d) :
    ∑ k : Fin (d + 1), ‖spaceTimeVector t x k‖ ^ 2 = t ^ 2 + ∑ j : Fin d, ‖x j‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp [stv_apply, Real.norm_eq_abs, sq_abs]

theorem stv_norm_le {d : ℕ} (t : ℝ) (x : Space d) :
    ‖spaceTimeVector t x‖ ≤ |t| + ‖x‖ := by
  rw [EuclideanSpace.norm_eq (spaceTimeVector t x), EuclideanSpace.norm_eq x]
  have hS : 0 ≤ ∑ j : Fin d, ‖x j‖ ^ 2 := Finset.sum_nonneg (fun j _ => by positivity)
  have hsq := Real.sq_sqrt hS
  have hnn := Real.sqrt_nonneg (∑ j : Fin d, ‖x j‖ ^ 2)
  rw [← Real.sqrt_sq (add_nonneg (abs_nonneg t) hnn)]
  apply Real.sqrt_le_sqrt
  rw [stv_norm_sq t x]
  nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) hnn]

theorem proj_norm_le {d : ℕ} (P : CoordinateProj d) (z : Pos) :
    ‖projection P z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq (projection P z), EuclideanSpace.norm_eq z]
  apply Real.sqrt_le_sqrt
  have h : ∑ i : Fin d, ‖projection P z i‖ ^ 2 = ∑ i : Fin d, ‖z (P i)‖ ^ 2 := by
    simp [projection]
  rw [h]
  calc ∑ i : Fin d, ‖z (P i)‖ ^ 2 = ∑ k ∈ Finset.univ.map P, ‖z k‖ ^ 2 := by
        simp [Finset.sum_map]
    _ ≤ ∑ k : Fin 3, ‖z k‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun k => by positivity)

theorem S_norm_le {d : ℕ} (P : CoordinateProj d) (b : Frame) (v : Pos) :
    ‖spaceTimeVector 1 (projection P (v - frameVec b))‖ ≤ 1 + ‖v - frameVec b‖ := by
  have h1 := stv_norm_le (1 : ℝ) (projection P (v - frameVec b))
  have h2 := proj_norm_le P (v - frameVec b)
  rw [abs_one] at h1
  linarith

theorem T_norm_le {d : ℕ} (P : CoordinateProj d) (x : Pos) :
    ‖spaceTimeVector 0 (projection P x)‖ ≤ ‖x‖ := by
  have h1 := stv_norm_le (0 : ℝ) (projection P x)
  have h2 := proj_norm_le P x
  rw [abs_zero] at h1
  linarith

theorem vw_hasFDerivAt (w : Pos) :
    HasFDerivAt velocityWeight (fderiv ℝ velocityWeight w) w :=
  ((velocityWeight_facts.1.differentiable (by simp)) w).hasFDerivAt

theorem vw_cd1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ velocityWeight) :=
  velocityWeight_facts.1.fderiv_right (by simp)

theorem vw_cd2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ velocityWeight)) :=
  vw_cd1.fderiv_right (by simp)

theorem fderiv_vw_hasFDerivAt (w : Pos) :
    HasFDerivAt (fderiv ℝ velocityWeight) (fderiv ℝ (fderiv ℝ velocityWeight) w) w :=
  ((vw_cd1.differentiable (by simp)) w).hasFDerivAt

theorem fderiv2_vw_hasFDerivAt (w : Pos) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ velocityWeight))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w) w :=
  ((vw_cd2.differentiable (by simp)) w).hasFDerivAt

theorem vw_const : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : Pos,
    (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
    (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
      K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖) := by
  obtain ⟨K, hK0, hK⟩ := velocityWeight_facts.2.2.2.1
  refine ⟨K, hK0, fun w => ⟨fun y x => ?_, fun z y x => ?_⟩⟩
  · have e : fderiv ℝ (fderiv ℝ velocityWeight) w y x =
        iteratedFDeriv ℝ 2 velocityWeight w ![y, x] := by
      rw [iteratedFDeriv_two_apply]; simp
    rw [e]
    have h1 := (iteratedFDeriv ℝ 2 velocityWeight w).le_opNorm ![y, x]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 := mul_le_mul_of_nonneg_right (hK w).1 (mul_nonneg (norm_nonneg y) (norm_nonneg x))
    linarith
  · have key := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := velocityWeight) (x := w) (n := 2)
      ![z, y, x]
    have e : fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x =
        iteratedFDeriv ℝ 3 velocityWeight w ![z, y, x] := by
      rw [key]; simp [iteratedFDeriv_two_apply, Fin.init]
    rw [e]
    have h1 := (iteratedFDeriv ℝ 3 velocityWeight w).le_opNorm ![z, y, x]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    have h2 := mul_le_mul_of_nonneg_right (hK w).2
      (mul_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg y)) (norm_nonneg x))
    linarith

theorem fderiv_locA_formula {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x : Pos) :
    fderiv ℝ (locA P b) v x =
      fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 1 (projection P (v - frameVec b)) +
        velocityWeight (v - frameVec b) • spaceTimeVector 0 (projection P x) := by
  have hs : HasFDerivAt (fun u : Pos => u - frameVec b) (ContinuousLinearMap.id ℝ Pos) v :=
    (hasFDerivAt_id v).sub_const (frameVec b)
  have hw : HasFDerivAt (fun u : Pos => velocityWeight (u - frameVec b))
      ((fderiv ℝ velocityWeight (v - frameVec b)).comp (ContinuousLinearMap.id ℝ Pos)) v :=
    HasFDerivAt.comp (f := fun u : Pos => u - frameVec b) v (vw_hasFDerivAt (v - frameVec b)) hs
  have hLoc : HasFDerivAt (locA P b)
      (velocityWeight (v - frameVec b) • (stvL.comp (projL P)) +
        ((fderiv ℝ velocityWeight (v - frameVec b)).comp (ContinuousLinearMap.id ℝ Pos)).smulRight
          (spaceTimeVector 1 (projection P (v - frameVec b)))) v :=
    hw.smul (hasFDerivAt_stv_proj P b v)
  rw [hLoc.fderiv]
  simp [stvL_apply, projL_apply, add_comm]

theorem locA_norm_bound {d : ℕ} (P : CoordinateProj d) (b : Frame) (v : Pos) :
    ‖locA P b v‖ ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) := by
  have hv := (velocityWeight_facts.2.1 (v - frameVec b)).1.le
  show ‖velocityWeight (v - frameVec b) • spaceTimeVector 1 (projection P (v - frameVec b))‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (S_norm_le P b v) hv

theorem locA_contDiff {d : ℕ} (P : CoordinateProj d) (b : Frame) :
    ContDiff ℝ (⊤ : ℕ∞) (locA P b) := by
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => spaceTimeVector 1 (projection P (v - frameVec b))) := by
    have e : (fun v : Pos => spaceTimeVector 1 (projection P (v - frameVec b))) =
        fun v : Pos => spaceTimeVector 1 0 + (stvL.comp (projL P)) (v - frameVec b) := by
      funext v
      exact stv_split 1 (projection P (v - frameVec b))
    rw [e]
    exact contDiff_const.add ((stvL.comp (projL P)).contDiff.comp (contDiff_id.sub contDiff_const))
  exact (velocityWeight_facts.1.comp (contDiff_id.sub contDiff_const)).smul hS

theorem D1_apply_le (w x : Pos) :
    ‖fderiv ℝ velocityWeight w x‖ ≤ velocityWeight w * ‖x‖ :=
  ((fderiv ℝ velocityWeight w).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (fderiv_velocityWeight_le w) (norm_nonneg x))

theorem locSecond2_formula {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y : Pos) :
    locSecond2 P b v x y =
      fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x • spaceTimeVector 1 (projection P (v - frameVec b)) +
        fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 0 (projection P y) +
        fderiv ℝ velocityWeight (v - frameVec b) y • spaceTimeVector 0 (projection P x) := by
  have hg : (fun w : Pos => fderiv ℝ (locA P b) w x) = fun w : Pos =>
      fderiv ℝ velocityWeight (w - frameVec b) x • spaceTimeVector 1 (projection P (w - frameVec b)) +
        velocityWeight (w - frameVec b) • spaceTimeVector 0 (projection P x) :=
    funext fun w => fderiv_locA_formula P b w x
  have hs : HasFDerivAt (fun u : Pos => u - frameVec b) (ContinuousLinearMap.id ℝ Pos) v :=
    (hasFDerivAt_id v).sub_const (frameVec b)
  have hc1 : HasFDerivAt (fun w : Pos => fderiv ℝ velocityWeight (w - frameVec b))
      ((fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b)).comp (ContinuousLinearMap.id ℝ Pos)) v :=
    HasFDerivAt.comp (f := fun u : Pos => u - frameVec b) v (fderiv_vw_hasFDerivAt (v - frameVec b)) hs
  have hd1 : HasFDerivAt (fun w : Pos => fderiv ℝ velocityWeight (w - frameVec b) x) _ v :=
    hc1.clm_apply (hasFDerivAt_const x v)
  have hW1 : HasFDerivAt (fun w : Pos => velocityWeight (w - frameVec b))
      ((fderiv ℝ velocityWeight (v - frameVec b)).comp (ContinuousLinearMap.id ℝ Pos)) v :=
    HasFDerivAt.comp (f := fun u : Pos => u - frameVec b) v (vw_hasFDerivAt (v - frameVec b)) hs
  have hS := hasFDerivAt_stv_proj P b v
  have hG : HasFDerivAt (fun w : Pos =>
      fderiv ℝ velocityWeight (w - frameVec b) x • spaceTimeVector 1 (projection P (w - frameVec b)) +
        velocityWeight (w - frameVec b) • spaceTimeVector 0 (projection P x)) _ v :=
    (hd1.smul hS).add (hW1.smul_const (spaceTimeVector 0 (projection P x)))
  show fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w x) v y = _
  rw [hg, hG.fderiv]
  simp [stvL_apply, projL_apply] <;> abel

theorem locA_fderiv_bound (K : ℝ) (hK0 : 0 ≤ K) {d : ℕ} (P : CoordinateProj d) (b : Frame)
    (v x : Pos) :
    ‖fderiv ℝ (locA P b) v x‖ ≤
      (4 * K + 4) * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ := by
  rw [fderiv_locA_formula]
  have hvw0 := (velocityWeight_facts.2.1 (v - frameVec b)).1.le
  have hc : 1 ≤ 1 + ‖v - frameVec b‖ := by linarith [norm_nonneg (v - frameVec b)]
  have hpos : 0 ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ :=
    mul_nonneg (mul_nonneg hvw0 (by linarith [norm_nonneg (v - frameVec b)])) (norm_nonneg x)
  have hK' : 0 ≤ K * (velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖) :=
    mul_nonneg hK0 hpos
  have h1 : ‖fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 1 (projection P (v - frameVec b))‖
      ≤ velocityWeight (v - frameVec b) * ‖x‖ * (1 + ‖v - frameVec b‖) := by
    rw [norm_smul]
    exact mul_le_mul (D1_apply_le _ _) (S_norm_le P b v)
      (norm_nonneg _) (mul_nonneg hvw0 (norm_nonneg x))
  have h2 : ‖velocityWeight (v - frameVec b) • spaceTimeVector 0 (projection P x)‖
      ≤ velocityWeight (v - frameVec b) * ‖x‖ * (1 + ‖v - frameVec b‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hvw0]
    calc velocityWeight (v - frameVec b) * ‖spaceTimeVector 0 (projection P x)‖
        ≤ velocityWeight (v - frameVec b) * ‖x‖ :=
          mul_le_mul_of_nonneg_left (T_norm_le P x) hvw0
      _ ≤ velocityWeight (v - frameVec b) * ‖x‖ * (1 + ‖v - frameVec b‖) :=
          le_mul_of_one_le_right (mul_nonneg hvw0 (norm_nonneg x)) hc
  have hsum := norm_add_le (fderiv ℝ velocityWeight (v - frameVec b) x •
      spaceTimeVector 1 (projection P (v - frameVec b)))
    (velocityWeight (v - frameVec b) • spaceTimeVector 0 (projection P x))
  linarith

theorem locSecond2_bound (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y : Pos) :
    ‖locSecond2 P b v x y‖ ≤
      (4 * K + 4) * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ := by
  rw [locSecond2_formula]
  have hvw0 := (velocityWeight_facts.2.1 (v - frameVec b)).1.le
  have hc : 1 ≤ 1 + ‖v - frameVec b‖ := by linarith [norm_nonneg (v - frameVec b)]
  have hq : 0 ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hvw0 (by linarith [norm_nonneg (v - frameVec b)]))
      (norm_nonneg x)) (norm_nonneg y)
  have hK' : 0 ≤ K * (velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖) :=
    mul_nonneg hK0 hq
  have t1 : ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
      spaceTimeVector 1 (projection P (v - frameVec b))‖
      ≤ K * velocityWeight (v - frameVec b) * ‖y‖ * ‖x‖ * (1 + ‖v - frameVec b‖) := by
    rw [norm_smul]
    exact mul_le_mul ((hK (v - frameVec b)).1 y x) (S_norm_le P b v) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hK0 hvw0) (norm_nonneg y)) (norm_nonneg x))
  have t2 : ‖fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 0 (projection P y)‖
      ≤ velocityWeight (v - frameVec b) * ‖x‖ * ‖y‖ * (1 + ‖v - frameVec b‖) := by
    rw [norm_smul]
    have e1 := mul_le_mul (D1_apply_le (v - frameVec b) x) (T_norm_le P y) (norm_nonneg _)
      (mul_nonneg hvw0 (norm_nonneg x))
    exact e1.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hvw0 (norm_nonneg x))
      (norm_nonneg y)) hc)
  have t3 : ‖fderiv ℝ velocityWeight (v - frameVec b) y • spaceTimeVector 0 (projection P x)‖
      ≤ velocityWeight (v - frameVec b) * ‖y‖ * ‖x‖ * (1 + ‖v - frameVec b‖) := by
    rw [norm_smul]
    have e1 := mul_le_mul (D1_apply_le (v - frameVec b) y) (T_norm_le P x) (norm_nonneg _)
      (mul_nonneg hvw0 (norm_nonneg y))
    exact e1.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hvw0 (norm_nonneg y))
      (norm_nonneg x)) hc)
  refine (norm_add₃_le).trans ?_
  linarith

theorem locSecond2_fderiv_bound (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y z : Pos) :
    ‖fderiv ℝ (fun w : Pos => locSecond2 P b w x y) v z‖ ≤
      (4 * K + 4) * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
  have hΞeq : (fun w : Pos => locSecond2 P b w x y) = fun w : Pos =>
      fderiv ℝ (fderiv ℝ velocityWeight) (w - frameVec b) y x •
          spaceTimeVector 1 (projection P (w - frameVec b)) +
        fderiv ℝ velocityWeight (w - frameVec b) x • spaceTimeVector 0 (projection P y) +
        fderiv ℝ velocityWeight (w - frameVec b) y • spaceTimeVector 0 (projection P x) :=
    funext fun w => locSecond2_formula P b w x y
  have hs : HasFDerivAt (fun u : Pos => u - frameVec b) (ContinuousLinearMap.id ℝ Pos) v :=
    (hasFDerivAt_id v).sub_const (frameVec b)
  have hc1 : HasFDerivAt (fun w : Pos => fderiv ℝ velocityWeight (w - frameVec b))
      ((fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b)).comp (ContinuousLinearMap.id ℝ Pos)) v :=
    HasFDerivAt.comp (f := fun u : Pos => u - frameVec b) v (fderiv_vw_hasFDerivAt (v - frameVec b)) hs
  have hc2 : HasFDerivAt (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) (w - frameVec b))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b)).comp
        (ContinuousLinearMap.id ℝ Pos)) v :=
    HasFDerivAt.comp (f := fun u : Pos => u - frameVec b) v (fderiv2_vw_hasFDerivAt (v - frameVec b)) hs
  have hA : HasFDerivAt (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) (w - frameVec b) y) _ v :=
    hc2.clm_apply (hasFDerivAt_const y v)
  have hB : HasFDerivAt (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) (w - frameVec b) y x) _ v :=
    hA.clm_apply (hasFDerivAt_const x v)
  have hd1 : HasFDerivAt (fun w : Pos => fderiv ℝ velocityWeight (w - frameVec b) x) _ v :=
    hc1.clm_apply (hasFDerivAt_const x v)
  have hd2 : HasFDerivAt (fun w : Pos => fderiv ℝ velocityWeight (w - frameVec b) y) _ v :=
    hc1.clm_apply (hasFDerivAt_const y v)
  have hS := hasFDerivAt_stv_proj P b v
  have hG : HasFDerivAt (fun w : Pos =>
      fderiv ℝ (fderiv ℝ velocityWeight) (w - frameVec b) y x •
          spaceTimeVector 1 (projection P (w - frameVec b)) +
        fderiv ℝ velocityWeight (w - frameVec b) x • spaceTimeVector 0 (projection P y) +
        fderiv ℝ velocityWeight (w - frameVec b) y • spaceTimeVector 0 (projection P x)) _ v :=
    ((hB.smul hS).add (hd1.smul_const (spaceTimeVector 0 (projection P y)))).add
      (hd2.smul_const (spaceTimeVector 0 (projection P x)))
  have hder : fderiv ℝ (fun w : Pos => locSecond2 P b w x y) v z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b) z y x •
          spaceTimeVector 1 (projection P (v - frameVec b)) +
        fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
          spaceTimeVector 0 (projection P z) +
        fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z x •
          spaceTimeVector 0 (projection P y) +
        fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z y •
          spaceTimeVector 0 (projection P x) := by
    rw [hΞeq, hG.fderiv]
    simp [stvL_apply, projL_apply] <;> abel
  rw [hder]
  have hvw0 := (velocityWeight_facts.2.1 (v - frameVec b)).1.le
  have hc : 1 ≤ 1 + ‖v - frameVec b‖ := by linarith [norm_nonneg (v - frameVec b)]
  have hK1 : 0 ≤ K * velocityWeight (v - frameVec b) := mul_nonneg hK0 hvw0
  have hq : 0 ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hvw0
      (by linarith [norm_nonneg (v - frameVec b)])) (norm_nonneg x)) (norm_nonneg y)) (norm_nonneg z)
  have e1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b) z y x •
      spaceTimeVector 1 (projection P (v - frameVec b))‖ ≤
      K * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [norm_smul]
    have h := mul_le_mul ((hK (v - frameVec b)).2 z y x) (S_norm_le P b v) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hK1 (norm_nonneg z)) (norm_nonneg y)) (norm_nonneg x))
    linarith
  have e2 : ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
      spaceTimeVector 0 (projection P z)‖ ≤ K * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [norm_smul]
    have h1 := mul_le_mul ((hK (v - frameVec b)).1 y x) (T_norm_le P z) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hK1 (norm_nonneg y)) (norm_nonneg x))
    have h2 := le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (mul_nonneg hK1 (norm_nonneg y)) (norm_nonneg x)) (norm_nonneg z)) hc
    linarith
  have e3 : ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z x •
      spaceTimeVector 0 (projection P y)‖ ≤ K * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [norm_smul]
    have h1 := mul_le_mul ((hK (v - frameVec b)).1 z x) (T_norm_le P y) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hK1 (norm_nonneg z)) (norm_nonneg x))
    have h2 := le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (mul_nonneg hK1 (norm_nonneg z)) (norm_nonneg x)) (norm_nonneg y)) hc
    linarith
  have e4 : ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z y •
      spaceTimeVector 0 (projection P x)‖ ≤ K * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
    rw [norm_smul]
    have h1 := mul_le_mul ((hK (v - frameVec b)).1 z y) (T_norm_le P x) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hK1 (norm_nonneg z)) (norm_nonneg y))
    have h2 := le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (mul_nonneg hK1 (norm_nonneg z)) (norm_nonneg y)) (norm_nonneg x)) hc
    linarith
  have n3 : ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b) z y x •
          spaceTimeVector 1 (projection P (v - frameVec b))) + (fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
          spaceTimeVector 0 (projection P z)) + (fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z x •
          spaceTimeVector 0 (projection P y))‖ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b) z y x •
          spaceTimeVector 1 (projection P (v - frameVec b))‖ + ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
          spaceTimeVector 0 (projection P z)‖ + ‖fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z x •
          spaceTimeVector 0 (projection P y)‖ := norm_add₃_le
  have n4 := norm_add_le ((fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) (v - frameVec b) z y x •
          spaceTimeVector 1 (projection P (v - frameVec b))) + (fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
          spaceTimeVector 0 (projection P z)) + (fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z x •
          spaceTimeVector 0 (projection P y))) (fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) z y •
          spaceTimeVector 0 (projection P x))
  linarith [e1, e2, e3, e4, n3, n4]

theorem locA_facts :
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame), ContDiff ℝ (⊤ : ℕ∞) (locA P b)) ∧
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x : Pos),
      fderiv ℝ (locA P b) v x =
        fderiv ℝ velocityWeight (v - frameVec b) x •
            spaceTimeVector 1 (projection P (v - frameVec b)) +
          velocityWeight (v - frameVec b) • spaceTimeVector 0 (projection P x)) ∧
    (∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y : Pos),
      locSecond2 P b v x y =
        fderiv ℝ (fderiv ℝ velocityWeight) (v - frameVec b) y x •
            spaceTimeVector 1 (projection P (v - frameVec b)) +
          fderiv ℝ velocityWeight (v - frameVec b) x • spaceTimeVector 0 (projection P y) +
          fderiv ℝ velocityWeight (v - frameVec b) y • spaceTimeVector 0 (projection P x)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y z : Pos),
      ‖locA P b v‖ ≤ velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) ∧
      ‖fderiv ℝ (locA P b) v x‖ ≤ C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ ∧
      ‖locSecond2 P b v x y‖ ≤ C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ ∧
      ‖fderiv ℝ (fun w : Pos => locSecond2 P b w x y) v z‖ ≤
        C * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ * ‖z‖ := by
  obtain ⟨K, hK0, hK⟩ := vw_const
  exact ⟨fun P b => locA_contDiff P b, fun P b v x => fderiv_locA_formula P b v x,
    fun P b v x y => locSecond2_formula P b v x y, 4 * K + 4, by linarith,
    fun P b v x y z => ⟨locA_norm_bound P b v, locA_fderiv_bound K hK0 P b v x,
      locSecond2_bound K hK0 hK P b v x y, locSecond2_fderiv_bound K hK0 hK P b v x y z⟩⟩

section F3
variable {n d : ℕ}

theorem chord_eq_affine {m : ℕ} (z z' : Space m) (u : ℝ) :
    chord u z z' = z' + u • (z - z') := by
  unfold chord
  simp only [smul_sub, sub_smul, one_smul]
  abel

theorem hasDerivAt_chord {m : ℕ} (z z' : Space m) (u : ℝ) :
    HasDerivAt (fun t : ℝ => chord t z z') (z - z') u := by
  have e : (fun t : ℝ => chord t z z') = fun t : ℝ => z' + t • (z - z') :=
    funext fun t => chord_eq_affine z z' t
  rw [e]
  have h := ((hasDerivAt_id u).smul_const (z - z')).const_add z'
  simpa using h

theorem continuous_chord {m : ℕ} (z z' : Space m) :
    Continuous (fun t : ℝ => chord t z z') := by
  have e : (fun t : ℝ => chord t z z') = fun t : ℝ => z' + t • (z - z') :=
    funext fun t => chord_eq_affine z z' t
  rw [e]
  fun_prop

theorem gradient_differentiable {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) :
    Differentiable ℝ (gradient φ) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.2.1
  have hfd : Differentiable ℝ (fderiv ℝ φ) :=
    (hC.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  intro z
  exact ((InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hfd z).hasFDerivAt).differentiableAt

theorem gradient_contDiff {m : ℕ} {φ : Space m → ℝ} (hφ : AdmissibleTest φ) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient φ) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.2.1
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hC.fderiv_right (by simp)
  exact (InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.contDiff.comp hfd

theorem locA_fn_contDiff {d : ℕ} (P : CoordinateProj d) (b : Frame) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => fderiv ℝ (locA P b) w x) :=
  ((locA_contDiff P b).fderiv_right (by simp)).clm_apply contDiff_const

theorem locSecond2_cont {d : ℕ} (P : CoordinateProj d) (b : Frame) (x y : Pos) :
    Continuous (fun v : Pos => locSecond2 P b v x y) := by
  have hF := locA_fn_contDiff P b x
  have h1 : Continuous (fun v : Pos => fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w x) v) :=
    hF.continuous_fderiv (by simp)
  exact h1.clm_apply continuous_const

theorem scaled_sub_eq {m : ℕ} (a : StressPaths m) (H τ : ℝ) (i j : Fin m)
    (hr : 0 < scaledR a H τ i j) :
    a.x (τ / H) i - a.x (τ / H) j = scaledR a H τ i j • scaledN a H τ i j := by
  have hne : relR a (τ / H) i j ≠ 0 := hr.ne'
  show relX a (τ / H) i j = relR a (τ / H) i j • ((relR a (τ / H) i j)⁻¹ • relX a (τ / H) i j)
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

theorem frameZ_sub_frameP {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (i j : Fin m) (hr : 0 < scaledR a H τ i j) :
    frameZ a P H τ b i - frameZ a P H τ b j = scaledR a H τ i j • frameP a P H τ i j := by
  rw [frameZ_sub_eq, scaled_sub_eq a H τ i j hr]
  exact map_smul (stvL.comp (projL P)) _ _

theorem Vu_one' {m : ℕ} (a : StressPaths m) (H τ : ℝ) (i j : Fin m) :
    Vu a H τ i j 1 = scaledV a H τ i := by
  simp [Vu, chord]

theorem Vu_zero' {m : ℕ} (a : StressPaths m) (H τ : ℝ) (i j : Fin m) :
    Vu a H τ i j 0 = scaledV a H τ j := by
  simp [Vu, chord]

theorem Zu_one' {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) : Zu a P H τ b i j 1 = frameZ a P H τ b i := by
  simp [Zu, chord]

theorem Zu_zero' {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) : Zu a P H τ b i j 0 = frameZ a P H τ b j := by
  simp [Zu, chord]

/-- (F3) The interpolation identity (the `u`-derivative of `⟨DA(V_u)[n], ∇φ(Z_u)⟩`, `V_i - V_j = W`,
`Z_i - Z_j = r (0, P n)`, `frameP = (0, P n)`): for `i ≠ j` with `r > 0`,
`⟨DA(V_i)[n],G_i⟩ - ⟨DA(V_j)[n],G_j⟩ = ∫_0^1 (D²A(V_u)[n,W]·G_u + r DA(V_u)[n]·Q_u p) du`. -/
theorem force_interpolation (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) {i j : Fin n} (hr : 0 < scaledR a H τ i j) :
    inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b j)) =
      ∫ u in Icc (0 : ℝ) 1,
        (inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledW a H τ i j))
            (gradient φ (Zu a P H τ b i j u)) +
          scaledR a H τ i j * inner ℝ (fderiv ℝ (locA P b) (Vu a H τ i j u) (scaledN a H τ i j))
            (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => inner ℝ (fderiv ℝ (locA P b) (Vu a H τ i j t) (scaledN a H τ i j))
        (gradient φ (Zu a P H τ b i j t)))
      (inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledW a H τ i j))
            (gradient φ (Zu a P H τ b i j u)) +
          scaledR a H τ i j * inner ℝ (fderiv ℝ (locA P b) (Vu a H τ i j u) (scaledN a H τ i j))
            (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))) u := by
    intro u _
    have hVu : HasDerivAt (fun t : ℝ => Vu a H τ i j t) (scaledW a H τ i j) u :=
      hasDerivAt_chord (scaledV a H τ i) (scaledV a H τ j) u
    have hZu : HasDerivAt (fun t : ℝ => Zu a P H τ b i j t) (frameZ a P H τ b i - frameZ a P H τ b j) u :=
      hasDerivAt_chord (frameZ a P H τ b i) (frameZ a P H τ b j) u
    have hF : HasFDerivAt (fun w : Pos => fderiv ℝ (locA P b) w (scaledN a H τ i j))
        (fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w (scaledN a H τ i j)) (Vu a H τ i j u))
        (Vu a H τ i j u) :=
      ((locA_fn_contDiff P b (scaledN a H τ i j)).differentiable (by simp) _).hasFDerivAt
    have hA := hF.comp_hasDerivAt u hVu
    have hG := (gradient_differentiable hφ (Zu a P H τ b i j u)).hasFDerivAt.comp_hasDerivAt u hZu
    have h := HasDerivAt.inner ℝ hA hG
    refine HasDerivAt.congr_deriv h ?_
    rw [frameZ_sub_frameP a P H τ b i j hr, map_smul, real_inner_smul_right, add_comm]
    rfl
  have hcont : Continuous (fun u : ℝ => inner ℝ
      (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledW a H τ i j))
      (gradient φ (Zu a P H τ b i j u)) +
        scaledR a H τ i j * inner ℝ (fderiv ℝ (locA P b) (Vu a H τ i j u) (scaledN a H τ i j))
          (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))) := by
    have hV : Continuous (fun u : ℝ => Vu a H τ i j u) :=
      continuous_chord (scaledV a H τ i) (scaledV a H τ j)
    have hZ : Continuous (fun u : ℝ => Zu a P H τ b i j u) :=
      continuous_chord (frameZ a P H τ b i) (frameZ a P H τ b j)
    have c1 : Continuous (fun u : ℝ => locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j)
        (scaledW a H τ i j)) := (locSecond2_cont P b _ _).comp hV
    have c2 : Continuous (fun u : ℝ => gradient φ (Zu a P H τ b i j u)) :=
      (gradient_differentiable hφ).continuous.comp hZ
    have c3 : Continuous (fun u : ℝ => fderiv ℝ (locA P b) (Vu a H τ i j u) (scaledN a H τ i j)) :=
      ((locA_fn_contDiff P b (scaledN a H τ i j)).continuous).comp hV
    have c4 : Continuous (fun u : ℝ => fderiv ℝ (gradient φ) (Zu a P H τ b i j u)
        (frameP a P H τ i j)) :=
      ((gradient_contDiff hφ).continuous_fderiv (by simp)).comp hZ |>.clm_apply continuous_const
    exact (c1.inner c2).add (continuous_const.mul (c3.inner c4))
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hFTC]
  simp only [Vu_one', Vu_zero', Zu_one', Zu_zero']

end F3

end RepulsiveChaos.StressChord
