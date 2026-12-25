module
public import RepulsiveChaos.Fast.Impact.TensorLoewner
public import RepulsiveChaos.Stress.Pressure.TransverseCore

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_outer_smul (c : ℝ) (x : Pos) : outerMatrix (c • x) = c^2 • outerMatrix x := by
  ext i j
  simp [outerMatrix,Matrix.smul_apply,PiLp.smul_apply]
  ring

theorem fast_crossNorm_smul_left (c : ℝ) (x y : Pos) : crossNorm (c • x) y = |c| *crossNorm x y := by
  rw [crossNorm_symm (c • x) y,crossNorm_smul_right,crossNorm_symm y x]

theorem fast_outer_zero : outerMatrix (0:Pos) = 0 := by ext i j; simp [outerMatrix]

/-- Apply the checked transverse tensor estimate to a family of two arbitrary
vectors, including zero vectors. -/
theorem fast_weighted_cross_tensor {ι : Type*} [Fintype ι] (X Y : ι → Pos) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    (∑ i, q i*crossNorm (X i) (Y i)) ≤
      Real.sqrt 6 * Real.sqrt (mixedTrace
        (∑ i, q i • outerMatrix (X i))
        (∑ i, q i • outerMatrix (Y i))) := by
  classical
  let v (i : ι) := Real.sqrt (q i) • X i
  let n (i : ι) := if Y i=0 then EuclideanSpace.single 0 1 else ‖Y i‖⁻¹ • Y i
  let a (i : ι) := q i*‖Y i‖^2
  have hn (i : ι) : ‖n i‖ = 1 := by
    by_cases h : Y i=0
    · simp [n,h,EuclideanSpace.single,PiLp.norm_single]
    · have hY : 0 < ‖Y i‖ := norm_pos_iff.mpr h
      simp only [n,h,if_false,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hY.le),inv_mul_cancel₀ hY.ne']
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (hq i) (sq_nonneg _)
  have hv (i : ι) : outerMatrix (v i) = q i • outerMatrix (X i) := by
    rw [show v i = Real.sqrt (q i) • X i from rfl,fast_outer_smul,Real.sq_sqrt (hq i)]
  have hS (i : ι) : a i • outerMatrix (n i) = q i • outerMatrix (Y i) := by
    by_cases h : Y i=0
    · simp [a,h,fast_outer_zero]
    · have hY := norm_pos_iff.mpr h
      simp only [a,n,h,if_false,fast_outer_smul,smul_smul]
      congr 1
      field_simp
  have hterm (i : ι) : Real.sqrt (a i)*‖v i-(inner ℝ (v i) (n i)) • n i‖ =
      q i*crossNorm (X i) (Y i) := by
    rw [← crossNorm_residual _ _ (hn i)]
    by_cases h : Y i=0
    · simp [a,h,crossNorm]
    · have hY := norm_pos_iff.mpr h
      simp only [a,n,h,if_false,v,fast_crossNorm_smul_left,crossNorm_smul_right,
        abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (inv_nonneg.mpr hY.le),
        Real.sqrt_mul (hq i),Real.sqrt_sq (norm_nonneg _)]
      calc
        _ = (Real.sqrt (q i))^2 * (‖Y i‖*‖Y i‖⁻¹) * crossNorm (X i) (Y i) := by ring
        _ = _ := by rw [Real.sq_sqrt (hq i),mul_inv_cancel₀ hY.ne',mul_one]
  have h := pressure_transverse_fintype v n a ha hn
  simpa only [hterm,hv,hS] using h

theorem fast_psd_finset_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i ∈ s,(A i).PosSemidef) : (∑ i ∈ s,A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n:=Fin 3) (R:=ℝ))
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA i (Finset.mem_insert_self i s)).add (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

/-- P5, unchanged frozen type. -/
theorem weighted_triple_tensor_checked {m : ℕ} (V : Fin m → Pos) (y : Fin m → Fin m → Pos)
    (qij : Fin m → Fin m → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hy : ∀ i, y i i=0) (hys : ∀ i j, y j i = -y i j)
    (hq : ∀ i j, 0 ≤ qij i j)
    (hr : ∀ i, (∑ j, qij i j) ≤ L)
    (hc : ∀ j, (∑ i, qij i j) ≤ L) :
    let A := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)
    let S := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (y i j)
    (∑ i, ∑ j, ∑ l, qij i j*crossNorm (V i-V j) (y i l)) ≤
      12*L*Real.sqrt (mixedTrace A S) := by
  dsimp only
  let A := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)
  let S := ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, outerMatrix (y i j)
  let A' := ∑ i : Fin m, ∑ j : Fin m, ∑ _l : Fin m, qij i j • outerMatrix (V i-V j)
  let S' := ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, qij i j • outerMatrix (y i l)
  let ι := Fin m × Fin m × Fin m
  let X (r : ι) := V r.1-V r.2.1
  let Y (r : ι) := y r.1 r.2.2
  let Q (r : ι) := qij r.1 r.2.1
  have h := fast_weighted_cross_tensor X Y Q (fun r => hq _ _)
  simp only [Fintype.sum_prod_type,X,Y,Q,ι] at h
  change _ ≤ Real.sqrt 6*Real.sqrt (mixedTrace A' S') at h
  obtain ⟨hAA,hSS⟩ := weighted_tensor_loewner V y qij L hL hy hys hq hr hc
  have hA' : A'.PosSemidef := by
    unfold A'
    repeat' apply fast_psd_finset_sum <;> intro i _
    exact (finiteDim_outer_psd _).smul (hq _ _)
  have hS' : S'.PosSemidef := by
    unfold S'
    repeat' apply fast_psd_finset_sum <;> intro i _
    exact (finiteDim_outer_psd _).smul (hq _ _)
  have hA : A.PosSemidef := by
    unfold A
    repeat' apply fast_psd_finset_sum <;> intro i _
    exact finiteDim_outer_psd _
  have hS : S.PosSemidef := by
    unfold S
    repeat' apply fast_psd_finset_sum <;> intro i _
    exact finiteDim_outer_psd _
  have hmix := mixedTrace_mono hA' hS' hAA hSS
  rw [mixedTrace_smul_left,mixedTrace_smul_right] at hmix
  change _ ≤ 12*L*Real.sqrt (mixedTrace A S)
  have hnn := mixedTrace_nonneg hA hS
  calc
    _ ≤ Real.sqrt 6*Real.sqrt (mixedTrace A' S') := h
    _ ≤ Real.sqrt 6*Real.sqrt ((4*L)*((2*L)*mixedTrace A S)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmix) (Real.sqrt_nonneg _)
    _ = Real.sqrt 48*L*Real.sqrt (mixedTrace A S) := by
      rw [show 4*L*(2*L*mixedTrace A S)=8*L^2*mixedTrace A S by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 8*L^2),Real.sqrt_mul (by norm_num : (0:ℝ)≤8),Real.sqrt_sq hL]
      rw [show Real.sqrt 48 = Real.sqrt 6 * Real.sqrt 8 by rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤6)]; norm_num]
      ring
    _ ≤ _ := by
      have hh : Real.sqrt 48 ≤ 12 := Real.sqrt_le_iff.2 (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hL) (Real.sqrt_nonneg _)

end RepulsiveChaos
