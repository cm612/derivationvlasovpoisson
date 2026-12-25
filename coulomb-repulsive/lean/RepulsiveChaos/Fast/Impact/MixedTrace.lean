module
public import RepulsiveChaos.Fast.Impact.CrossNorm
public import RepulsiveChaos.Stress.Pressure.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem mixedTrace_add_left (A B S : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace (A+B) S = mixedTrace A S+mixedTrace B S := by
  simp [mixedTrace,pairTrace, Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem mixedTrace_add_right (A S T : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace A (S+T) = mixedTrace A S+mixedTrace A T := by
  simp [mixedTrace,pairTrace, Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem mixedTrace_smul_left (c : ℝ) (A S : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace (c • A) S = c*mixedTrace A S := by
  simp only [mixedTrace,pairTrace,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

theorem mixedTrace_smul_right (c : ℝ) (A S : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace A (c • S) = c*mixedTrace A S := by
  simp only [mixedTrace,pairTrace,Matrix.smul_apply,smul_eq_mul]
  simp_rw [show ∀ x y : ℝ, x*(c*y)=c*(x*y) from fun x y => by ring, ← Finset.mul_sum]
  ring

theorem mixedTrace_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace (∑ i ∈ s,A i) S = ∑ i ∈ s,mixedTrace (A i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedTrace,pairTrace]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,mixedTrace_add_left,ih]

theorem mixedTrace_sum_right {ι : Type*} (s : Finset ι) (S : ι → Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mixedTrace A (∑ i ∈ s,S i) = ∑ i ∈ s,mixedTrace A (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedTrace,pairTrace]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,mixedTrace_add_right,ih]

theorem mixedTrace_outer (x y : Pos) :
    mixedTrace (outerMatrix x) (outerMatrix y) = crossNorm x y ^ 2 := by
  rw [crossNorm,Real.sq_sqrt (crossNorm_radicand_nonneg x y)]
  unfold mixedTrace pairTrace outerMatrix
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  congr 1
  · simp only [pow_two]
  · rw [PiLp.inner_apply]
    simp only [Real.inner_apply,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

open scoped MatrixOrder in
theorem fast_psd_sum_outer (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosSemidef) :
    ∃ v : Fin 3 → Pos, A = ∑ k, outerMatrix (v k) := by
  let B := CFC.sqrt A
  have hB : B.PosSemidef := (Matrix.nonneg_iff_posSemidef).mp (CFC.sqrt_nonneg A)
  have hBB : B*B = A := by simpa [B,pow_two] using CFC.sq_sqrt A hA.nonneg
  let v (k : Fin 3) : Pos := WithLp.toLp 2 (fun i => B i k)
  refine ⟨v,?_⟩
  rw [← hBB]
  ext i j
  simp only [Matrix.mul_apply,Matrix.sum_apply,outerMatrix]
  apply Finset.sum_congr rfl
  intro k _
  change B i k*B k j = B i k*B j k
  rw [(finiteDim_psd hB).1 k j]

theorem mixedTrace_nonneg {A S : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosSemidef) (hS : S.PosSemidef) : 0 ≤ mixedTrace A S := by
  obtain ⟨x,hx⟩ := fast_psd_sum_outer A hA
  obtain ⟨y,hy⟩ := fast_psd_sum_outer S hS
  rw [hx,hy,mixedTrace_sum_left]
  simp_rw [mixedTrace_sum_right,mixedTrace_outer]
  positivity

/-- P5.1: monotonicity of the mixed tensor trace in both PSD arguments. -/
theorem mixedTrace_mono {A A' S S' : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (hS : S.PosSemidef)
    (hAA : (A' - A).PosSemidef) (hSS : (S' - S).PosSemidef) :
    mixedTrace A S ≤ mixedTrace A' S' := by
  have hA' : A'.PosSemidef := by simpa using hA.add hAA
  have h1 := mixedTrace_nonneg hAA hS
  have h2 := mixedTrace_nonneg hA' hSS
  have he1 : mixedTrace A' S = mixedTrace A S + mixedTrace (A'-A) S := by
    rw [← mixedTrace_add_left,add_sub_cancel]
  have he2 : mixedTrace A' S' = mixedTrace A' S + mixedTrace A' (S'-S) := by
    rw [← mixedTrace_add_right,add_sub_cancel]
  linarith

end RepulsiveChaos
