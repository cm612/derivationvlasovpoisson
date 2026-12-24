module
public import ChaosF.Level0.Proofs.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Matrix
open scoped ENNReal
namespace ChaosF.Proofs

def oddMoment (j : Fin 4) : ℕ := 2*j.val+1

theorem oddMoment_increasing : StrictMono (fun j : Fin 4=>(oddMoment j:ℝ)) := by
  intro i j hij
  dsimp [oddMoment]
  push_cast
  exact_mod_cast (show 2*i.val+1<2*j.val+1 by exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (by norm_num)) _)

theorem moment_unit_support_integrable (B : ℝ→ℝ) (hB : Measurable B) (M : ℝ) (hM : 0≤M)
    (hbound : ∀ u,|B u|≤M) (hsupp : ∀ u,u∉Ioo (0:ℝ) 1→B u=0) (p : ℕ) :
    Integrable (fun u=>u^p*B u) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  letI := hfin
  have hInt : IntegrableOn (fun u=>u^p*B u) (Ioo (0:ℝ) 1) := by
    apply Integrable.of_bound ((measurable_id.pow_const p).mul hB).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    change ‖u^p*B u‖≤M
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hu.1.le _)]
    exact (mul_le_mul_of_nonneg_left (hbound u) (pow_nonneg hu.1.le _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2.le) hM)
  have he : (fun u=>u^p*B u) = (Ioo (0:ℝ) 1).indicator (fun u=>u^p*B u) := by
    funext u
    by_cases hu : u∈Ioo (0:ℝ) 1 <;> simp [hu,hsupp u]
  rw [he,integrable_indicator_iff measurableSet_Ioo]
  exact hInt

theorem moment_unit_support_integral_bound (B : ℝ→ℝ) (hB : Measurable B) (M : ℝ) (hM : 0≤M)
    (hbound : ∀ u,|B u|≤M) (hsupp : ∀ u,u∉Ioo (0:ℝ) 1→B u=0) (p : ℕ) :
    |∫ u,u^p*B u|≤M := by
  let A := Ioo (0:ℝ) 1
  have he : (fun u=>u^p*B u) = A.indicator (fun u=>u^p*B u) := by
    funext u;by_cases hu : u∈A
    · simp [hu]
    · simp [hu,hsupp u hu]
  have hI : Integrable (fun u=>u^p*B u) volume := moment_unit_support_integrable B hB M hM hbound hsupp p
  rw [he,integrable_indicator_iff measurableSet_Ioo] at hI
  rw [he,integral_indicator measurableSet_Ioo]
  refine (abs_integral_le_integral_abs).trans ?_
  have hBnd : ∀ᵐ u ∂volume.restrict A, |u^p*B u|≤M := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    rw [abs_mul,abs_of_nonneg (pow_nonneg hu.1.le _)]
    exact (mul_le_mul_of_nonneg_left (hbound u) (pow_nonneg hu.1.le _)).trans
      (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2.le) hM)
  have hconst : Integrable (fun _ : ℝ=>M) (volume.restrict A) :=
    integrableOn_const (by simp [A,Real.volume_Ioo])
  calc _ ≤ ∫ _u in A,M := integral_mono_ae hI.abs hconst hBnd
    _ = M := by simp [A,Measure.real,Real.volume_Ioo]

theorem moment_coefficients (ψ : Fin 4→ℝ→ℝ) (a b : Fin 4→ℝ)
    (hψc : ∀ l,Continuous (ψ l)) (hψ0 : ∀ l u,0≤ψ l u) (hψne : ∀ l,∃ u,ψ l u≠0)
    (hψs : ∀ l u,ψ l u≠0→a l<u ∧ u<b l) (ha : ∀ l,(1/2:ℝ)≤a l)
    (hab : ∀ l,a l<b l) (hb : ∀ l,b l≤3/4) (hord : ∀ l l' : Fin 4,l<l'→b l≤a l')
    (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ,0≤C ∧ ∀ B : ℝ→ℝ,Measurable B→(∀ u,|B u|≤M)→(∀ u,u∉Ioo (0:ℝ) 1→B u=0)→
      ∃ c : Fin 4→ℝ,(∀ l,|c l|≤C) ∧
        ∀ j : Fin 4,∫ u,u^(oddMoment j)*(B u-∑ l,c l*ψ l u)=0 := by
  classical
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun j l=>∫ u,u^(oddMoment j)*ψ l u)
  have hdet : 0<A.det := by
    have h := moment_matrix_det_pos_proof ψ a b (fun j=>(oddMoment j:ℝ)) hψc hψ0 hψne hψs
      (fun l=>by linarith [ha l]) hab hord (fun j=>by exact_mod_cast (by simp [oddMoment] : 0<oddMoment j)) oddMoment_increasing
    simpa [A,Real.rpow_natCast] using h
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet.ne'
  let C := M*∑ l : Fin 4,∑ j : Fin 4,|A⁻¹ l j|
  have hC : 0≤C := mul_nonneg hM (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _)
  refine ⟨C,hC,?_⟩
  intro B hB hBnd hBs
  let v (j : Fin 4) := ∫ u,u^(oddMoment j)*B u
  have hv (j : Fin 4) : |v j|≤M := moment_unit_support_integral_bound B hB M hM hBnd hBs _
  let c := A⁻¹ *ᵥ v
  have hAc : A *ᵥ c=v := by
    rw [show c=A⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hunit,Matrix.one_mulVec]
  refine ⟨c,?_,?_⟩
  · intro l
    calc |c l| ≤ ∑ j,|A⁻¹ l j*v j| := by rw [show c=A⁻¹ *ᵥ v from rfl,Matrix.mulVec,dotProduct];exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j,|A⁻¹ l j| * M := Finset.sum_le_sum fun j _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ ≤ C := by
        rw [←Finset.sum_mul]
        have h := Finset.single_le_sum (f:=fun l : Fin 4=>∑ j : Fin 4,|A⁻¹ l j|)
          (fun i _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ l)
        exact (mul_le_mul_of_nonneg_right h hM).trans_eq (by simp [C,mul_comm])
  · intro j
    have hiψ (l : Fin 4) : Integrable (fun u=>u^(oddMoment j)*ψ l u) volume := by
      apply ((continuous_id.pow _).mul (hψc l)).integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      intro u hu
      have h : ψ l u≠0 := fun h=>hu (by simp [h])
      exact ⟨(hψs l u h).1.le,(hψs l u h).2.le⟩
    have hiB := moment_unit_support_integrable B hB M hM hBnd hBs (oddMoment j)
    have hiSum : Integrable (fun u=>∑ l,c l*(u^(oddMoment j)*ψ l u)) volume :=
      integrable_finsetSum _ fun l _=>(hiψ l).const_mul _
    have he : (fun u=>u^(oddMoment j)*(B u-∑ l,c l*ψ l u)) =
        fun u=>u^(oddMoment j)*B u-∑ l,c l*(u^(oddMoment j)*ψ l u) := by
      funext u;rw [mul_sub,Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro l _;ring
    rw [he,integral_sub hiB hiSum,integral_finsetSum _ (fun l _=>(hiψ l).const_mul _)]
    simp_rw [integral_const_mul]
    have hj := congrFun hAc j
    simp only [Matrix.mulVec,dotProduct,A,Matrix.of_apply,v] at hj
    rw [←hj]
    apply sub_eq_zero.mpr
    exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)

end ChaosF.Proofs
