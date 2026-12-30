module

public import RieszChaos.ProofsB.Mid.MidRawCorrection
public import RieszChaos.ProofsB.Mid.MidScalarChord

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Exact chord representation of the actual raw Z at fixed time.
The 1/N in the translated correction and the 1/N in the shift
combine into the N⁻² normalized true derivative triple sum. -/
theorem mid_Z_chord_identity {N : ℕ} (hN : 0<N)
    (p : Phase→Phase→ℝ) (A : Phase→Phase→Pos)
    (hp : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>p (x,v) j))
    (X : Config N) :
    ((N:ℝ)⁻¹*midTripleSum (fun i j k=>p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))) =
      ∫ l in (0:ℝ)..1,((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
        fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(l/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let W (i j k : Fin N) (l : ℝ) := fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(l/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))
  have hWc (i j k : Fin N) : Continuous (W i j k) := by
    unfold W
    have hc : Continuous (fun l : ℝ=>(X i).2+(l/(N:ℝ))•A (X i) (X k)) := continuous_const.add ((continuous_id.div_const _).smul continuous_const)
    exact (((hp (X i).1 (X j)).continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const
  have hchord (i j k : Fin N) : p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)=
      (N:ℝ)⁻¹*(∫ l in (0:ℝ)..1,W i j k l) := by
    rw [mid_scalar_velocity_chord _ (hp (X i).1 (X j))]
    have he (l : ℝ) : l•((N:ℝ)⁻¹•A (X i) (X k))=(l/(N:ℝ))•A (X i) (X k) := by rw [smul_smul,div_eq_mul_inv]
    simp_rw [he,map_smul,smul_eq_mul,intervalIntegral.integral_const_mul]
    rfl
  have hsum : midTripleSum (fun i j k=>p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))=
    (N:ℝ)⁻¹*midTripleSum (fun i j k=>∫ l in (0:ℝ)..1,W i j k l) := by
    simp_rw [hchord]
    unfold midTripleSum
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_ )))
    split_ifs <;> simp
  rw [hsum,intervalIntegral.integral_const_mul]
  have he : ((N:ℝ)⁻¹)*((N:ℝ)⁻¹*midTripleSum (fun i j k=>∫ l in (0:ℝ)..1,W i j k l))=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>∫ l in (0:ℝ)..1,W i j k l) := by ring
  rw [he]
  congr 1
  change midTripleSum (fun i j k=>∫ l in (0:ℝ)..1,W i j k l)=∫ l in (0:ℝ)..1,midTripleSum (fun i j k=>W i j k l)
  unfold midTripleSum
  have hW' (i j k : Fin N) : Continuous (fun l=>if i≠j ∧ i≠k ∧ j≠k then W i j k l else 0) := by
    split_ifs
    · exact hWc _ _ _
    · exact continuous_const
  have hsum1 (i j : Fin N) : Continuous (fun l=>∑ k : Fin N,if i≠j ∧ i≠k ∧ j≠k then W i j k l else 0) :=
    continuous_finsetSum _ (fun k _=>hW' i j k)
  have hsum2 (i : Fin N) : Continuous (fun l=>∑ j : Fin N,∑ k : Fin N,if i≠j ∧ i≠k ∧ j≠k then W i j k l else 0) :=
    continuous_finsetSum _ (fun j _=>hsum1 i j)
  rw [intervalIntegral.integral_finsetSum (fun i _=>(hsum2 i).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  rw [intervalIntegral.integral_finsetSum (fun j _=>(hsum1 i j).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun j _=>?_ )
  rw [intervalIntegral.integral_finsetSum (fun k _=>(hW' i j k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun k _=>?_ )
  split_ifs <;> simp

end RieszChaos.ProofsB
