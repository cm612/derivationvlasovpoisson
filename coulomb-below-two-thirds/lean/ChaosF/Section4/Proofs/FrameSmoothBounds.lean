module
public import ChaosF.Section4.Proofs.FrameSmoothMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Filter Topology

/-- Each fixed smooth correction has derivative bounds of every order,
with the same spatial decay convention as the exterior kernel. -/
theorem frame_correction_bounds (D : frameRadialCorrections) (j : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ x, ‖iteratedFDeriv ℝ j D.val x‖≤A*((1+‖x‖)^(2+j))⁻¹ := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Pos) 1).exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedFDeriv (m:=j) (by simp) D.property.1).continuousOn
  let A := max M 0 * (2:ℝ)^(2+j)
  refine ⟨A,by dsimp [A]; positivity,fun x=>?_⟩
  by_cases hx : ‖x‖≤1
  · have h := hM x (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)
    have hp : (1+‖x‖)^(2+j)≤(2:ℝ)^(2+j) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hp0 : 0<(1+‖x‖)^(2+j) := by positivity
    rw [←div_eq_mul_inv,le_div_iff₀ hp0]
    exact (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) hp0.le).trans
      (mul_le_mul_of_nonneg_left hp (le_max_right _ _))
  · have hx' : 1<‖x‖ := lt_of_not_ge hx
    have he : D.val=ᶠ[𝓝 x] fun _=> (0:Pos) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
      exact D.property.2.2 y hy.le
    rw [(EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds,iteratedFDeriv_fun_zero,norm_zero]
    dsimp [A]
    positivity

set_option maxHeartbeats 650000 in
/-- A finite-dimensional right inverse for the moment map, with
uniform derivative bounds linear in the norm of the moment vector. -/
theorem frame_moment_right_inverse :
    ∃ A : ℕ→ℝ, (∀ j,0≤A j) ∧ ∀ v∈LinearMap.range frameMomentMap,
      ∃ D : frameRadialCorrections, frameMoments D.val=v ∧
        ∀ j x, ‖iteratedFDeriv ℝ j D.val x‖≤A j * ‖v‖ * ((1+‖x‖)^(2+j))⁻¹ := by
  let R := LinearMap.range frameMomentMap
  let b := Module.finBasis ℝ R
  let I := Fin (Module.finrank ℝ R)
  have hb (i : I) : ∃ D : frameRadialCorrections, frameMomentMap D=(b i).val := (b i).property
  choose P hP using hb
  choose A hA₀ hA using fun (i : I) j=>frame_correction_bounds (P i) j
  let c (i : I) : R→L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  let C (j : ℕ) : ℝ := ∑ i : I, ‖c i‖*A i j
  have hC (j : ℕ) : 0≤C j := Finset.sum_nonneg fun i _=>mul_nonneg (c i).opNorm_nonneg (hA₀ i j)
  refine ⟨C,hC,fun v hv=>?_⟩
  let v' : R := ⟨v,hv⟩
  let D : frameRadialCorrections := ∑ i : I, c i v' • P i
  have he : frameMomentMap D=v := by
    have h := congrArg Subtype.val (b.sum_repr v')
    simp only [Submodule.coe_sum,Submodule.coe_smul] at h
    change (∑ i : I, c i v' • (b i).val)=v at h
    unfold D
    rw [map_sum]
    simp_rw [map_smul,hP]
    exact h
  refine ⟨D,he,fun j x=>?_⟩
  have hD : D.val=(fun x=>∑ i : I,c i v' • (P i).val x) := by
    funext x
    simp only [D,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply]
  have hc (i : I) (_hi : i∈Finset.univ) : ContDiffAt ℝ (j:ℕ∞)
      (fun x=>c i v' • (P i).val x) x :=
    ((P i).property.1.const_smul _).contDiffAt.of_le (by simp)
  rw [hD,iteratedFDeriv_fun_sum_apply hc]
  have hder (i : I) : iteratedFDeriv ℝ j (fun y=>c i v' • (P i).val y) x = c i v' • iteratedFDeriv ℝ j (P i).val x :=
    iteratedFDeriv_const_smul_apply' ((P i).property.1.contDiffAt.of_le (by simp))
  simp_rw [hder]
  calc _ ≤ ∑ i : I, ‖c i v' • iteratedFDeriv ℝ j (P i).val x‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, (‖c i‖*‖v‖)*(A i j*((1+‖x‖)^(2+j))⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul ((c i).le_opNorm v') (hA i j x) (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold C
      simp_rw [show ∀ i:I,(‖c i‖*‖v‖)*(A i j*((1+‖x‖)^(2+j))⁻¹)=
        (‖c i‖*A i j)*‖v‖*((1+‖x‖)^(2+j))⁻¹ by intro i; ring]
      rw [Finset.sum_mul,Finset.sum_mul]

end ChaosF.Proofs
