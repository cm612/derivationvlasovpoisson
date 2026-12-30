module
public import RieszChaos.ProofsB.InfoData.VariantLogJetsOpen
public import RieszChaos.ProofsB.InfoData.PerturbReserveBox

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

theorem w1_variant_doubled_convex (a : ℝ) (ell : ℕ) :
    Convex ℝ (doubledParameterBox a ell) := by
  have he : doubledParameterBox a ell=⋂ i : Fin ell,(EuclideanSpace.proj (𝕜:=ℝ) i) ⁻¹' Icc (-(2*a)) (2*a) := by
    ext η
    simp only [doubledParameterBox,mem_ofPred_eq,mem_iInter,Set.mem_preimage,Set.mem_Icc,abs_le]
    rfl
  rw [he]
  exact convex_iInter fun i=>(convex_Icc _ _).linear_preimage
    (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap

theorem w1_variant_smaller_box_interior {a A : ℝ} (h : a<A) (ell : ℕ) :
    doubledParameterBox a ell⊆interior (doubledParameterBox A ell) := by
  let S : Set (ParameterSpace ell) := ⋂ i : Fin ell,{η : ParameterSpace ell | |η i|<2*A}
  have hs : IsOpen S := isOpen_iInter_of_finite fun i=>isOpen_lt
    (continuous_abs.comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous) continuous_const
  have hS : S⊆doubledParameterBox A ell := by
    intro η hη i
    exact (mem_iInter.mp hη i).le
  intro η hη
  apply interior_maximal hS hs
  exact mem_iInter.mpr fun i=>(hη i).trans_lt (by linarith)

theorem w1_variant_log_derivative_lipschitz {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (hD : 0≤D) (hJ : W1ParameterLogJets g a D) (z : Phase)
    (η ξ : ParameterSpace ell) (hη : η∈interior (doubledParameterBox a ell)) (hξ : ξ∈interior (doubledParameterBox a ell)) :
    ∀ v : ParameterSpace ell,|fderiv ℝ (fun p=>Real.log (g p z)) η v-
      fderiv ℝ (fun p=>Real.log (g p z)) ξ v|≤D^2*‖η-ξ‖*‖v‖ := by
  let S := interior (doubledParameterBox a ell)
  let L := fun p=>Real.log (g p z)
  obtain ⟨hreg,hb⟩ := w1_variant_log_jets_open ha hJ z
  have hDiff (p : ParameterSpace ell) (hp : p∈S) : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 L) p :=
    (hreg.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt_iteratedFDeriv (by norm_num)
  have hLip := (w1_variant_doubled_convex a ell).interior.norm_image_sub_le_of_norm_fderiv_le hDiff
    (fun p hp=>by rw [norm_fderiv_iteratedFDeriv]; exact hb 2 (by omega) (by omega) p hp) hξ hη
  intro v
  let w : Fin 1→ParameterSpace ell := fun _=>v
  have hnorm : ‖iteratedFDeriv ℝ 1 L η-iteratedFDeriv ℝ 1 L ξ‖≤D^2*‖η-ξ‖ := hLip
  have hh := (iteratedFDeriv ℝ 1 L η-iteratedFDeriv ℝ 1 L ξ).le_opNorm w
  rw [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,iteratedFDeriv_one_apply] at hh
  change ‖fderiv ℝ L η v-fderiv ℝ L ξ v‖≤_ at hh
  have hw : (∏ i : Fin 1,‖w i‖)=‖v‖ := by simp [w]
  rw [hw] at hh
  simpa only [L,Real.norm_eq_abs] using hh.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

end RieszChaos.ProofsB
