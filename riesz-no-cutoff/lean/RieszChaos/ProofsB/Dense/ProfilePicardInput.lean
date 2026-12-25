module

public import RieszChaos.ProofsB.InfoData.PerturbPotentialJets
public import RieszChaos.ProofsB.Dense.ProfileJets

/-! # Place arbitrary bounded log profiles in the short-time existence construction -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

noncomputable def denseSineProjection : Phase→L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)

noncomputable def densePicardBackground (u : CbSmoothProfile) : Phase→ℝ :=
  fun z=>(u : Phase→ℝ) z-Real.sin (denseSineProjection z)

noncomputable def densePicardBounds (A : ℝ) (n : ℕ) : ℝ :=
  A+1+(max 1 ‖denseSineProjection‖)^n

/-- Use zero active parameters and cancel the artificial oscillatory
background. The required 16 derivatives are bounded uniformly on the
open ball, without bounding any higher seminorm. -/
theorem dense_picard_input {A : ℝ} (hA : 0≤A) {u : CbSmoothProfile} (hu : u∈profileOA (A+1)) :
    W1PerturbInput 6 2 0 ((2:ℝ)^(-(31:ℝ))) (densePicardBounds A)
      (densePicardBackground u) (fun _ _=>0) := by
  have huC : ContDiff ℝ ∞ (u : Phase→ℝ) := u.2.1
  have hsC : ContDiff ℝ ∞ (Real.sin ∘ denseSineProjection) :=
    Real.contDiff_sin.comp denseSineProjection.contDiff
  refine ⟨by omega,by omega,by positivity,by norm_num,fun n=>?_,
    (huC.sub hsC).of_le (by simp),fun i=>Fin.elim0 i,?_,?_⟩
  · unfold densePicardBounds
    positivity
  · intro n hn z
    let P := denseSineProjection
    have hsu : ‖iteratedFDeriv ℝ n (u : Phase→ℝ) z‖≤A+1 := by
      have h₀ : ‖iteratedFDeriv ℝ n (u : Phase→ℝ) z‖≤cbDerivSup n u :=
        by
          obtain ⟨C,_,hC⟩ := u.2.2 n
          exact le_csSup ⟨C,by rintro _ ⟨q,rfl⟩; exact hC q⟩ ⟨z,rfl⟩
      have hn' : n∈Finset.range 17 := Finset.mem_range.mpr (by omega)
      have h₁ : cbSmoothSeminorm n u ≤ cbNorm16 u :=
        Finset.single_le_sum (fun j _=>cbSmoothSeminorm_nonneg j u) hn'
      exact (h₀.trans h₁).trans (show cbNorm16 u<A+1 from hu).le
    have hs : ‖iteratedFDeriv ℝ n (Real.sin ∘ P) z‖≤(max 1 ‖P‖)^n := by
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right P Real.contDiff_sin z le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact (mul_le_mul ((w1_trig_iterated_bound n).1 _) (pow_le_pow_left₀
          (norm_nonneg _) (le_max_right _ _) n) (by positivity) (by norm_num)).trans_eq (one_mul _))
    change ‖iteratedFDeriv ℝ n (fun z=>(u : Phase→ℝ) z-(Real.sin ∘ P) z) z‖ ≤ _
    have he : (fun z=>(u : Phase→ℝ) z-(Real.sin ∘ P) z) =
        (u : Phase→ℝ)-(Real.sin ∘ P) := rfl
    rw [he,iteratedFDeriv_sub (huC.of_le (by simp)) (hsC.of_le (by simp)),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add hsu hs)
  · intro n hn z
    simp
    unfold densePicardBounds
    positivity

/-- The input law is exactly the normalised exponential profile. -/
theorem dense_picard_initial (u : CbSmoothProfile) (η : ParameterSpace 0) :
    w1PerturbDatum 1 (densePicardBackground u) (fun _ _=>0) η = normalizedExpDensity u := by
  have he : w1PerturbWeight 1 (densePicardBackground u) (fun _ _=>0) η =
      fun z=>Real.exp (-japaneseBracket z+(u : Phase→ℝ) z) := by
    funext z
    unfold w1PerturbWeight densePicardBackground
    simp only [one_mul,Fin.sum_univ_zero,add_zero]
    change Real.exp (-japaneseBracket z+Real.sin (denseSineProjection z)+
      ((u : Phase→ℝ) z-Real.sin (denseSineProjection z))) = _
    congr 1
    ring
  funext z
  unfold w1PerturbDatum normalizedExpDensity expPartition
  rw [he,div_eq_mul_inv,mul_comm]

end RieszChaos.ProofsB
