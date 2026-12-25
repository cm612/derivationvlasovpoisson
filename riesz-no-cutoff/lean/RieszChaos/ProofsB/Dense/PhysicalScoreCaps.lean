module

public import RieszChaos.ProofsB.Dense.UniformBackwardFirstJet
public import RieszChaos.ProofsB.Dense.InverseBallistic
public import RieszChaos.ProofsB.Dense.CommonFrameFromExistence
public import RieszChaos.ProofsB.InfoData.PerturbScoreLipschitz

/-! # Profile-independent local score moduli from the actual phase jets -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped RealInnerProductSpace

set_option maxHeartbeats 700000 in
theorem dense_physical_score_caps {T K A B P : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 1 ≤ P)
    (g : Phase→ℝ) (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
    (hg : Differentiable ℝ g) (hpos : ∀ z,0 < g z) (hinit : f 0=g)
    (hφ : CoulombCutoff.IsVlasovCharacteristic 1 f φ)
    (htrans : ∀ t∈fixedTimeInterval T,∀ z,f t z=g (φ 0 t z))
    (hGc : Continuous (fun p : ℝ×Pos=>selfField 1 f p.1 p.2))
    (hGd : ∀ t,Differentiable ℝ (selfField 1 f t))
    (hDG : Continuous (fun p : ℝ×Pos=>fderiv ℝ (selfField 1 f p.1) p.2))
    (hF : ∀ t x,‖rieszField 2 f t x‖ ≤ K)
    (hDE : ∀ t x,‖fderiv ℝ (rieszField 2 f t) x‖ ≤ K)
    (hGrad : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖ ≤ B)
    (hLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖ ≤ A*‖z-w‖)
    (hJet : ∀ t∈fixedTimeInterval T,ContDiff ℝ 3 (φ 0 t) ∧
      ∀ j : ℕ,1 ≤ j → j ≤ 3 → ∀ z,‖iteratedFDeriv ℝ j (φ 0 t) z‖ ≤ P^j) :
    let S := A*(P^2)^2+B*P^2
    let E := A*(1+K)+B*(1+K)*Real.exp (1+K)
    (∀ t∈fixedTimeInterval T,∀ z,‖velocityScore f t z‖ ≤ B*P) ∧
    (∀ t∈fixedTimeInterval T,∀ z w,
      ‖velocityScore f t z-velocityScore f t w‖ ≤ S*phaseDist z w) ∧
    (∀ t∈fixedTimeInterval T,t ≤ 1 → ∀ z w,
      ‖velocityScore f t z-velocityScore f 0 w‖ ≤ A*‖z-w‖+E*(1+‖z‖)*t) := by
  intro S E
  let F := CoulombCutoff.vlasovField (selfField 1 f)
  have hFlow : CoulombCutoff.IsTimeDepFlow F φ := (CoulombCutoff.isVlasovCharacteristic_iff 1 f φ).mp hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hh := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F CoulombCutoff.vlasovField Function.uncurry
    exact continuous_snd.snd.prodMk hh
  let K' : NNReal := ⟨K,hK⟩
  have hField (s : ℝ) : LipschitzWith K' (selfField 1 f s) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hGd s)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    change ‖fderiv ℝ (selfField 1 f s) x‖ ≤ K
    rw [← w1_riesz_coulomb_field]
    exact hDE s x
  have hFrame : DenseShortFrame 2 T f φ := by
    apply dense_short_frame_of_clamped_flow hFc (CoulombCutoff.lipschitzWith_vlasovField hField) hFlow
    intro s _ z
    unfold F CoulombCutoff.vlasovField RieszChaos.vlasovField
    rw [w1_riesz_coulomb_field]
    rfl
  have hJ₁ (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      ‖fderiv ℝ (φ 0 t) z‖ ≤ P := by
    have hh := (hJet t ht).2 1 (by decide) (by decide) z
    rwa [norm_iteratedFDeriv_one,pow_one] at hh
  have hgLog : Differentiable ℝ (fun z=>Real.log (g z)) := hg.log (fun z=>(hpos z).ne')
  refine ⟨?_,?_,?_⟩
  · intro t ht z
    have hd : HasFDerivAt (fun w=>Real.log (f t w))
        ((fderiv ℝ (fun w=>Real.log (g w)) (φ 0 t z)).comp (fderiv ℝ (φ 0 t) z)) z := by
      simp_rw [htrans t ht]
      exact (hgLog (φ 0 t z)).hasFDerivAt.comp z (((hJet t ht).1.differentiable (by norm_num)) z).hasFDerivAt
    have hdual := w1_velocity_score_dual (by rw [htrans t ht]; exact hpos _) hd
    rw [←innerSL_apply_norm (𝕜:=ℝ),hdual]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hGrad _) (hJ₁ t ht z) (norm_nonneg _) hB)
  · exact w1_transported_score_lipschitz hg hpos htrans hB hA (by positivity) hGrad hLip
      (fun t ht=>(hJet t ht).1.of_le (by norm_num)) (fun t ht z=>
        ⟨(hJ₁ t ht z).trans (by nlinarith), (hJet t ht).2 2 (by decide) (by decide) z⟩)
  · intro t ht ht₁ z w
    have ht₀ : 0 ≤ t := ht.1
    have ht' : t∈fixedTimeInterval t := ⟨ht₀,le_rfl⟩
    have hErr := dense_inverse_ballistic_error ht₀ (dense_short_frame_restrict hFrame ht.2) K hK
      (fun s _=>hF s) ht' z
    rw [max_eq_left ht₁,mul_one] at hErr
    let q := (z.1-t • z.2,z.2)
    have hQ : ‖q-z‖ ≤ t*‖z‖ := by
      change ‖(z.1-t • z.2,z.2)-z‖ ≤ _
      rw [Prod.norm_def]
      change max ‖z.1-t • z.2-z.1‖ ‖z.2-z.2‖ ≤ _
      rw [show z.1-t • z.2-z.1=-(t • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg ht₀,
        sub_self,norm_zero,max_eq_left (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_snd_le z) ht₀
    have hP' : ‖φ 0 t z-w‖ ≤ K*t+t*‖z‖+‖z-w‖ := by
      have H' := norm_sub_le (φ 0 t z) q
      have htriangle := norm_add_le (φ 0 t z-q) (q-z)
      rw [sub_add_sub_cancel] at htriangle
      have h₂ := norm_add_le (φ 0 t z-z) (z-w)
      rw [sub_add_sub_cancel] at h₂
      linarith
    have hE' := dense_uniform_backward_first_jet hφ hK hGc hGd hDG hDE t ht₀ z
    have hFormula : (fun q=>f t q)=fun q=>f 0 (φ 0 t q) := by funext q; rw [hinit,htrans t ht]
    have H := dense_short_score_modulus hA hB
      (fun z=>by rw [hinit]; exact hpos z) (by rw [htrans t ht]; exact hpos _)
      hFormula (by rw [hinit]; exact hgLog) (by rw [hinit]; exact hGrad _)
      (by rw [hinit]; exact hLip _ _)
      (((hJet t ht).1.differentiable (by norm_num) z).hasFDerivAt) hE' hP'
    have hexp := Real.exp_le_exp.mpr (mul_le_of_le_one_right (show 0 ≤ 1+K by positivity) ht₁)
    have h₁ := mul_le_mul_of_nonneg_left hexp (show 0 ≤ B*((1+K)*t) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (norm_nonneg z) (show 0 ≤ A*K*t by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (norm_nonneg z)
      (show 0 ≤ B*(1+K)*Real.exp (1+K)*t by positivity)
    dsimp [E]
    nlinarith only [H,h₁,h₂,h₃,mul_nonneg hA ht₀]

end RieszChaos.ProofsB
