module

public import RieszChaos.ProofsB.Dense.ProfilePicardInput
public import RieszChaos.ProofsB.InfoData.PerturbPhaseDecay
public import RieszChaos.ProofsB.InfoData.PerturbLogHessian
public import RieszChaos.ProofsB.VariantSub.JointSmoothProfiles

/-! # Smooth normalized initial laws and uniform low-order bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

theorem variant_smooth_perturb_input (u : CbSmoothProfile) (M : ℕ) (hM : 6 ≤ M) :
    ∃ C, W1PerturbInput M 2 0 ((2:ℝ)^(-((M:ℝ)+25))) C
      (densePicardBackground u) (fun _ _=>0) := by
  choose U hU hU' using u.2.2
  let C (n : ℕ) := U n+(max 1 ‖denseSineProjection‖)^n
  have huC : ContDiff ℝ ∞ (u : Phase→ℝ) := u.2.1
  have hsC : ContDiff ℝ ∞ (Real.sin ∘ denseSineProjection) :=
    Real.contDiff_sin.comp denseSineProjection.contDiff
  refine ⟨C, hM,by omega,by positivity,le_rfl,fun n=>?_,
    (huC.sub hsC).of_le (by simp),fun i=>Fin.elim0 i,?_,?_⟩
  · unfold C
    exact add_nonneg (hU n) (by positivity)
  · intro n hn z
    let P := denseSineProjection
    have hs : ‖iteratedFDeriv ℝ n (Real.sin ∘ P) z‖≤(max 1 ‖P‖)^n := by
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right P Real.contDiff_sin z le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact (mul_le_mul ((w1_trig_iterated_bound n).1 _) (pow_le_pow_left₀
          (norm_nonneg _) (le_max_right _ _) n) (by positivity) (by norm_num)).trans_eq (one_mul _))
    change ‖iteratedFDeriv ℝ n ((u : Phase→ℝ)-(Real.sin ∘ P)) z‖ ≤ _
    rw [iteratedFDeriv_sub (huC.of_le (by simp)) (hsC.of_le (by simp)),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hU' n z) hs)
  · intro n hn z
    simp
    unfold C
    exact add_nonneg (hU n) (by positivity)

theorem variant_smooth_initial_bounds {A : ℝ} (hA : 0 ≤ A) :
    ∃ B H : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ ∀ u ∈ profileOA (A+1),
      let g := normalizedExpDensity u
      ContDiff ℝ ∞ g ∧ Integrable g ∧ (∀ z,0 < g z) ∧ (∫ z,g z)=1 ∧
      (∀ z,‖g z‖ ≤ B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z ∧
        ‖fderiv ℝ (fun z=>Real.log (g z)) z‖ ≤ B) ∧
      (∀ z w,‖fderiv ℝ (fun z=>Real.log (g z)) z-fderiv ℝ (fun z=>Real.log (g z)) w‖ ≤ H*‖z-w‖) ∧
      ∀ j k : ℕ,∃ V≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ V := by
  let a : ℝ := (2:ℝ)^(-(31:ℝ))
  let p : ParameterSpace 0 := 0
  let C := densePicardBounds A
  have hp : p ∈ doubledParameterBox a 0 := by
    change ∀ i : Fin 0,_
    exact fun i=>Fin.elim0 i
  obtain ⟨B₀,hB₀,HB₀⟩ := w1_perturb_initial_rapid_decay 6 C 1 0 (by omega) 10
  obtain ⟨B₁,hB₁,HB₁⟩ := w1_perturb_initial_rapid_decay 6 C 1 1 (by omega) 10
  let B := B₀+B₁+(3+3*C 1)
  have hC (j : ℕ) : 0 ≤ C j := by unfold C densePicardBounds; positivity
  refine ⟨B,7+3*C 2,by dsimp [B]; linarith [hC 1],by linarith [hC 2],?_⟩
  intro u hu
  have hI := dense_picard_input hA hu
  rw [←dense_picard_initial u p]
  obtain ⟨hi,hp',hm⟩ := w1_perturb_initial_mass hI p hp 1
  refine ⟨?_,hi,hp',hm,?_,?_,?_⟩
  · rw [contDiff_infty]
    intro j
    obtain ⟨D,hD⟩ := variant_smooth_perturb_input u (j+6) (by omega)
    exact (w1_perturb_contDiff hD p 1).of_le (by exact_mod_cast (show j ≤ j+6+10 by omega))
  · intro z
    have h₀ := HB₀ 2 0 a _ _ hI p hp z
    have h₁ := HB₁ 2 0 a _ _ hI p hp z
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₁
    have hlog := w1_perturb_log_deriv hI p hp 1 z
    refine ⟨?_,?_,?_⟩
    · rw [w1PhaseWeight,←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10)]
      rw [mul_comm]
      exact h₀.trans (by dsimp [B]; linarith [hC 1])
    · rw [w1PhaseWeight,←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10)]
      rw [mul_comm]
      exact h₁.trans (by dsimp [B]; linarith [hC 1])
    · rw [abs_one] at hlog
      exact hlog.trans (by dsimp [B]; linarith)
  · simpa only [one_pow,show (6:ℝ)+1=7 by norm_num] using
      (w1_perturb_log_gradient_lipschitz hI p hp 1)
  · intro j k
    obtain ⟨D,hD⟩ := variant_smooth_perturb_input u (j+6) (by omega)
    obtain ⟨V,hV,HV⟩ := w1_perturb_initial_rapid_decay (j+6) D 1 j (by omega) k
    exact ⟨V,hV,HV 2 0 _ _ _ hD p (fun i=>Fin.elim0 i)⟩

end RieszChaos.ProofsB
