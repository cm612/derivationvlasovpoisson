module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundInput
public import RieszChaos.ProofsB.VariantSub.ActiveInitialCaps
public import RieszChaos.ProofsB.InfoData.PerturbLogHessian

/-! # Quantitative finite-rank initial laws, also for the cutoff-zero frame -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

theorem fixed_finite_initial_bounds (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ B H : ℝ,0≤B ∧ 0≤H ∧
      ∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C v h →
      ∀ η∈doubledParameterBox a ell,
      let g := w1PerturbDatum L v h η
      ContDiff ℝ ((M+1:ℕ):ℕ∞) g ∧ Integrable g ∧ (∀ z,0<g z) ∧ (∫ z,g z)=1 ∧
      (∀ z,‖g z‖ ≤ B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z ∧
        ‖fderiv ℝ (fun z=>Real.log (g z)) z‖ ≤ B) ∧
      (∀ z w,‖fderiv ℝ (fun z=>Real.log (g z)) z-fderiv ℝ (fun z=>Real.log (g z)) w‖ ≤ H*‖z-w‖) ∧
      ∀ j : ℕ,j≤M+1→∀ k : ℕ,∃ V≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ V := by
  obtain ⟨B₀,hB₀,HB₀⟩ := w1_perturb_initial_rapid_decay M C L 0 (by omega) 10
  obtain ⟨B₁,hB₁,HB₁⟩ := w1_perturb_initial_rapid_decay M C L 1 (by omega) 10
  let B := B₀+B₁+(2+|L|+3*|C 1|)
  let H := 6+L^2+3*|C 2|
  refine ⟨B,H,by dsimp [B]; positivity,by dsimp [H]; positivity,?_⟩
  intro m ell a v h hI η hη g
  obtain ⟨hi,hp,hm⟩ := w1_perturb_initial_mass hI η hη L
  refine ⟨(w1_perturb_contDiff hI η L).of_le (by exact_mod_cast (show M+1≤M+10 by omega)),hi,hp,hm,?_,?_,?_⟩
  · intro z
    have h₀ := HB₀ m ell a v h hI η hη z
    have h₁ := HB₁ m ell a v h hI η hη z
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₁
    have hlog := w1_perturb_log_deriv hI η hη L z
    refine ⟨?_,?_,?_⟩
    · rw [w1PhaseWeight,←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10),mul_comm]
      exact h₀.trans (by dsimp [B]; linarith [abs_nonneg L,abs_nonneg (C 1)])
    · rw [w1PhaseWeight,←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10),mul_comm]
      exact h₁.trans (by dsimp [B]; linarith [abs_nonneg L,abs_nonneg (C 1)])
    · exact hlog.trans (by dsimp [B]; linarith [le_abs_self (C 1)])
  · intro z w
    exact (w1_perturb_log_gradient_lipschitz hI η hη L z w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith [le_abs_self (C 2)]) (norm_nonneg _))
  · intro j hj k
    obtain ⟨V,hV,HV⟩ := w1_perturb_initial_rapid_decay M C L j (by omega) k
    exact ⟨V,hV,HV m ell a v h hI η hη⟩

end RieszChaos.ProofsB
