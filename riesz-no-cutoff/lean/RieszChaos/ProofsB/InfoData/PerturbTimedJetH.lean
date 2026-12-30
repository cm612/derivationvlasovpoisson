module
public import RieszChaos.ProofsB.InfoData.PerturbHigherFlowJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- In the ODE library the Hölder index 0 means bounded and continuous
top derivatives, not a spare derivative. Joint continuity of the actual
time-dependent jets is sufficient for JetH; only positive derivatives of
a vector field need be bounded. -/
theorem w1_timed_jetH_zero (m : ℕ) :
    ∀ {I V W : Type} [TopologicalSpace I]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : I→V→W),
      (∀ i,ContDiff ℝ m (g i)) →
      (∀ j≤m,Continuous (fun p : I×V=>iteratedFDeriv ℝ j (g p.1) p.2)) →
      (∃ K : ℝ,∀ j≤m, (m=0 ∨ 1≤j) →∀ i y,‖iteratedFDeriv ℝ j (g i) y‖≤K) →
      JetH unitW 0 m W g := by
  induction m with
  | zero =>
    intro I V W _ _ _ _ _ g hc hcont hb
    obtain ⟨K,hK⟩ := hb
    have h0 : Continuous (fun p : I×V=>g p.1 p.2) := by
      have hh := hcont 0 le_rfl
      exact (((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hh).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]))
    have hB (i : I) (y : V) : ‖g i y‖≤max K 0 := by
      exact (by simpa using hK 0 le_rfl (Or.inl rfl) i y : ‖g i y‖≤K).trans (le_max_left _ _)
    refine ⟨h0,⟨max K 0,fun i y=>by simpa [unitW] using hB i y⟩,2*max K 0,?_⟩
    intro i y y' hy
    simp only [Real.rpow_zero,mul_one,unitW]
    exact (norm_sub_le _ _).trans (by linarith [hB i y,hB i y'])
  | succ m ih =>
    intro I V W _ _ _ _ _ g hc hcont hb
    obtain ⟨K,hK⟩ := hb
    have h0 : Continuous (fun p : I×V=>g p.1 p.2) := by
      have hh := hcont 0 (Nat.zero_le _)
      exact (((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hh).congr
        (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]))
    refine ⟨h0,fun i=>(hc i).differentiable (by norm_num),⟨K,?_⟩,?_⟩
    · intro i y
      simpa only [unitW,mul_one,norm_iteratedFDeriv_one] using hK 1 (by omega) (Or.inr le_rfl) i y
    · apply ih (fun i=>fderiv ℝ (g i))
      · intro i
        exact (hc i).fderiv_right (by norm_cast)
      · intro j hj
        have H := hcont (j+1) (by omega)
        have H' := (continuousMultilinearCurryRightEquiv' ℝ j V W).continuous.comp H
        refine H'.congr ?_
        intro p
        simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,LinearIsometryEquiv.apply_symm_apply]
      · refine ⟨K,?_⟩
        intro j hj _ i y
        rw [norm_iteratedFDeriv_fderiv]
        exact hK (j+1) (by omega) (Or.inr (by omega)) i y

end RieszChaos.ProofsB
