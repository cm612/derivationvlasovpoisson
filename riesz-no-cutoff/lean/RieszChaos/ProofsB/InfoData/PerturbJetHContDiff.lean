module
public import RieszChaos.ProofsB.InfoData.PerturbTimedJetH

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Recover ordinary C^m regularity and joint continuity of all its
iterated derivatives from the ODE library's recursive JetH package. -/
theorem w1_jetH_contDiff (m : ℕ) :
    ∀ {I V W : Type} [TopologicalSpace I]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : I→V→W),JetH unitW 0 m W g →
      (∀ i,ContDiff ℝ m (g i)) ∧
      ∀ j≤m,Continuous (fun p : I×V=>iteratedFDeriv ℝ j (g p.1) p.2) := by
  induction m with
  | zero =>
    intro I V W _ _ _ _ _ g hg
    refine ⟨fun i=>contDiff_zero.mpr (hg.1.comp (continuous_const.prodMk continuous_id)),?_⟩
    intro j hj
    have h : j=0 := by omega
    subst j
    have H := (continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hg.1
    exact H.congr (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
  | succ m ih =>
    intro I V W _ _ _ _ _ g hg
    obtain ⟨hc,hd,hB,hJ⟩ := hg
    obtain ⟨hf,hcont⟩ := ih (fun i=>fderiv ℝ (g i)) hJ
    refine ⟨?_,?_⟩
    · intro i
      have H : ContDiff ℝ ((m:ℕ∞ω)+1) (g i) :=
        contDiff_succ_iff_fderiv.mpr ⟨hd i,by simp,hf i⟩
      exact_mod_cast H
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · exact ((continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hc).congr
          (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
      · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
        subst j
        have H := (continuousMultilinearCurryRightEquiv' ℝ r V W).symm.continuous.comp (hcont r (by omega))
        exact H.congr (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right])

end RieszChaos.ProofsB
