module
public import RieszChaos.ProofsB.InfoData.VariantLogDerivativeLipschitz
public import RieszChaos.ProofsB.InfoData.PerturbInitialParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff Topology

/-- Within-box derivative bounds on the smaller posterior cube agree
with ordinary derivatives inside the larger nonlinear solution cube. -/
theorem w1_variant_posterior_jets_restrict {ell : ℕ} {a A D : ℝ}
    (ha : 0<a) (hA : a<A) {g : ParameterSpace ell→Phase→ℝ}
    (hJ : W1ParameterLogJets g A D) : W1ParameterLogJets g a D := by
  have hsub := w1_variant_smaller_box_interior hA ell
  intro z
  obtain ⟨hreg,hb⟩ := w1_variant_log_jets_open (ha.trans hA) hJ z
  refine ⟨hreg.mono hsub,?_⟩
  intro j hj hj3 η hη
  have hn := isOpen_interior.mem_nhds (hsub hη)
  have hc := hreg.contDiffAt hn
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (w1_doubled_uniqueDiff ha ell)
    (hc.of_le (by exact_mod_cast hj3)) hη]
  exact hb j hj hj3 η (hsub hη)

theorem w1_variant_fisher_score_ordinary {ell : ℕ} {a A D : ℝ}
    (ha : 0<a) (hA : a<A) {g : ParameterSpace ell→Phase→ℝ}
    (hJ : W1ParameterLogJets g A D) {η : ParameterSpace ell} (hη : η∈doubledParameterBox a ell)
    (z : Phase) (i : Fin ell) :
    fisherScore g a η z i=fderiv ℝ (fun ξ=>Real.log (g ξ z)) η (EuclideanSpace.single i (1:ℝ)) := by
  have hh := w1_variant_smaller_box_interior hA ell hη
  have hc := ((w1_variant_log_jets_open (ha.trans hA) hJ z).1).contDiffAt (isOpen_interior.mem_nhds hh)
  have hd := hc.differentiableAt (by norm_num)
  unfold fisherScore
  rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (w1_doubled_uniqueDiff ha ell η hη)]

end RieszChaos.ProofsB
