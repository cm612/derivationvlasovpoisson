module

public import RieszChaos.ProofsB.E3.SchurAux

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma continuous_section_snd {K : Phase → Phase → ℝ}
    (hK : Continuous (fun p : Phase × Phase => K p.1 p.2)) (w : Phase) :
    Continuous (fun u : Phase => K w u) := by
  simpa [Function.comp_def] using
    hK.comp (f := fun u : Phase => ((w, u) : Phase × Phase))
      (continuous_const.prodMk continuous_id)

lemma continuous_section_fst {K : Phase → Phase → ℝ}
    (hK : Continuous (fun p : Phase × Phase => K p.1 p.2)) (z : Phase) :
    Continuous (fun w : Phase => K w z) := by
  simpa [Function.comp_def] using
    hK.comp (f := fun w : Phase => ((w, z) : Phase × Phase))
      (continuous_id.prodMk continuous_const)

lemma continuous_section_snd_comp {X : Type*} [TopologicalSpace X]
    {K : Phase → Phase → ℝ} {p : X → Phase × Phase}
    (hK : Continuous (fun q : Phase × Phase => K q.1 q.2)) (hp : Continuous p)
    (hp2 : ∀ x, (p x).2 = (p x).2) :
    Continuous (fun x : X => K (p x).1 (p x).2) := by
  simpa [Function.comp_def] using hK.comp hp

lemma continuous_secDeriv_fst_fixed {K : Phase → Phase → ℝ}
    (hKf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p)) (w : Phase) :
    Continuous (fun z : Phase => secDeriv K w z) := by
  have hmap : Continuous (fun z : Phase => ((w, z) : Phase × Phase)) :=
    continuous_const.prodMk continuous_id
  simpa [secDeriv, Function.comp_def] using
    (hKf.comp hmap).clm_comp continuous_const

lemma continuous_secDeriv_snd_fixed {K : Phase → Phase → ℝ}
    (hKf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p)) (z : Phase) :
    Continuous (fun w : Phase => secDeriv K w z) := by
  have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
    continuous_id.prodMk continuous_const
  simpa [secDeriv, Function.comp_def] using
    (hKf.comp hmap).clm_comp continuous_const

lemma continuous_fstDeriv_fst_fixed {Q : Phase → Phase → ℝ}
    (hQf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p)) (w : Phase) :
    Continuous (fun z : Phase => fstDeriv Q z w) := by
  have hmap : Continuous (fun z : Phase => ((z, w) : Phase × Phase)) :=
    continuous_id.prodMk continuous_const
  simpa [fstDeriv, Function.comp_def] using
    (hQf.comp hmap).clm_comp continuous_const

lemma continuous_fstDeriv_snd_fixed {Q : Phase → Phase → ℝ}
    (hQf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p)) (z : Phase) :
    Continuous (fun w : Phase => fstDeriv Q z w) := by
  have hmap : Continuous (fun w : Phase => ((z, w) : Phase × Phase)) :=
    continuous_const.prodMk continuous_id
  simpa [fstDeriv, Function.comp_def] using
    (hQf.comp hmap).clm_comp continuous_const

lemma continuous_fstDeriv_both {Q : Phase → Phase → ℝ}
    (hQf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p)) :
    Continuous (fun p : Phase × Phase => fstDeriv Q p.1 p.2) := by
  simpa [fstDeriv, Function.comp_def] using
    (hQf.comp continuous_id).clm_comp continuous_const

end RieszChaos.ProofsB.E3
