module
public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff Topology

/-- On the interior of the larger active parameter box, the same
within-derivative bounds give honest derivatives for differentiation
of the force and mass. -/
theorem w1_variant_log_jets_open {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (hJ : W1ParameterLogJets g a D) :
    ∀ z,ContDiffOn ℝ 3 (fun η=>Real.log (g η z)) (interior (doubledParameterBox a ell)) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ η∈interior (doubledParameterBox a ell),
      ‖iteratedFDeriv ℝ j (fun ξ=>Real.log (g ξ z)) η‖≤D^j := by
  intro z
  refine ⟨(hJ z).1.mono interior_subset,?_⟩
  intro j hj hj3 η hη
  have hn : doubledParameterBox a ell∈𝓝 η := mem_interior_iff_mem_nhds.mp hη
  have hD := (hJ z).1.contDiffAt hn
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv (w1_doubled_uniqueDiff ha ell) (hD.of_le (by exact_mod_cast hj3)) (interior_subset hη)]
  exact (hJ z).2 j hj hj3 η (interior_subset hη)

/-- Uniform first- and second-directional bounds on any segment
contained in the interior of the enlarged active box. -/
theorem w1_variant_log_direction {ell : ℕ} {g : ParameterSpace ell→Phase→ℝ} {a D : ℝ}
    (ha : 0<a) (hD : 0≤D) (hJ : W1ParameterLogJets g a D) (η v : ParameterSpace ell)
    {r : ℝ} (hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell)) (z : Phase) :
    let L (s : ℝ) := Real.log (g (η+s • v) z)
    (∀ s∈Icc (-r) r,HasDerivAt L (fderiv ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) v) s) ∧
    (∀ s∈Icc (-r) r,|deriv L s|≤D*‖v‖) := by
  intro L
  obtain ⟨hreg,hb⟩ := w1_variant_log_jets_open ha hJ z
  have hd (s : ℝ) (hs : s∈Icc (-r) r) : HasDerivAt L (fderiv ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) v) s := by
    have h := hreg.contDiffAt (isOpen_interior.mem_nhds (hη s hs))
    have h1 : DifferentiableAt ℝ (fun ξ=>Real.log (g ξ z)) (η+s • v) := h.differentiableAt (by norm_num)
    have hv : HasDerivAt (fun s : ℝ=>η+s • v) v s := by simpa only [id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add η
    exact h1.hasFDerivAt.comp_hasDerivAt s hv
  refine ⟨hd,?_⟩
  intro s hs
  rw [(hd s hs).deriv,←Real.norm_eq_abs]
  have H := hb 1 le_rfl (by omega) (η+s • v) (hη s hs)
  rw [norm_iteratedFDeriv_one, pow_one] at H
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right H (norm_nonneg _))

end RieszChaos.ProofsB
