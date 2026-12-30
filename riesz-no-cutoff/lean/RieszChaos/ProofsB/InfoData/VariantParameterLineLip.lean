module
public import RieszChaos.ProofsB.InfoData.VariantParameterDensity

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The actual log-density and density are uniformly Lipschitz along
a direction inside the enlarged parameter cube; these bounds justify
both velocity continuity and the field difference quotient. -/
theorem w1_variant_parameter_line_lip {ell : ℕ} {T a D A : ℝ}
    (ha : 0<a) (hD : 0≤D) (hA : 0≤A) (g : ParameterSpace ell→ℝ→Phase→ℝ)
    (η v : ParameterSpace ell) {r : ℝ} (hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell))
    (hp : ∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,0<g ξ t z)
    (hcap : ∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,‖g ξ t z‖≤A*w1PhaseWeight z)
    (hJ : ∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun ξ=>g ξ t) a D) :
    ∀ s∈Ioo (-r) r,∀ t∈fixedTimeInterval T,∀ z,
      |Real.log (g (η+s • v) t z)-Real.log (g η t z)|≤D*‖v‖*|s| ∧
      ‖g (η+s • v) t z-g η t z‖≤(A*D*‖v‖*|s|)*w1PhaseWeight z := by
  intro s hs t ht z
  have h0 : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  have h1 := w1_variant_log_direction ha hD (hJ t ht) η v hr hη z
  have h2 := w1_variant_parameter_density ha hD hA g η v hr hη hp hcap hJ
  have hw : w1PhaseWeight z≤1 := by
    unfold w1PhaseWeight
    apply inv_le_one_of_one_le₀
    have H := (le_max_left _ _).trans (w1_jb_norm_comparison z).1
    exact one_le_pow₀ H
  have hl := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_fderiv_le
    (fun s hs=>(h1.1 s (Ioo_subset_Icc_self hs)).differentiableAt)
    (fun s hs=>by
      rw [←norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
      exact h1.2 s (Ioo_subset_Icc_self hs)) h0 hs
  have hden := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_fderiv_le
    (fun s hs=>((h2 s hs t ht z).1).differentiableAt)
    (fun s hs=>by
      rw [←norm_deriv_eq_norm_fderiv,(h2 s hs t ht z).1.deriv]
      exact (h2 s hs t ht z).2) h0 hs
  refine ⟨by simpa only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs] using hl,?_⟩
  simpa only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs, mul_assoc,mul_comm,mul_left_comm] using hden

end RieszChaos.ProofsB
