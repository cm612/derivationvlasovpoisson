module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorJointContinuity
public import RieszChaos.ProofsB.InfoData.VariantMixtureCertificate

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Matrix RieszChaos.Proofs
open scoped ContDiff

theorem w1_variant_param_bound_of_jets {ell m : ℕ} {a K : ℝ}
    (ha : 0<a) (hK : 1≤K) (g : ParameterSpace ell→Phase→ℝ)
    (hJ : W1ParameterLogJets g a (K*(m:ℝ)^9)) :
    paramLogDerivativeBound g a m (K^3) := by
  refine ⟨fun z=>(hJ z).1,?_⟩
  intro j hj hj3 indices η hη z
  unfold paramPartialDeriv
  rw [←Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have H := (hJ z).2 j hj hj3 η hη
  have hpow : K^j ≤ K^3 := pow_le_pow_right₀ hK hj3
  have hbound : (K*(m:ℝ)^9)^j ≤ K^3*(m:ℝ)^(9*j) := by
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  simpa using H.trans hbound

/-- Genuine local posterior density data and information certificate.
The pure information bound is transferred to either prescribed reference,
with a quantitative, explicit mixture HS error. -/
theorem w1_variant_local_posterior {ell m N : ℕ} {a K t c C G e : ℝ}
    (ha : 0<a) (hK : 1≤K) (hN : 2≤N) (hc : 0<c)
    (f : ParameterSpace ell→ℝ→Phase→ℝ)
    (hp : ∀ η∈doubledParameterBox a ell,∀ s∈({0,t}:Set ℝ),IsPositiveProbabilityDensity (f η s))
    (hcont : ∀ η∈doubledParameterBox a ell,∀ s∈({0,t}:Set ℝ),Continuous (f η s))
    (hJ : ∀ s∈({0,t}:Set ℝ),W1ParameterLogJets (fun η=>f η s) a (K*(m:ℝ)^9))
    (hinfo : ∀ η∈doubledParameterBox a ell,
      let P : ParameterizedLaw ell := ⟨fun ξ=>f ξ 0,fun _ s ξ=>f ξ s⟩
      matrixSpectralBounds c C (fisherInitial P a η) ∧
      matrixSpectralBounds c C (fisherTime P a N t η) ∧
      G≤posteriorFullHSSq P a N t η)
    (he : 0≤e) (hec : e≤(c/2)^2) (heG : e≤G/4)
    (herr : ∀ (A H : Matrix (Fin ell) (Fin ell) ℝ),
      (∀ i j,|A i j-H i j| ≤ (2*K^2)*(m:ℝ)^18/N)→matrixHSSq (A-H)≤e)
    (choice : FixedQChoice) :
    let D : ParameterizedLaw ell := ⟨fun ξ=>f ξ 0,fun n s ξ=>fixedQ choice (f ξ) n s⟩
    PosteriorDerivativeBounds D a N t m (7*K^3) ∧ PosteriorDensityAssumptions D a N t ∧
    FisherSpectralBounds D a N t (c/2) (C+c/2) ∧
    ∀ η∈doubledParameterBox a ell,G/4≤posteriorFullHSSq D a N t η := by
  intro D
  let P : ParameterizedLaw ell := ⟨fun ξ=>f ξ 0,fun _ s ξ=>f ξ s⟩
  have h0 : (0:ℝ)∈({0,t}:Set ℝ) := by simp
  have ht : t∈({0,t}:Set ℝ) := by simp
  have hK0 : 0≤K := zero_le_one.trans hK
  have hK3 : 0<K^3 := pow_pos (zero_lt_one.trans_le hK) _
  have hK' : 0≤K*(m:ℝ)^9 := by positivity
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hδ : 0≤(N:ℝ)⁻¹ := inv_nonneg.mpr hN0.le
  have hδ' : (N:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hN1
  have hd0 := w1_variant_param_bound_of_jets ha hK (fun ξ=>f ξ 0) (hJ 0 h0)
  have hdt := w1_variant_param_bound_of_jets ha hK (fun ξ=>f ξ t) (hJ t ht)
  have h0m : JointMeasurableOnDoubledBox P.f0 a :=
    (w1_variant_posterior_joint_continuity ha hK' (fun ξ=>f ξ 0)
      (fun η hη=>(hp η hη 0 h0).positive) (fun η hη=>hcont η hη 0 h0) (hJ 0 h0)).measurable
  have htm : JointMeasurableOnDoubledBox (P.qt N t) a :=
    (w1_variant_posterior_joint_continuity ha hK' (fun ξ=>f ξ t)
      (fun η hη=>(hp η hη t ht).positive) (fun η hη=>hcont η hη t ht) (hJ t ht)).measurable
  have hdenP : PosteriorDensityAssumptions P a N t :=
    w1_variant_posterior_density ha hK3 P (fun η hη=>hp η hη 0 h0) (fun η hη=>hp η hη t ht) h0m htm ⟨hd0,hdt⟩
  have hpD : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (D.qt N t η) := by
    intro η hη
    have H := hp η hη t ht
    cases choice
    · exact H
    · refine ⟨?_,?_,?_⟩
      · intro z
        change 0<(1-(N:ℝ)⁻¹)*f η t z+(N:ℝ)⁻¹*fixedW z
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hδ') (H.positive z).le) (mul_pos (inv_pos.mpr hN0) (fixedW_pos z))
      · exact (H.integrable.const_mul _).add (fixedW_integrable.const_mul _)
      · change ∫ z,(1-(N:ℝ)⁻¹)*f η t z+(N:ℝ)⁻¹*fixedW z=1
        rw [integral_add (H.integrable.const_mul _) (fixedW_integrable.const_mul _),integral_const_mul,integral_const_mul,H.integral_eq_one,fixedW_integral_one]
        ring
  have hmD : JointMeasurableOnDoubledBox (D.qt N t) a := by
    cases choice
    · exact htm
    · exact (measurable_const.mul htm).add (measurable_const.mul (fixedW_measurable.comp measurable_snd))
  have hdD : PosteriorDerivativeBounds D a N t m (7*K^3) := by
    have H := w1_perturb_posterior_from_jets ha hK3.le hK t
      (fun η hη=>(hp η hη t ht).positive) hd0 (hJ t ht) choice N (by omega)
    convert H using 1 <;> ring
  have hdenD := w1_variant_posterior_density ha (by positivity : 0<7*K^3) D (fun η hη=>hp η hη 0 h0) hpD h0m hmD hdD
  have hM (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      matrixHSSq (fisherTime D a N t η-fisherTime P a N t η) ≤ e := by
    cases choice
    · have heq : (D.qt N t) = P.qt N t := rfl
      rw [show fisherTime D a N t η = fisherTime P a N t η by unfold fisherTime; rw [heq]]
      simpa [matrixHSSq] using he
    · apply herr
      intro i j
      have hdiff (z : Phase) : DifferentiableWithinAt ℝ (fun ξ=>f ξ t z) (doubledParameterBox a ell) η := by
        apply (((hJ t ht z).1.differentiableOn (by norm_num) η hη).exp).congr
        · intro ξ hξ
          exact (Real.exp_log ((hp ξ hξ t ht).positive z)).symm
        · exact (Real.exp_log ((hp η hη t ht).positive z)).symm
      have hscore (i : Fin ell) (z : Phase) : |fisherScore (fun ξ=>f ξ t) a η z i| ≤ K*(m:ℝ)^9 := by
        have H := (hJ t ht z).2 1 le_rfl (by omega) η hη
        rw [norm_iteratedFDerivWithin_one _ (w1_doubled_uniqueDiff ha ell η hη),pow_one] at H
        unfold fisherScore
        rw [←Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using H)
      have HH := w1_variant_mixture_fisher_entry ha hδ hδ' hK' (fun ξ=>f ξ t) fixedW η hη
        (hp η hη t ht).positive fixedW_pos (hp η hη t ht).integrable fixedW_integrable
        (hp η hη t ht).integral_eq_one fixedW_integral_one hdiff hscore hdenP.2.2.2.2.2 hdenD.2.2.2.2.2 i j
      rw [abs_sub_comm] at HH
      change |fisherMatrix (fun ξ z=>(1-(N:ℝ)⁻¹)*f ξ t z+(N:ℝ)⁻¹*fixedW z) a η i j-
        fisherMatrix (fun ξ=>f ξ t) a η i j|≤_
      convert HH using 1
      ring
  refine ⟨hdD,hdenD,?_,?_⟩
  · intro η hη
    have H := hinfo η hη
    have H' := w1_variant_mixture_certificate (fisherInitial P a η) (fisherTime P a N t η) (fisherTime D a N t η)
      hc H.1 H.2.1 H.2.2 ((hM η hη).trans hec) ((hM η hη).trans heG)
    exact ⟨H'.1,H'.2.1⟩
  · intro η hη
    have H := hinfo η hη
    exact (w1_variant_mixture_certificate (fisherInitial P a η) (fisherTime P a N t η) (fisherTime D a N t η)
      hc H.1 H.2.1 H.2.2 ((hM η hη).trans hec) ((hM η hη).trans heG)).2.2

end RieszChaos.ProofsB
