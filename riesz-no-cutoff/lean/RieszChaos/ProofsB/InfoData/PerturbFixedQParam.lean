module
public import RieszChaos.ProofsB.InfoData.PerturbMixtureParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- Dimension-free log-jet input: stronger than coordinate estimates,
and naturally supplied by the nonlinear parameter variation equations. -/
def W1ParameterLogJets {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a D : ℝ) : Prop :=
  ∀ z, ContDiffOn ℝ 3 (fun η=>Real.log (g η z)) (doubledParameterBox a ell) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ η ∈ doubledParameterBox a ell,
      ‖iteratedFDerivWithin ℝ j (fun ξ=>Real.log (g ξ z))
        (doubledParameterBox a ell) η‖ ≤ D^j

/-- The actual reference choices preserve the nonlinear log-jet
bound, including N=1 where the reference is the fixed density W. -/
theorem w1_fixedQ_parameter_from_jets {ell : ℕ} {a D : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D)
    {f : ParameterSpace ell → ℝ → Phase → ℝ} (t : ℝ)
    (hp : ∀ η ∈ doubledParameterBox a ell,∀ z,0 < f η t z)
    (hJ : W1ParameterLogJets (fun η=>f η t) a D)
    (choice : FixedQChoice) (N : ℕ) (hN : 1 ≤ N) :
    ∀ z, ContDiffOn ℝ 3 (fun η=>Real.log (fixedQ choice (f η) N t z))
      (doubledParameterBox a ell) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ η ∈ doubledParameterBox a ell,
        ‖iteratedFDerivWithin ℝ j (fun ξ=>Real.log (fixedQ choice (f ξ) N t z))
          (doubledParameterBox a ell) η‖ ≤ 6*D^j := by
  intro z
  cases choice
  · refine ⟨(hJ z).1,?_⟩
    intro j hj hj3 η hη
    exact ((hJ z).2 j hj hj3 η hη).trans (by nlinarith [pow_nonneg hD j])
  · let A := 1-(N:ℝ)⁻¹
    let B := (N:ℝ)⁻¹*fixedW z
    have hA : 0 ≤ A := one_sub_inv_nat_nonneg N
    have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hB : 0 < B := mul_pos (inv_pos.mpr hNp) (fixedW_pos z)
    obtain ⟨hc,hb⟩ := w1_mix_param_opnorm (w1_doubled_uniqueDiff ha ell)
      (hJ z).1 hD (hJ z).2 hA hB.le (by linarith)
    have he : EqOn (fun η=>Real.log (fixedQ .mixture (f η) N t z))
        (fun η=>Real.log (A*Real.exp (Real.log (f η t z))+B)) (doubledParameterBox a ell) := by
      intro η hη
      simp only [fixedQ_mixture,A,B,Real.exp_log (hp η hη z)]
    refine ⟨hc.congr he,?_⟩
    intro j hj hj3 η hη
    rw [iteratedFDerivWithin_congr he hη j]
    exact hb j hj hj3 η hη

/-- Conclude the manuscript's posterior derivative bounds with
uniform constants from initial and propagated operator-norm jets. -/
theorem w1_perturb_posterior_from_jets {ell : ℕ} {a K₀ K : ℝ} {m : ℕ}
    (ha : 0 < a) (hK₀ : 0 ≤ K₀) (hK : 1 ≤ K)
    {f₀ : ParameterSpace ell → Phase → ℝ}
    {f : ParameterSpace ell → ℝ → Phase → ℝ} (t : ℝ)
    (hp : ∀ η ∈ doubledParameterBox a ell,∀ z,0 < f η t z)
    (h0 : paramLogDerivativeBound f₀ a m K₀)
    (hJ : W1ParameterLogJets (fun η=>f η t) a (K*(m:ℝ)^9))
    (choice : FixedQChoice) (N : ℕ) (hN : 1 ≤ N) :
    PosteriorDerivativeBounds ⟨f₀,fun N t η=>fixedQ choice (f η) N t⟩ a N t m (K₀+6*K^3) := by
  have hD : 0 ≤ K*(m:ℝ)^9 := by positivity
  have h := w1_fixedQ_parameter_from_jets ha hD t hp hJ choice N hN
  refine ⟨⟨h0.1,?_⟩,⟨fun z=>(h z).1,?_⟩⟩
  · intro j hj hj3 indices η hη z
    exact (h0.2 j hj hj3 indices η hη z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity) : K₀ ≤ K₀+6*K^3) (by positivity))
  · intro j hj hj3 indices η hη z
    unfold paramPartialDeriv
    rw [←Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have hh := (h z).2 j hj hj3 η hη
    have hpow : K^j≤K^3 := pow_le_pow_right₀ hK hj3
    have hbound : 6*(K*(m:ℝ)^9)^j ≤ (K₀+6*K^3)*(m:ℝ)^(9*j) := by
      rw [mul_pow,←pow_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    simpa using hh.trans hbound

end RieszChaos.ProofsB
