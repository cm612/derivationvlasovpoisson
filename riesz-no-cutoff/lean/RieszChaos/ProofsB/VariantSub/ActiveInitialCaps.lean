module

public import RieszChaos.ProofsB.VariantSub.JointFamilyParameterLimit
public import RieszChaos.ProofsB.VariantSub.SmoothInitialProfiles

/-! # Common weighted caps on the larger open parameter reserve -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

theorem variant_active_initial_caps {M : ℕ} (C : ℕ→ℝ) (L : ℝ) :
    ∃ B≥0,∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C v h →
      ∀ η∈w1ReserveBox a ell 0,
        let g := w1PerturbDatum L v h η
        ContDiff ℝ 1 g ∧ ∀ z,‖g z‖≤B*w1PhaseWeight z ∧
          ‖fderiv ℝ g z‖ ≤ B*w1PhaseWeight z := by
  let C' := fun j=>3*C j
  obtain ⟨B₀,hB₀,H₀⟩ := w1_perturb_initial_rapid_decay M C' L 0 (by omega) 10
  obtain ⟨B₁,hB₁,H₁⟩ := w1_perturb_initial_rapid_decay M C' L 1 (by omega) 10
  refine ⟨B₀+B₁,add_nonneg hB₀ hB₁,?_⟩
  intro m ell a v h H η hη g
  let h' := fun i z=>3*h i z
  have H' : W1PerturbInput M m ell a C' v h' := w1_perturb_input_scaled H 3 (by norm_num)
  have hη' : ((3:ℝ)⁻¹ • η)∈doubledParameterBox a ell := by
    intro i
    have hh := hη i
    change |(3:ℝ)⁻¹*η i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    norm_num at hh
    linarith
  have he : w1PerturbDatum L v h' ((3:ℝ)⁻¹ • η)=g :=
    w1_perturb_datum_scaled L v h 3 (by norm_num) η
  rw [←he]
  refine ⟨(w1_perturb_contDiff H' _ L).of_le (by exact_mod_cast (show 1≤M+10 by omega)),?_⟩
  intro z
  have h₀ := H₀ m ell a v h' H' _ hη' z
  have h₁ := H₁ m ell a v h' H' _ hη' z
  rw [norm_iteratedFDeriv_zero] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  constructor <;> rw [w1PhaseWeight,←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10),mul_comm]
  · exact h₀.trans (le_add_of_nonneg_right hB₁)
  · exact h₁.trans (le_add_of_nonneg_left hB₀)

end RieszChaos.ProofsB
