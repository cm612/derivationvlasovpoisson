module

public import RieszChaos.ProofsB.InfoGram.FinitePhysicalChart
public import RieszChaos.ProofsB.VariantSub.ActiveChartJets

/-! # The active log jets belong to the actual finite-regularity profile law -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

set_option maxHeartbeats 1300000 in
theorem fixed_finite_active_chart_transfer {M : ℕ} {A K : ℝ}
    {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) (F : VariantCommonFrame A K χ)
    (C : ℕ→ℝ) (L : ℝ)
    (hCaps : ∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C v h →
      ∀ η∈w1ReserveBox a ell 0,
        let g := w1PerturbDatum L v h η
        ContDiff ℝ 1 g ∧ ∀ z,‖g z‖ ≤ F.B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ F.B*w1PhaseWeight z) :
    ∃ D C₀ : ℝ,1≤D ∧ 0<C₀ ∧
      ∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ)
        (hI : W1PerturbInput M m ell a C v h)
        (g : ParameterSpace ell→Phase→ℝ)
        (P : ∀ η : ParameterSpace ell,VariantPhysicalProfile F.T F.R 2 0 χ (g η)),
      EqOn g (w1PerturbDatum L v h) (doubledParameterBox a ell) →
      paramLogDerivativeBound g a m C₀ ∧
      ∀ t,W1ParameterLogJets (fun η=>(P η).density t) a (D*(m:ℝ)^9) := by
  obtain ⟨D,hD,HD⟩ := variant_joint_family_parameter_limit F.T_pos.le F.R_nonneg M C L
  obtain ⟨C₀,hC₀,H₀⟩ := w1_perturb_initial_param (M:=M) C
  refine ⟨D,C₀,hD,hC₀,?_⟩
  intro m ell a v h hI g P hInit
  let c : ℝ := (m:ℝ)^9
  let scale : ParameterSpace ell→L[ℝ] ParameterSpace ell :=
    c⁻¹ • ContinuousLinearMap.id ℝ (ParameterSpace ell)
  let S := scale ⁻¹' w1ReserveBox a ell 0
  let f (η : ParameterSpace ell) := w1PerturbDatum L v h (scale η)
  have hc : 0<c := by dsimp [c]; exact pow_pos (by exact_mod_cast (show 0 < m by linarith [hI.m_ge])) _
  have hS (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) : c • η∈S := by
    have he : scale (c • η)=η := by simp [scale,smul_smul,mul_inv_cancel₀ hc.ne']
    change scale (c • η) ∈ w1ReserveBox a ell 0
    rw [he]
    intro i
    have hi := hη i
    change |η i| ≤ 2*a at hi
    simp only [Nat.cast_zero,sub_zero]
    linarith [hI.a_pos]
  have hB η (hη : η∈S) := hCaps m ell a v h hI (scale η) hη
  obtain ⟨Q⟩ := F.allFamilies (by norm_num : (1:ℝ)<2) le_rfl le_rfl S f (fun η hη=>(hB η hη).1)
    (fun η hη z=>((hB η hη).2 z).1) (fun η hη z=>((hB η hη).2 z).2)
  refine ⟨(infoGram_active_derivative_transfer _ _ hInit (H₀ L m ell a v h hI)).1,?_⟩
  intro t z
  have hj := HD hχ (by norm_num : (1:ℝ)<2) le_rfl le_rfl m ell a v h hI Q t z
  have he : EqOn (fun η=>Real.log ((P η).density t z))
      (fun η=>Real.log (w1PerturbDatum L v h η (Q.inverse (c • η) t z))) (doubledParameterBox a ell) := by
    intro η hη
    have hscale : scale (c • η)=η := by simp [scale,smul_smul,mul_inv_cancel₀ hc.ne']
    have hfib : f (c • η)=g η := by
      dsimp only [f]
      rw [hscale]
      exact (hInit hη).symm
    have hx := variant_picard_fiber_uniqueness Q (P η).picard
      (hS η hη) (mem_univ 0) hfib F.R_nonneg
    exact congrArg Real.log ((congrFun (hInit hη) _).trans
      (congrArg (w1PerturbDatum L v h η) (congrFun (congrFun hx t) z).symm))
  refine ⟨hj.1.congr he,?_⟩
  intro j hj' hj₃ η hη
  rw [iteratedFDerivWithin_congr he hη j]
  exact hj.2 j hj' hj₃ η hη

end RieszChaos.ProofsB
