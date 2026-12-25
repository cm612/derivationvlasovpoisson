module
public import RieszChaos.ProofsB.InfoData.PerturbScoreLipschitz

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- Discharge the phase bootstrap of the exact finite-datum interface
using the proved arbitrary-order ladder, all-weight transport, and
bounded logarithmic Hessian. -/
theorem w1_phase_bootstrap (M : ℕ) (C : ℕ→ℝ) : W1PhaseBootstrap M C := by
  intro L hTtime hL hT m ell a B h H η hη f φ h0 hcl hφ htrans hpos hmass hGc hGd hDG hfields
  obtain ⟨K,hK,hKb⟩ := hfields
  let K' : NNReal := ⟨K*L,by positivity⟩
  have hLip : ∀ t,LipschitzWith K' (selfField 1 f t) := by
    intro t
    exact lipschitzWith_of_nnNorm_fderiv_le (hGd t) (fun x=>by
      rw [←NNReal.coe_le_coe,coe_nnNorm]
      have hb := (hKb t x).2.2
      rw [w1_riesz_coulomb_field] at hb
      exact hb)
  obtain ⟨_,hJ⟩ := w1_perturb_phase_ladder H η hη L hTtime hT.le hφ htrans hGc hLip
  obtain ⟨hφM,⟨D,hD⟩,_,_⟩ := jet_to_contDiff M hJ
  let R := max 1 D
  have hR : 1≤R := le_max_left _ _
  have hDb (t : ℝ) (ht : t∈fixedTimeInterval hTtime) (z : Phase)
      (j : ℕ) (hj : 1≤j) (hjM : j≤M) :
      ‖iteratedFDeriv ℝ j (φ 0 t) z‖≤R^j := by
    have hh := hD ⟨t,ht⟩ z j hj hjM
    rw [unitW,mul_one] at hh
    exact hh.trans ((le_max_right _ _).trans (le_self_pow₀ hR (by omega)))
  let G := selfField 1 f
  let F := vlasovField G
  have hF : IsTimeDepFlow F φ := (isVlasovCharacteristic_iff 1 f φ).mp hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hg := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F G vlasovField Function.uncurry
    exact continuous_snd.snd.prodMk hg
  obtain ⟨A,hA,hcmp⟩ := w1_flow_weight_comparison hT.le hFc (lipschitzWith_vlasovField hLip) hF
  have hinit : ContDiff ℝ (M:ℕ∞) (w1PerturbDatum L B h η) :=
    (w1_perturb_contDiff H η L).of_le (by exact_mod_cast (show M≤M+10 by omega))
  have hinitdec : ∀ j≤M,∀ k : ℕ,∃ R : ℝ,0≤R ∧ ∀ z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (w1PerturbDatum L B h η) z‖≤R := by
    intro j hj k
    obtain ⟨R,hR,hbd⟩ := w1_perturb_initial_rapid_decay M C L j (by omega) k
    exact ⟨R,hR,hbd m ell a B h H η hη⟩
  obtain ⟨hcd,hdec⟩ := w1_weighted_transport (T:=hTtime) hinit hinitdec
    (ψ:=fun t=>φ 0 t) (fun t ht=>hφM ⟨t,ht⟩) hR hA hDb hcmp
  have hef (t : ℝ) (ht : t∈fixedTimeInterval hTtime) : f t = w1PerturbDatum L B h η ∘ φ 0 t :=
    funext fun z=>htrans t ht z
  refine ⟨fun t ht=>by rw [hef t ht]; exact hcd t ht,?_,?_⟩
  · intro j hj k
    obtain ⟨R,hR,hbd⟩ := hdec j hj k
    exact ⟨R,hR,fun t ht z=>by rw [hef t ht]; exact hbd t ht z⟩
  · let B0 := 2+|L|+3*C 1
    let A0 := 6+L^2+3*C 2
    have hB0 : 0≤B0 := by unfold B0; linarith [abs_nonneg L,H.const_nonneg 1]
    have hA0 : 0≤A0 := by unfold A0; nlinarith [sq_nonneg L,H.const_nonneg 2]
    have hM2 : (2:ℕ)≤M := by have := H.M_ge; omega
    refine ⟨A0*R^4+B0*R^2,by positivity,?_⟩
    have hR2 : 0≤R^2 := by positivity
    have hscore := w1_transported_score_lipschitz
      (g:=w1PerturbDatum L B h η) (ψ:=fun t=>φ 0 t)
      (hinit.differentiable (by exact_mod_cast (show M≠0 by omega)))
      (w1_perturb_initial_mass H η hη L).2.1 htrans
      hB0 hA0 hR2 (w1_perturb_log_deriv H η hη L) (w1_perturb_log_gradient_lipschitz H η hη L)
      (fun t ht=>(hφM ⟨t,ht⟩).of_le (by exact_mod_cast hM2))
      (fun t ht z=>⟨(by rw [←norm_iteratedFDeriv_one]; exact
        (hDb t ht z 1 le_rfl (by omega)).trans (pow_le_pow_right₀ hR (by omega))),
        hDb t ht z 2 (by omega) hM2⟩)
    intro t ht z w
    exact (hscore t ht z w).trans_eq (by ring)

theorem w1_perturb_existence (M : ℕ) (C : ℕ→ℝ) : W1PerturbExistence M C :=
  w1_perturb_existence_of_phase_bootstrap M C (w1_phase_bootstrap M C)

end RieszChaos.ProofsB
