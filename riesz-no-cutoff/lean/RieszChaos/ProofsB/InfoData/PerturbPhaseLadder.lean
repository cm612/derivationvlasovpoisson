module
public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight
public import RieszChaos.ProofsB.InfoData.PerturbFieldGain
public import RieszChaos.ProofsB.InfoData.PerturbWindowFlow

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff

/-- Extract the exact weighted profile bounds used in the field gain. -/
theorem w1_weighted_jet_extract {T : ℝ} {f : ℝ→Phase→ℝ} {r : ℕ}
    (h : JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun t : Icc 0 T=>f t))
    (h0 : ∃ K : ℝ, 0≤K ∧ ∀ t∈fixedTimeInterval T,∀ z,‖f t z‖≤K*w1PhaseWeight z) :
    (∀ t∈fixedTimeInterval T,ContDiff ℝ r (f t)) ∧
    ∃ A H : ℝ,0≤A ∧ 0≤H ∧
      (∀ t∈fixedTimeInterval T,∀ j≤r,∀ z,
        japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤A) ∧
      (∀ t∈fixedTimeInterval T,∀ z z' : Phase,‖z-z'‖≤1 →
        ‖iteratedFDeriv ℝ r (f t) z-iteratedFDeriv ℝ r (f t) z'‖≤
          H*‖z-z'‖^(1/2:ℝ)*(japaneseBracket z^10)⁻¹) := by
  obtain ⟨hc,⟨K,hK⟩,_,H,hH⟩ := jet_to_contDiff r h
  obtain ⟨K0,hK0,hK0b⟩ := h0
  refine ⟨fun t ht=>hc ⟨t,ht⟩,max K0 K,max 0 H,(le_max_left _ _).trans' hK0,le_max_left _ _,?_,?_⟩
  · intro t ht j hj z
    have hw : 0≤w1PhaseWeight z := w1_phase_weight_slow.1 z
    have hbd : ‖iteratedFDeriv ℝ j (f t) z‖≤max K0 K*w1PhaseWeight z := by
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · rw [norm_iteratedFDeriv_zero]
        exact (hK0b t ht z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
      · exact (hK ⟨t,ht⟩ z j hj0 hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)
    unfold w1PhaseWeight at hbd
    rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos z) _),mul_comm] at hbd
    exact hbd
  · intro t ht z z' hzz
    exact (hH ⟨t,ht⟩ z z' hzz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      (w1_phase_weight_slow.1 z))

/-- Arbitrary-order phase regularity ladder for the actual short-time
transport solution. This uses the analytic gain of one derivative
from Hölder density jets, avoiding an order-dependent contraction
time in high norms. -/
theorem w1_perturb_phase_ladder {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L T : ℝ) (hT : 0≤T)
    {f : ℝ→Phase→ℝ} {φ : ℝ→ℝ→Phase→Phase}
    (hφ : IsVlasovCharacteristic 1 f φ)
    (htrans : ∀ t∈fixedTimeInterval T,∀ z,f t z=w1PerturbDatum L B h η (φ 0 t z))
    (hGc : Continuous (fun p : ℝ×Pos=>selfField 1 f p.1 p.2))
    {K : NNReal} (hG : ∀ t,LipschitzWith K (selfField 1 f t)) :
    (∀ r≤M,JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun t : Icc 0 T=>f t)) ∧
    JetH unitW (1/2:ℝ) M Phase (fun t : Icc 0 T=>φ 0 t) := by
  let G := selfField 1 f
  let F := vlasovField G
  have hF : IsTimeDepFlow F φ := (isVlasovCharacteristic_iff 1 f φ).mp hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hg := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F G vlasovField Function.uncurry
    exact continuous_snd.snd.prodMk hg
  have hLip := lipschitzWith_vlasovField hG
  obtain ⟨A,hA,hcmp⟩ := w1_flow_weight_comparison hT hFc hLip hF
  have htail : ∀ t : Icc (0:ℝ) T,∀ z,w1PhaseWeight (φ 0 t z)≤A^10*w1PhaseWeight z :=
    w1_phase_weight_flow hA hcmp
  have hφc : Continuous (fun p : Icc (0:ℝ) T×Phase=>φ 0 p.1 p.2) :=
    (hF.continuous_joint hLip).comp (continuous_const.prodMk
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
  have hL : ∃ D : ℝ,∀ (t : Icc (0:ℝ) T) z z',‖φ 0 t z-φ 0 t z'‖≤D*‖z-z'‖ := by
    refine ⟨Real.exp ((max 1 K:NNReal)*T),?_⟩
    intro t z z'
    have hb := timedepFlow_lipschitz_in_initial hLip hF 0 (t:ℝ) z z'
    rw [zero_sub,abs_neg,abs_of_nonneg t.property.1] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left t.property.2 (max 1 K).2)) (norm_nonneg _))
  obtain ⟨_,K0,hK0,hK0b⟩ := w1_initial_weighted_holder H η hη L 0 (by omega)
  have hf0 : ∃ K : ℝ,0≤K ∧ ∀ t∈fixedTimeInterval T,∀ z,‖f t z‖≤K*w1PhaseWeight z := by
    refine ⟨K0*A^10,by positivity,?_⟩
    intro t ht z
    rw [htrans t ht z]
    exact (hK0b _).trans ((mul_le_mul_of_nonneg_left (htail ⟨t,ht⟩ z) hK0).trans_eq (by ring))
  have hcompose (r : ℕ) (hr : r≤M)
      (hJ : 1≤r→JetH unitW (1/2:ℝ) r Phase (fun t : Icc 0 T=>φ 0 t)) :
      JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun t : Icc 0 T=>f t) := by
    obtain ⟨hg,K0,hK0,hK0b⟩ := w1_initial_weighted_holder H η hη L r (by omega)
    have hj := jet_comp w1_phase_weight_slow w1_phase_weight_slow (by norm_num) (by norm_num) r hg
      ⟨K0,hK0b⟩ hJ hφc hL ⟨A^10,htail⟩
    have he : (fun (t : Icc (0:ℝ) T) z=>w1PerturbDatum L B h η (φ 0 t z))=(fun (t : Icc (0:ℝ) T) z=>f t z) :=
      funext fun t=>funext fun z=>(htrans t t.property z).symm
    rwa [he] at hj
  have hgain (r : ℕ) (hJ : JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun t : Icc 0 T=>f t)) :
      JetH unitW (1/2:ℝ) (r+1) Phase (fun t : Icc 0 T=>φ 0 t) := by
    obtain ⟨hd,A1,H1,hA1,hH1,hbd,hholder⟩ := w1_weighted_jet_extract hJ hf0
    exact w1_window_flow_jet hT hG hF (by omega) (w1_field_gain r hGc hd hA1 hH1 hbd hholder)
  have hall (r : ℕ) (hr : r≤M) :
      JetH w1PhaseWeight (1/2:ℝ) r ℝ (fun t : Icc 0 T=>f t) := by
    induction r with
    | zero => exact hcompose 0 hr (by omega)
    | succ r ih => exact hcompose (r+1) hr (fun _=>hgain r (ih (by omega)))
  refine ⟨hall,?_⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by have := H.M_ge; omega : M≠0)
  rw [hr]
  exact hgain r (hall r (by omega))

end RieszChaos.ProofsB
