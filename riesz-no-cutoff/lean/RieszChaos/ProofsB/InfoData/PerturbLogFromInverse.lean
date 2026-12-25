module
public import RieszChaos.ProofsB.InfoData.PerturbAnchoredParam
public import RieszChaos.ProofsB.InfoData.PerturbPotentialJets
public import RieszChaos.ProofsB.InfoData.PerturbRelativeLogAll
public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- Exactly the last composition step in eq:param-der. It suffices to
prove three parameter jets of the inverse characteristic in the
m^9 scale. Composition with the affine perturbed datum and
normalizing partition gives the required log-density jets with no
additional power of m, even at unbounded phase points. -/
theorem w1_param_log_from_inverse_jets (M : ℕ) (C : ℕ→ℝ) (L D : ℝ) (hD : 1≤D) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∀ ψ : ParameterSpace ell→Phase→Phase,
        (∀ z,ContDiffOn ℝ 3 (fun η=>ψ η z) (doubledParameterBox a ell)) →
        (∀ z,∀ j : ℕ,1≤j→j≤3→∀ η∈doubledParameterBox a ell,
          ‖iteratedFDerivWithin ℝ j (fun ξ=>ψ ξ z) (doubledParameterBox a ell) η‖≤(D*(m:ℝ)^9)^j) →
        W1ParameterLogJets (fun η z=>w1PerturbDatum L B h η (ψ η z)) a (K*(m:ℝ)^9) := by
  obtain ⟨A,hA,hAjet⟩ := w1_perturb_potential_positive_jets M 3 C L (by omega)
  let Csum := ∑ i∈range 4,|C i|
  let R := 1+D+Csum
  let F := (Nat.factorial 3:ℝ)*(A+4*2^3)+w1RelativeLogConstantN 3
  let K := (1+F)*R
  have hCs : 0≤Csum := sum_nonneg fun i _=>abs_nonneg _
  have hR : 1≤R := by unfold R; linarith
  have hF : 0≤F := by unfold F; have := w1RelativeLogConstantN_pos 3; positivity
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le (by linarith) hR
  refine ⟨K,hK,?_⟩
  intro m ell a B h H ψ hψc hψb
  let s := doubledParameterBox a ell
  let W := R*(m:ℝ)^9
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hW : 1≤W := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hm)
  have hu := w1_doubled_uniqueDiff H.a_pos ell
  let b := fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let Q := w1ParamLinear h
  have hb : ContDiff ℝ 3 b := ((w1_perturb_base_temperate L).1.of_le (by simp)).add
    (H.background_reg.of_le (by change ((3:ℕ∞):ℕ∞ω)≤_; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 3≤M+10 by omega))))
  obtain ⟨hQ,hQb⟩ := w1_param_covector_phase_jets H
  have hQc : ContDiff ℝ 3 Q := hQ.of_le (by change ((3:ℕ∞):ℕ∞ω)≤_; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 3≤M+10 by omega)))
  have hQW (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j Q z‖≤W := by
    have hCj := (le_abs_self (C j)).trans
      (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega : j<4)))
    exact (hQb j (by omega) z).trans (mul_le_mul (hCj.trans (by unfold R; linarith))
      (pow_le_pow_right₀ hm (by omega)) (by positivity) (by linarith))
  obtain ⟨p,hp,hpbd⟩ := w1_partition_taylor_all H L
  have hsub : s⊆w1OpenParamBox a ell := w1Doubled_subset_open H.a_pos ell
  have hp' := (hp.of_le (show (3:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).mono hsub
  let Z := w1Partition L B h
  let R₀ := C 0*(m:ℝ)^3
  have hR₀ : 0≤R₀ := mul_nonneg (H.const_nonneg 0) (by positivity)
  have hRW : R₀≤W := by
    have hc := (le_abs_self (C 0)).trans (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega : 0<4)))
    exact mul_le_mul (hc.trans (by unfold R; linarith)) (pow_le_pow_right₀ hm (by omega)) (by positivity) (by linarith)
  have hZp (η : ParameterSpace ell) (hη : η∈s) : 0<Z η := (hpbd η (hsub hη)).1
  have hrel (j : ℕ) (_hj : 1≤j) (hj3 : j≤3) (η : ParameterSpace ell) (hη : η∈s) :
      ‖iteratedFDerivWithin ℝ j Z s η‖≤R₀^j*Z η := by
    rw [←hp'.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hj3) hu hη]
    exact (hpbd η (hsub hη)).2 j
  obtain ⟨hlogZ,hlogZb⟩ := w1_relative_partition_log_N 3 s Z R₀ hu hp'.contDiffOn hZp hR₀ hrel
  intro z
  let f := fun η=>w1PerturbDatum L B h η (ψ η z)
  let G := fun η=>b (ψ η z)+Q (ψ η z) η
  have hG : ContDiffOn ℝ 3 G s := (hb.comp_contDiffOn (hψc z)).add
    ((hQc.comp_contDiffOn (hψc z)).clm_apply contDiff_id.contDiffOn)
  have he : EqOn (fun η=>Real.log (f η)) (fun η=>G η-Real.log (Z η)) s := by
    intro η hη
    unfold f w1PerturbDatum
    change Real.log (w1PerturbWeight L B h η (ψ η z)/Z η)=_
    rw [Real.log_div (show w1PerturbWeight L B h η (ψ η z)≠0 from Real.exp_ne_zero _) (hZp η hη).ne']
    unfold w1PerturbWeight G b Q
    simp [Real.log_exp,w1ParamLinear_apply]
  refine ⟨(hG.sub hlogZ).congr he,?_⟩
  intro j hj hj3 η hη
  have hgb (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
      ‖iteratedFDeriv ℝ i (fun y=>b y+Q y η) (ψ η z)‖≤A := by
    have he' : (fun y=>b y+Q y η)=w1PerturbPotential L B h η := by
      funext y; unfold b Q w1PerturbPotential; rw [w1ParamLinear_apply]
    rw [he']
    exact hAjet m ell a B h H η hη i hi hi3 _
  have hψW (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
      ‖iteratedFDerivWithin ℝ i (fun ξ=>ψ ξ z) s η‖≤W^i :=
    (hψb z i hi hi3 η hη).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by unfold R; linarith) (by positivity)) _)
  have hGb := w1_anchored_param_comp hη hu (hψc z) hb hQc hW hA.le hψW hgb
    (fun i hi=>hQW i hi _) j hj hj3
  have hZb := (hlogZb j hj hj3 η hη).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRW _) (w1RelativeLogConstantN_pos 3).le)
  change ‖iteratedFDerivWithin ℝ j (fun η=>Real.log (f η)) s η‖≤_
  rw [iteratedFDerivWithin_congr he hη j]
  change ‖iteratedFDerivWithin ℝ j (G-fun ξ=>Real.log (Z ξ)) s η‖≤_
  rw [iteratedFDerivWithin_sub_apply ((hG.of_le (by exact_mod_cast hj3)) η hη)
    ((hlogZ.of_le (by exact_mod_cast hj3)) η hη) hu hη]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖iteratedFDerivWithin ℝ j G s η‖+
        ‖iteratedFDerivWithin ℝ j (fun ξ=>Real.log (Z ξ)) s η‖≤F*W^j :=
    (add_le_add hGb hZb).trans_eq (by unfold F; ring)
  refine hsum.trans ?_
  have hFF : F≤(1+F)^j := (le_add_of_nonneg_left (by norm_num)).trans
    (le_self_pow₀ (by linarith) (by omega))
  calc
    _ ≤ (1+F)^j*W^j := mul_le_mul_of_nonneg_right hFF (by positivity)
    _ = _ := by rw [←mul_pow]; unfold W K; ring

end RieszChaos.ProofsB
