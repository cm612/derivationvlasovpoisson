module
public import RieszChaos.ProofsB.InfoData.PerturbReserveBox
public import RieszChaos.ProofsB.InfoData.PerturbAnchoredParam
public import RieszChaos.ProofsB.InfoData.PerturbPotentialJets
public import RieszChaos.ProofsB.InfoData.PerturbLogFromInverse

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- The parameter-scaling linear map on the joint phase/parameter
space. In the p=m^9 η coordinates its operator norm is at most m^-9. -/
noncomputable def w1_jointParamScale (m ell : ℕ) :
    (ParameterSpace ell×Phase)→L[ℝ] ParameterSpace ell :=
  ((m:ℝ)^9)⁻¹ • ContinuousLinearMap.fst ℝ (ParameterSpace ell) Phase

/-- Uniform positive joint phase/parameter derivatives of the actual
initial log-weight in the rescaled parameter. They cost no power of m
and no dimension factor, on the whole reserve box. -/
theorem w1_perturb_joint_potential_jets (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∀ p : ParameterSpace ell×Phase,w1_jointParamScale m ell p∈w1ReserveBox a ell 0 →
      ∀ j : ℕ,1≤j→j≤4→
      ‖iteratedFDeriv ℝ j (fun y : ParameterSpace ell×Phase=>
        w1PerturbPotential L B h (w1_jointParamScale m ell y) y.2) p‖≤K := by
  let C' := fun r=>3*C r
  obtain ⟨A,hA,hphase⟩ := w1_perturb_potential_positive_jets M 4 C' L (by omega)
  let D := 1+∑ i∈range 5,|C i|
  have hD : 1≤D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  let K := 1+((Nat.factorial 4:ℝ)*(A+(5:ℝ)*2^4))*D^4
  have hK : 1≤K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,?_⟩
  intro m ell a B h H p hp j hj hj4
  let V := ParameterSpace ell×Phase
  let U := ParameterSpace ell
  let S : V→L[ℝ] U := w1_jointParamScale m ell
  let Q := w1ParamLinear h
  let b := fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let R := (ContinuousLinearMap.compL ℝ V U ℝ).flip S
  let Q' := R ∘ Q
  let ψ : V→L[ℝ] Phase := ContinuousLinearMap.snd ℝ U Phase
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hS : ‖S‖≤((m:ℝ)^9)⁻¹ := by
    unfold S w1_jointParamScale
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((m:ℝ)^9)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  have hR : ‖R‖≤((m:ℝ)^9)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>?_
    change ‖v.comp S‖≤_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  obtain ⟨hQ,hQb⟩ := w1_param_covector_phase_jets H
  have hQc : ContDiff ℝ 4 Q := hQ.of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega)))
  have hQ'c : ContDiff ℝ 4 Q' := R.contDiff.comp hQc
  have hb : ContDiff ℝ 4 b := ((w1_perturb_base_temperate L).1.of_le (by simp)).add
    (H.background_reg.of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega))))
  have hQ'bd (i : ℕ) (hi : i≤4) : ‖iteratedFDeriv ℝ i Q' (ψ p)‖≤D := by
    have h := R.norm_iteratedFDeriv_comp_left (f:=Q) (x:=ψ p) hQc.contDiffAt
      (by exact_mod_cast hi)
    have hCi : C i≤D := (le_abs_self _).trans ((single_le_sum (f:=fun i=>|C i|)
      (fun i _=>abs_nonneg _) (mem_range.mpr (by omega : i<5))).trans (le_add_of_nonneg_left zero_le_one))
    have hpw : (m:ℝ)^(3+i)≤(m:ℝ)^9 := pow_le_pow_right₀ hm (by omega)
    refine h.trans ?_
    calc
      _ ≤ ((m:ℝ)^9)⁻¹*(C i*(m:ℝ)^(3+i)) := mul_le_mul hR
        (hQb i (by omega) (ψ p)) (norm_nonneg _) (by positivity)
      _ ≤ ((m:ℝ)^9)⁻¹*(D*(m:ℝ)^9) := mul_le_mul_of_nonneg_left
        (mul_le_mul hCi hpw (by positivity) (by linarith)) (by positivity)
      _ = _ := by field_simp
  let η := S p
  let h' := fun i z=>3*h i z
  have H' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled H 3 (by norm_num)
  have hη : ((3:ℝ)⁻¹ • η)∈doubledParameterBox a ell := by
    intro i
    have hη' := hp i
    change |(3:ℝ)⁻¹*η i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    change |η i| < (6-(0:ℕ))*a at hη'
    norm_num at hη'
    linarith
  have hgeq : (fun z=>b z+Q' z p)=w1PerturbPotential L B h' ((3:ℝ)⁻¹ • η) := by
    funext z
    unfold b Q' R η h' w1PerturbPotential
    change -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+Q z (S p)=_
    rw [show Q z (S p)=∑ i,(S p) i*h i z from w1ParamLinear_apply _ _ _]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (S p) i*h i z=(3:ℝ)⁻¹*(S p) i*(3*h i z)
    ring
  have hψc : ContDiffOn ℝ 4 (fun y : V=>ψ y) univ := ψ.contDiff.contDiffOn
  have hψb (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
      ‖iteratedFDerivWithin ℝ i (fun y : V=>ψ y) univ p‖≤D^i := by
    rw [iteratedFDerivWithin_univ]
    rcases eq_or_lt_of_le hi with rfl|hlt
    · rw [norm_iteratedFDeriv_one,ψ.fderiv]
      exact (ContinuousLinearMap.norm_snd_le _ _ _).trans (by simpa using hD)
    · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      subst i
      rw [iteratedFDeriv_succ_eq_comp_right,show fderiv ℝ (fun y : V=>ψ y)=fun _=>ψ from funext fun _=>ψ.fderiv]
      simp only [Function.comp_apply,iteratedFDeriv_const_of_ne (by omega : r≠0),LinearIsometryEquiv.norm_map,Pi.zero_apply,norm_zero]
      change ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin r=>V) (V →L[ℝ] Phase))‖ ≤ D^(r+1)
      apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (show (0:ℝ)≤D by linarith) (r+1))
      intro v
      simp
      positivity
  have Hmix := w1_anchored_param_comp (s:=univ) (ψ:=fun y : V=>ψ y)
    (b:=b) (Q:=Q') (x:=p) (mem_univ _) uniqueDiffOn_univ hψc hb hQ'c hD hA.le hψb
    (fun i hi hi4=>by rw [hgeq]; exact hphase m ell a B h' H' _ hη i hi hi4 _)
    hQ'bd j hj hj4
  rw [iteratedFDerivWithin_univ] at Hmix
  have he : (fun y : V=>b (ψ y)+Q' (ψ y) y)=
      fun y : V=>w1PerturbPotential L B h (S y) y.2 := by
    funext y
    unfold b Q' R ψ w1PerturbPotential
    change -japaneseBracket y.2+Real.sin (L*(velocity y.2) 0)+B y.2+Q y.2 (S y)=_
    rw [show Q y.2 (S y)=∑ i,(S y) i*h i y.2 from w1ParamLinear_apply _ _ _]
  rw [he] at Hmix
  refine Hmix.trans ?_
  unfold K
  have hpow := pow_le_pow_right₀ hD hj4
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

end RieszChaos.ProofsB
