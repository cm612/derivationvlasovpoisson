module
public import RieszChaos.ProofsB.InfoData.PerturbJointPotential
public import RieszChaos.ProofsB.InfoData.PerturbRelativeLogAll

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset MeasureTheory
open scoped ContDiff

/-- The true normalized initial log-density has uniformly bounded
positive joint jets through order four in the rescaled parameter. -/
theorem w1_perturb_joint_log_jets (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      let S := w1_jointParamScale m ell
      let U := S ⁻¹' w1ReserveBox a ell 0
      let f := fun p : ParameterSpace ell×Phase=>Real.log (w1PerturbDatum L B h (S p) p.2)
      ContDiffOn ℝ 4 f U ∧ ∀ j : ℕ,1≤j→j≤4→∀ p∈U,‖iteratedFDeriv ℝ j f p‖≤K := by
  obtain ⟨K₀,hK₀,hpot⟩ := w1_perturb_joint_potential_jets M C L
  let C' := fun r=>3*C r
  let D := 1+3*|C 0|
  let K := K₀+w1RelativeLogConstantN 4*D^4
  have hD : 1≤D := le_add_of_nonneg_right (by positivity)
  have hKL := w1RelativeLogConstantN_pos 4
  have hK : 1≤K := hK₀.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨K,hK,?_⟩
  intro m ell a B h H
  dsimp only
  let V := ParameterSpace ell×Phase
  let S := w1_jointParamScale m ell
  let U := S ⁻¹' w1ReserveBox a ell 0
  let R : V→L[ℝ] ParameterSpace ell := (3:ℝ)⁻¹ • S
  let h' := fun i z=>3*h i z
  let O := w1OpenParamBox a ell
  let Z := w1Partition L B h'
  let F := fun p : V=>w1PerturbPotential L B h (S p) p.2
  let T := fun x=>Real.log (Z x)
  let G := fun p=>F p-T (R p)
  let f := fun p : V=>Real.log (w1PerturbDatum L B h (S p) p.2)
  have hU : IsOpen U := (w1_reserve_open a ell 0).preimage S.continuous
  have hO : IsOpen O := w1OpenParamBox_isOpen a ell
  have H' : W1PerturbInput M m ell a C' B h' := w1_perturb_input_scaled H 3 (by norm_num)
  obtain ⟨q,hq,hrel⟩ := w1_partition_taylor_all H' L
  have hZ := (hq.of_le (show (4:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).contDiffOn
  have hR₀ : 0≤C' 0*(m:ℝ)^3 := mul_nonneg (H'.const_nonneg 0) (by positivity)
  obtain ⟨hT,hTb⟩ := w1_relative_partition_log_N 4 O Z (C' 0*(m:ℝ)^3)
    hO.uniqueDiffOn hZ (fun x hx=>(hrel x hx).1) hR₀
    (fun j hj hj4 x hx=>by
      rw [←(hq.of_le (show (4:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).eq_iteratedFDerivWithin_of_uniqueDiffOn
        (by exact_mod_cast hj4) hO.uniqueDiffOn hx]
      exact (hrel x hx).2 j)
  have hmap : MapsTo R U O := by
    intro p hp
    intro i
    change |(3:ℝ)⁻¹*(S p) i|<3*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    have hpp := hp i
    change |(S p) i|<(6-(0:ℕ))*a at hpp
    norm_num at hpp
    linarith [H.a_pos]
  have hF : ContDiff ℝ 4 F := by
    unfold F w1PerturbPotential
    have hb : ContDiff ℝ 4 (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z) :=
      ((w1_perturb_base_temperate L).1.of_le (by simp)).add
        (H.background_reg.of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega))))
    have hQ := (w1_param_covector_phase_jets H).1.of_le
      (show (4:ℕ∞ω)≤((M+10:ℕ):ℕ∞) by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega)))
    have hh : (fun p : V=>-japaneseBracket p.2+Real.sin (L*(velocity p.2) 0)+B p.2+
        ∑ i,(S p) i*h i p.2)=fun p=> (-japaneseBracket p.2+Real.sin (L*(velocity p.2) 0)+B p.2)+
        (w1ParamLinear h p.2) (S p) := by funext p; rw [w1ParamLinear_apply]
    rw [hh]
    exact (hb.comp contDiff_snd).add ((hQ.comp contDiff_snd).clm_apply S.contDiff)
  have hG : ContDiffOn ℝ 4 G U :=
    hF.contDiffOn.sub (hT.comp R.contDiff.contDiffOn hmap)
  have hE : EqOn f G U := by
    intro p hp
    have hqpos := (hrel (R p) (hmap hp)).1
    have heq := w1_perturb_datum_scaled L B h 3 (by norm_num) (S p)
    have hew : w1PerturbWeight L B h' (R p) p.2=Real.exp (F p) := by
      unfold h' R F w1PerturbPotential w1PerturbWeight
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      change (3:ℝ)⁻¹*(S p) i*(3*h i p.2)=(S p) i*h i p.2
      ring
    unfold f G T
    rw [←congrFun heq p.2]
    change Real.log (w1PerturbWeight L B h' (R p) p.2/Z (R p))=_
    rw [hew,Real.log_div (Real.exp_ne_zero _) hqpos.ne',Real.log_exp]
  refine ⟨hG.congr hE,?_⟩
  intro j hj hj4 p hp
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hS : ‖S‖≤((m:ℝ)^9)⁻¹ := by
    unfold S w1_jointParamScale
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((m:ℝ)^9)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  have hR : ‖R‖≤((m:ℝ)^9)⁻¹ := by
    unfold R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hS
  have hprod : (C' 0*(m:ℝ)^3)*‖R‖≤D := by
    refine (mul_le_mul_of_nonneg_left hR hR₀).trans ?_
    have hc : C' 0≤D := by unfold C' D; linarith [le_abs_self (C 0)]
    calc
      _ ≤ (D*(m:ℝ)^9)*((m:ℝ)^9)⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul hc (pow_le_pow_right₀ hm (by omega)) (by positivity) (by linarith)) (by positivity)
      _ = _ := by field_simp
  have hTcomp : ‖iteratedFDeriv ℝ j (fun y=>T (R y)) p‖≤w1RelativeLogConstantN 4*D^4 := by
    have hpre : IsOpen (R ⁻¹' O) := hO.preimage R.continuous
    have hp' : p∈R ⁻¹' O := hmap hp
    change ‖iteratedFDeriv ℝ j (T ∘ R) p‖≤_
    rw [←iteratedFDerivWithin_of_isOpen j hpre hp']
    rw [R.iteratedFDerivWithin_comp_right hT hO.uniqueDiffOn hpre.uniqueDiffOn (hmap hp) (by exact_mod_cast hj4)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ (w1RelativeLogConstantN 4*(C' 0*(m:ℝ)^3)^j)*‖R‖^j :=
        mul_le_mul_of_nonneg_right (hTb j hj hj4 _ (hmap hp)) (by positivity)
      _ = w1RelativeLogConstantN 4*((C' 0*(m:ℝ)^3)*‖R‖)^j := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (mul_nonneg hR₀ (norm_nonneg _)) hprod _).trans (pow_le_pow_right₀ hD hj4))
        hKL.le
  rw [←iteratedFDerivWithin_of_isOpen j hU hp,iteratedFDerivWithin_congr hE hp,
    iteratedFDerivWithin_of_isOpen j hU hp]
  unfold G
  have hTc : ContDiffAt ℝ 4 (fun p=>T (R p)) p := (hT.comp R.contDiff.contDiffOn hmap).contDiffAt (hU.mem_nhds hp)
  change ‖iteratedFDeriv ℝ j (F-(fun p=>T (R p))) p‖≤K
  rw [iteratedFDeriv_sub_apply (hF.contDiffAt.of_le (by exact_mod_cast hj4)) (hTc.of_le (by exact_mod_cast hj4))]
  exact (norm_sub_le _ _).trans (add_le_add (hpot m ell a B h H p hp j hj hj4) hTcomp)

end RieszChaos.ProofsB
