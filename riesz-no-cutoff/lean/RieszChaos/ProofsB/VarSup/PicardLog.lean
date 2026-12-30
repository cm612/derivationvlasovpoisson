module

public import RieszChaos.ProofsB.VarSup.PicardBracket
public import RieszChaos.ProofsB.VarSup.PicardLinear

/-! # Logarithmic derivatives of the transported density

Adapted from the InfoData estimates for PerturbLogFromInverse, PerturbJointPotential, PerturbJointLog.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set Finset
open scoped ContDiff

theorem param_log_from_inverse_jets (M : ℕ) (C : ℕ→ℝ) (L D : ℝ) (hD : 1≤D) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h →
      ∀ ψ : ParameterSpace ell→Phase→Phase,
        (∀ z,ContDiffOn ℝ 3 (fun η=>ψ η z) (doubledParameterBox a ell)) →
        (∀ z,∀ j : ℕ,1≤j→j≤3→∀ η∈doubledParameterBox a ell,
          ‖iteratedFDerivWithin ℝ j (fun ξ=>ψ ξ z) (doubledParameterBox a ell) η‖≤(D*(m:ℝ)^9)^j) →
        VarSupLogJets (fun η z=>PerturbDatum L B h η (ψ η z)) a (K*(m:ℝ)^9) := by
  obtain ⟨A,hA,hAjet⟩ := perturb_potential_positive_jets M 3 C L (by omega)
  let Csum := ∑ i∈range 4,|C i|
  let R := 1+D+Csum
  let F := (Nat.factorial 3:ℝ)*(A+4*2^3)+RelativeLogConstantN 3
  let K := (1+F)*R
  have hCs : 0≤Csum := sum_nonneg fun i _=>abs_nonneg _
  have hR : 1≤R := by unfold R; linarith
  have hF : 0≤F := by unfold F; have := RelativeLogConstantN_pos 3; positivity
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le (by linarith) hR
  refine ⟨K,hK,?_⟩
  intro m ell a B h H ψ hψc hψb
  let s := doubledParameterBox a ell
  let W := R*(m:ℝ)^9
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hW : 1≤W := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hm)
  have hu := doubled_uniqueDiff H.a_pos ell
  let b := fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let Q := ParamLinear h
  have hb : ContDiff ℝ 3 b := ((perturb_base_temperate L).1.of_le (by simp)).add
    (H.background_reg.of_le (by change ((3:ℕ∞):ℕ∞ω)≤_; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 3≤M+10 by omega))))
  obtain ⟨hQ,hQb⟩ := param_covector_phase_jets H
  have hQc : ContDiff ℝ 3 Q := hQ.of_le (by change ((3:ℕ∞):ℕ∞ω)≤_; exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 3≤M+10 by omega)))
  have hQW (j : ℕ) (hj : j≤3) (z : Phase) : ‖iteratedFDeriv ℝ j Q z‖≤W := by
    have hCj := (le_abs_self (C j)).trans
      (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega : j<4)))
    exact (hQb j (by omega) z).trans (mul_le_mul (hCj.trans (by unfold R; linarith))
      (pow_le_pow_right₀ hm (by omega)) (by positivity) (by linarith))
  obtain ⟨p,hp,hpbd⟩ := partition_taylor_all H L
  have hsub : s⊆OpenParamBox a ell := Doubled_subset_open H.a_pos ell
  have hp' := (hp.of_le (show (3:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).mono hsub
  let Z := Partition L B h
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
  obtain ⟨hlogZ,hlogZb⟩ := relative_partition_log_N 3 s Z R₀ hu hp'.contDiffOn hZp hR₀ hrel
  intro z
  let f := fun η=>PerturbDatum L B h η (ψ η z)
  let G := fun η=>b (ψ η z)+Q (ψ η z) η
  have hG : ContDiffOn ℝ 3 G s := (hb.comp_contDiffOn (hψc z)).add
    ((hQc.comp_contDiffOn (hψc z)).clm_apply contDiff_id.contDiffOn)
  have he : EqOn (fun η=>Real.log (f η)) (fun η=>G η-Real.log (Z η)) s := by
    intro η hη
    unfold f PerturbDatum
    change Real.log (PerturbWeight L B h η (ψ η z)/Z η)=_
    rw [Real.log_div (show PerturbWeight L B h η (ψ η z)≠0 from Real.exp_ne_zero _) (hZp η hη).ne']
    unfold PerturbWeight G b Q
    simp [Real.log_exp,ParamLinear_apply]
  refine ⟨(hG.sub hlogZ).congr he,?_⟩
  intro j hj hj3 η hη
  have hgb (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
      ‖iteratedFDeriv ℝ i (fun y=>b y+Q y η) (ψ η z)‖≤A := by
    have he' : (fun y=>b y+Q y η)=PerturbPotential L B h η := by
      funext y; unfold b Q PerturbPotential; rw [ParamLinear_apply]
    rw [he']
    exact hAjet m ell a B h H η hη i hi hi3 _
  have hψW (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) :
      ‖iteratedFDerivWithin ℝ i (fun ξ=>ψ ξ z) s η‖≤W^i :=
    (hψb z i hi hi3 η hη).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by unfold R; linarith) (by positivity)) _)
  have hGb := anchored_param_comp hη hu (hψc z) hb hQc hW hA.le hψW hgb
    (fun i hi=>hQW i hi _) j hj hj3
  have hZb := (hlogZb j hj hj3 η hη).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRW _) (RelativeLogConstantN_pos 3).le)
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

end

section
open Set Finset
open scoped ContDiff

noncomputable def jointParamScale (m ell : ℕ) :
    (ParameterSpace ell×Phase)→L[ℝ] ParameterSpace ell :=
  ((m:ℝ)^9)⁻¹ • ContinuousLinearMap.fst ℝ (ParameterSpace ell) Phase

theorem perturb_joint_potential_jets (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h →
      ∀ p : ParameterSpace ell×Phase,jointParamScale m ell p∈ReserveBox a ell 0 →
      ∀ j : ℕ,1≤j→j≤4→
      ‖iteratedFDeriv ℝ j (fun y : ParameterSpace ell×Phase=>
        PerturbPotential L B h (jointParamScale m ell y) y.2) p‖≤K := by
  let C' := fun r=>3*C r
  obtain ⟨A,hA,hphase⟩ := perturb_potential_positive_jets M 4 C' L (by omega)
  let D := 1+∑ i∈range 5,|C i|
  have hD : 1≤D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  let K := 1+((Nat.factorial 4:ℝ)*(A+(5:ℝ)*2^4))*D^4
  have hK : 1≤K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,?_⟩
  intro m ell a B h H p hp j hj hj4
  let V := ParameterSpace ell×Phase
  let U := ParameterSpace ell
  let S : V→L[ℝ] U := jointParamScale m ell
  let Q := ParamLinear h
  let b := fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z
  let R := (ContinuousLinearMap.compL ℝ V U ℝ).flip S
  let Q' := R ∘ Q
  let ψ : V→L[ℝ] Phase := ContinuousLinearMap.snd ℝ U Phase
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hS : ‖S‖≤((m:ℝ)^9)⁻¹ := by
    unfold S jointParamScale
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((m:ℝ)^9)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  have hR : ‖R‖≤((m:ℝ)^9)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v=>?_
    change ‖v.comp S‖≤_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  obtain ⟨hQ,hQb⟩ := param_covector_phase_jets H
  have hQc : ContDiff ℝ 4 Q := hQ.of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega)))
  have hQ'c : ContDiff ℝ 4 Q' := R.contDiff.comp hQc
  have hb : ContDiff ℝ 4 b := ((perturb_base_temperate L).1.of_le (by simp)).add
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
  have H' : PerturbInput M m ell a C' B h' := perturb_input_scaled H 3 (by norm_num)
  have hη : ((3:ℝ)⁻¹ • η)∈doubledParameterBox a ell := by
    intro i
    have hη' := hp i
    change |(3:ℝ)⁻¹*η i|≤2*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    change |η i| < (6-(0:ℕ))*a at hη'
    norm_num at hη'
    linarith
  have hgeq : (fun z=>b z+Q' z p)=PerturbPotential L B h' ((3:ℝ)⁻¹ • η) := by
    funext z
    unfold b Q' R η h' PerturbPotential
    change -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+Q z (S p)=_
    rw [show Q z (S p)=∑ i,(S p) i*h i z from ParamLinear_apply _ _ _]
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
      simp only [Function.comp_apply,iteratedFDeriv_const_of_ne (by omega : r≠0),LinearIsometryEquiv.norm_map,Pi.zero_apply]
      change ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin r=>V) (V →L[ℝ] Phase))‖ ≤ D^(r+1)
      apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg (show (0:ℝ)≤D by linarith) (r+1))
      intro v
      simp
      positivity
  have Hmix := anchored_param_comp (s:=univ) (ψ:=fun y : V=>ψ y)
    (b:=b) (Q:=Q') (x:=p) (mem_univ _) uniqueDiffOn_univ hψc hb hQ'c hD hA.le hψb
    (fun i hi hi4=>by rw [hgeq]; exact hphase m ell a B h' H' _ hη i hi hi4 _)
    hQ'bd j hj hj4
  rw [iteratedFDerivWithin_univ] at Hmix
  have he : (fun y : V=>b (ψ y)+Q' (ψ y) y)=
      fun y : V=>PerturbPotential L B h (S y) y.2 := by
    funext y
    unfold b Q' R ψ PerturbPotential
    change -japaneseBracket y.2+Real.sin (L*(velocity y.2) 0)+B y.2+Q y.2 (S y)=_
    rw [show Q y.2 (S y)=∑ i,(S y) i*h i y.2 from ParamLinear_apply _ _ _]
  rw [he] at Hmix
  refine Hmix.trans ?_
  unfold K
  have hpow := pow_le_pow_right₀ hD hj4
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

end

section
open Set Finset MeasureTheory
open scoped ContDiff

theorem perturb_joint_log_jets (M : ℕ) (C : ℕ→ℝ) (L : ℝ) :
    ∃ K : ℝ,1≤K ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h →
      let S := jointParamScale m ell
      let U := S ⁻¹' ReserveBox a ell 0
      let f := fun p : ParameterSpace ell×Phase=>Real.log (PerturbDatum L B h (S p) p.2)
      ContDiffOn ℝ 4 f U ∧ ∀ j : ℕ,1≤j→j≤4→∀ p∈U,‖iteratedFDeriv ℝ j f p‖≤K := by
  obtain ⟨K₀,hK₀,hpot⟩ := perturb_joint_potential_jets M C L
  let C' := fun r=>3*C r
  let D := 1+3*|C 0|
  let K := K₀+RelativeLogConstantN 4*D^4
  have hD : 1≤D := le_add_of_nonneg_right (by positivity)
  have hKL := RelativeLogConstantN_pos 4
  have hK : 1≤K := hK₀.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨K,hK,?_⟩
  intro m ell a B h H
  dsimp only
  let V := ParameterSpace ell×Phase
  let S := jointParamScale m ell
  let U := S ⁻¹' ReserveBox a ell 0
  let R : V→L[ℝ] ParameterSpace ell := (3:ℝ)⁻¹ • S
  let h' := fun i z=>3*h i z
  let O := OpenParamBox a ell
  let Z := Partition L B h'
  let F := fun p : V=>PerturbPotential L B h (S p) p.2
  let T := fun x=>Real.log (Z x)
  let G := fun p=>F p-T (R p)
  let f := fun p : V=>Real.log (PerturbDatum L B h (S p) p.2)
  have hU : IsOpen U := (reserve_open a ell 0).preimage S.continuous
  have hO : IsOpen O := OpenParamBox_isOpen a ell
  have H' : PerturbInput M m ell a C' B h' := perturb_input_scaled H 3 (by norm_num)
  obtain ⟨q,hq,hrel⟩ := partition_taylor_all H' L
  have hZ := (hq.of_le (show (4:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).contDiffOn
  have hR₀ : 0≤C' 0*(m:ℝ)^3 := mul_nonneg (H'.const_nonneg 0) (by positivity)
  obtain ⟨hT,hTb⟩ := relative_partition_log_N 4 O Z (C' 0*(m:ℝ)^3)
    hO.uniqueDiffOn hZ (fun x hx=>(hrel x hx).1) hR₀
    (fun j hj hj4 x hx=>by
      rw [←(hq.of_le (show (4:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).eq_iteratedFDerivWithin_of_uniqueDiffOn
        (by exact_mod_cast hj4) hO.uniqueDiffOn hx]
      exact (hrel x hx).2 j)
  have hmap : MapsTo R U O := by
    intro p hp i
    change |(3:ℝ)⁻¹*(S p) i|<3*a
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3⁻¹)]
    have hpp := hp i
    change |(S p) i|<(6-(0:ℕ))*a at hpp
    norm_num at hpp
    linarith [H.a_pos]
  have hF : ContDiff ℝ 4 F := by
    unfold F PerturbPotential
    have hb : ContDiff ℝ 4 (fun z : Phase=>-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z) :=
      ((perturb_base_temperate L).1.of_le (by simp)).add
        (H.background_reg.of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega))))
    have hQ := (param_covector_phase_jets H).1.of_le
      (show (4:ℕ∞ω)≤((M+10:ℕ):ℕ∞) by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show 4≤M+10 by omega)))
    have hh : (fun p : V=>-japaneseBracket p.2+Real.sin (L*(velocity p.2) 0)+B p.2+
        ∑ i,(S p) i*h i p.2)=fun p=> (-japaneseBracket p.2+Real.sin (L*(velocity p.2) 0)+B p.2)+
        (ParamLinear h p.2) (S p) := by funext p; rw [ParamLinear_apply]
    rw [hh]
    exact (hb.comp contDiff_snd).add ((hQ.comp contDiff_snd).clm_apply S.contDiff)
  have hG : ContDiffOn ℝ 4 G U :=
    hF.contDiffOn.sub (hT.comp R.contDiff.contDiffOn hmap)
  have hE : EqOn f G U := by
    intro p hp
    have hqpos := (hrel (R p) (hmap hp)).1
    have heq := perturb_datum_scaled L B h 3 (by norm_num) (S p)
    have hew : PerturbWeight L B h' (R p) p.2=Real.exp (F p) := by
      unfold h' R F PerturbPotential PerturbWeight
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      change (3:ℝ)⁻¹*(S p) i*(3*h i p.2)=(S p) i*h i p.2
      ring
    unfold f G T
    rw [←congrFun heq p.2]
    change Real.log (PerturbWeight L B h' (R p) p.2/Z (R p))=_
    rw [hew,Real.log_div (Real.exp_ne_zero _) hqpos.ne',Real.log_exp]
  refine ⟨hG.congr hE,?_⟩
  intro j hj hj4 p hp
  have hm : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by linarith [H.m_ge])
  have hS : ‖S‖≤((m:ℝ)^9)⁻¹ := by
    unfold S jointParamScale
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
  have hTcomp : ‖iteratedFDeriv ℝ j (fun y=>T (R y)) p‖≤RelativeLogConstantN 4*D^4 := by
    have hpre : IsOpen (R ⁻¹' O) := hO.preimage R.continuous
    have hp' : p∈R ⁻¹' O := hmap hp
    change ‖iteratedFDeriv ℝ j (T ∘ R) p‖≤_
    rw [←iteratedFDerivWithin_of_isOpen j hpre hp']
    rw [R.iteratedFDerivWithin_comp_right hT hO.uniqueDiffOn hpre.uniqueDiffOn (hmap hp) (by exact_mod_cast hj4)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ (RelativeLogConstantN 4*(C' 0*(m:ℝ)^3)^j)*‖R‖^j :=
        mul_le_mul_of_nonneg_right (hTb j hj hj4 _ (hmap hp)) (by positivity)
      _ = RelativeLogConstantN 4*((C' 0*(m:ℝ)^3)*‖R‖)^j := by rw [mul_pow]; ring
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

end

end RieszChaos.ProofsB.VarSupPicard
