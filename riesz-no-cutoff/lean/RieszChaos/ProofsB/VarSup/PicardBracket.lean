module

public import RieszChaos.ProofsB.VarSup.PicardReserve
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Derivatives of the phase bracket and linear potential

Adapted from the InfoData estimates for PerturbBumpCovector, PerturbAnchoredParam, PerturbBracketJets, PerturbPotentialJets.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set Finset
open scoped ContDiff

theorem param_covector_phase_jets {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (ParamLinear h) ∧
      ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r (ParamLinear h) z‖≤C r*(m:ℝ)^(3+r) := by
  unfold ParamLinear
  have hproj (i : Fin ell) : ‖EuclideanSpace.proj (𝕜:=ℝ) i‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    change |v i|≤1*‖v‖
    simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v i
  have hc (i : Fin ell) : ContDiff ℝ ((M+10:ℕ):ℕ∞)
      (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) :=
    (H.bump_reg i).smul contDiff_const
  refine ⟨ContDiff.sum fun i _=>hc i,?_⟩
  intro r hr z
  have hc' (i : Fin ell) : ContDiffAt ℝ r (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) z :=
    ((hc i).of_le (by exact_mod_cast hr)).contDiffAt
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z :=
    ((H.bump_reg i).of_le (by exact_mod_cast hr)).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>hc' i)]
  calc
    _ ≤ ∑ i,‖iteratedFDeriv ℝ r (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) z‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>by
      rw [iteratedFDeriv_smul_const_apply (hh i)]
      exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
          exact hproj i)))
    _ ≤ _ := H.bumps_bound r hr z

end

section
open Set Finset
open scoped ContDiff

theorem anchored_param_comp {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set V} {ψ : V→E} {b : E→ℝ} {Q : E→V→L[ℝ] ℝ}
    {n : ℕ} {x : V} (hx : x∈s) (hu : UniqueDiffOn ℝ s)
    (hψ : ContDiffOn ℝ n ψ s) (hb : ContDiff ℝ n b) (hQ : ContDiff ℝ n Q)
    {D A : ℝ} (hD : 1≤D) (hA : 0≤A)
    (hψb : ∀ j : ℕ,1≤j→j≤n→‖iteratedFDerivWithin ℝ j ψ s x‖≤D^j)
    (hgb : ∀ j : ℕ,1≤j→j≤n→‖iteratedFDeriv ℝ j (fun y=>b y+Q y x) (ψ x)‖≤A)
    (hQb : ∀ j≤n,‖iteratedFDeriv ℝ j Q (ψ x)‖≤D) :
    ∀ j : ℕ,1≤j→j≤n→
      ‖iteratedFDerivWithin ℝ j (fun ξ=>b (ψ ξ)+Q (ψ ξ) ξ) s x‖≤
        ((n.factorial:ℝ)*(A+(n+1:ℕ)*2^n))*D^j := by
  intro j hj hjn
  let g := fun y=>b y+Q y x
  let G := fun y=>g y-g (ψ x)
  let P := fun ξ=>Q (ψ ξ)
  let q := fun ξ : V=>ξ-x
  have hg : ContDiff ℝ n g := hb.add (hQ.clm_apply contDiff_const)
  have hG : ContDiff ℝ n G := hg.sub contDiff_const
  have hP : ContDiffOn ℝ n P s := hQ.comp_contDiffOn hψ
  have hq : ContDiff ℝ n q := contDiff_id.sub contDiff_const
  have hfact (i : ℕ) (hi : i≤n) : (i.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hi
  have hC (i : ℕ) (hi : i≤j) : ‖iteratedFDerivWithin ℝ i G univ (ψ x)‖≤A := by
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simpa [G,norm_iteratedFDerivWithin_zero] using hA
    · unfold G
      rw [iteratedFDerivWithin_sub_const_apply hi0 uniqueDiffOn_univ (Set.mem_univ _),iteratedFDerivWithin_univ]
      exact hgb i hi0 (hi.trans hjn)
  have hgcomp := norm_iteratedFDerivWithin_comp_le hG.contDiffOn hψ (by exact_mod_cast hjn)
    uniqueDiffOn_univ hu (mapsTo_univ _ _) hx hC (fun i hi1 hi=>hψb i hi1 (hi.trans hjn))
  have heG : g ∘ ψ = fun ξ=>(G ∘ ψ) ξ+g (ψ x) := by
    funext ξ; simp [G]
  have hgb' : ‖iteratedFDerivWithin ℝ j (g ∘ ψ) s x‖≤(n.factorial:ℝ)*A*D^j := by
    rw [heG,iteratedFDerivWithin_add_const_apply hj hu hx]
    exact hgcomp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfact j hjn) hA) (by positivity))
  have hPb (i : ℕ) (hi : i≤j) :
      ‖iteratedFDerivWithin ℝ i P s x‖≤(n.factorial:ℝ)*D*D^i := by
    have hc := norm_iteratedFDerivWithin_comp_le hQ.contDiffOn hψ (n:=i) (by exact_mod_cast hi.trans hjn)
      uniqueDiffOn_univ hu (mapsTo_univ _ _) hx
      (C:=D) (D:=D) (fun k hk=>by rw [iteratedFDerivWithin_univ]; exact hQb k (hk.trans (hi.trans hjn)))
      (fun k hk1 hk=>hψb k hk1 (hk.trans (hi.trans hjn)))
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfact i (hi.trans hjn)) (by linarith)) (by positivity))
  have hq0 : iteratedFDerivWithin ℝ 0 q s x=0 := by ext m; simp [q,iteratedFDerivWithin_zero_apply]
  have hq1 : ‖iteratedFDerivWithin ℝ 1 q s x‖≤1 := by
    rw [norm_iteratedFDerivWithin_one q (hu x hx)]
    have hq' := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const x
    rw [show fderivWithin ℝ q s x=_ from hq'.hasFDerivWithinAt.fderivWithin (hu x hx)]
    exact ContinuousLinearMap.norm_id_le
  have hqz (k : ℕ) (hk : 2≤k) (hkn : k≤n) :
      iteratedFDerivWithin ℝ k q s x=0 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hq.of_le (by exact_mod_cast hkn)).contDiffAt hx]
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have hqd : fderiv ℝ q=fun _=>ContinuousLinearMap.id ℝ V :=
      funext fun y=>((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x).fderiv
    rw [ha,iteratedFDeriv_succ_eq_comp_right,hqd]
    simp [iteratedFDeriv_const_of_ne (by omega : a≠0)]
  have hterm : ‖iteratedFDerivWithin ℝ j (fun ξ=>P ξ (q ξ)) s x‖≤
      (n.factorial:ℝ)*((n+1:ℕ)*2^n)*D^j := by
    refine (norm_iteratedFDerivWithin_clm_apply hP hq.contDiffOn hu hx (by exact_mod_cast hjn)).trans ?_
    calc
      _ ≤ ∑ i ∈ range (j+1), (n.factorial:ℝ)*2^n*D^j := by
        apply sum_le_sum
        intro i hi
        have hij : i≤j := by simpa using mem_range.mp hi
        have hchoose : (j.choose i:ℝ)≤2^n := by exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by omega : 0<2) hjn)
        by_cases h0 : j-i=0
        · rw [h0,hq0,norm_zero,mul_zero]
          positivity
        by_cases h1 : j-i=1
        · rw [h1]
          calc
            _ ≤ (j.choose i:ℝ)*((n.factorial:ℝ)*D*D^i)*1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hPb i hij) (by positivity)) hq1 (norm_nonneg _) (by positivity)
            _ ≤ 2^n*((n.factorial:ℝ)*D*D^i)*1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by norm_num)
            _ = _ := by
              rw [show j=i+1 by omega,pow_succ]
              ring
        · rw [hqz (j-i) (by omega) (by omega),norm_zero,mul_zero]; positivity
      _ = (j+1:ℕ)*(n.factorial:ℝ)*2^n*D^j := by simp; ring
      _ ≤ _ := by
        have hh : (j+1:ℝ)≤n+1 := by exact_mod_cast (show j+1≤n+1 by omega)
        calc
          _ = (j+1:ℝ)*((n.factorial:ℝ)*2^n*D^j) := by push_cast; ring
          _ ≤ (n+1:ℝ)*((n.factorial:ℝ)*2^n*D^j) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by push_cast; ring
  have he : (fun ξ=>b (ψ ξ)+Q (ψ ξ) ξ)=fun ξ=>(g ∘ ψ) ξ+P ξ (q ξ) := by
    funext ξ
    unfold g P q
    simp [map_sub]
  rw [he,fun_iteratedFDerivWithin_add_apply ((hg.comp_contDiffOn hψ).of_le (by exact_mod_cast hjn) x hx)
    ((hP.clm_apply hq.contDiffOn).of_le (by exact_mod_cast hjn) x hx) hu hx]
  exact (norm_add_le _ _).trans ((add_le_add hgb' hterm).trans_eq (by ring))

end

section
open Set Finset
open scoped ContDiff RealInnerProductSpace

theorem euclidean_bracket_jets {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : ℕ) :
    ∃ A : ℝ,0<A ∧ ∀ j : ℕ,1≤j→j≤n→∀ x : V,
      ‖iteratedFDeriv ℝ j (fun z : V=>Real.sqrt (1+‖z‖^2)) x‖≤A := by
  let B := 1+∑ j∈range (n+1),‖iteratedFDerivWithin ℝ j Real.sqrt (Ioi 0) 1‖
  let A := (n.factorial:ℝ)*B*2^n
  have hB : 0<B := by unfold B; positivity
  have hnfac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨A,by unfold A; positivity,?_⟩
  intro j hj hjn x
  let q := fun z : V=>1+‖z‖^2
  let J := Real.sqrt (q x)
  have hJ : 1≤J := (Real.le_sqrt (by norm_num) (by unfold q; positivity)).2 (by unfold q; nlinarith [sq_nonneg ‖x‖])
  have hJ0 : 0<J := zero_lt_one.trans_le hJ
  have hJ2 : J^2=q x := Real.sq_sqrt (by unfold q; positivity)
  have hxJ : ‖x‖≤J := (Real.le_sqrt (norm_nonneg _) (by unfold q; positivity)).2 (by unfold q; nlinarith [sq_nonneg ‖x‖])
  have hq : ContDiff ℝ (⊤:ℕ∞) q := contDiff_const.add (contDiff_norm_sq ℝ)
  let L : V→L[ℝ] (V→L[ℝ] ℝ) := 2 • innerSL ℝ
  have hL : ‖L‖≤2 := by
    unfold L
    exact (norm_nsmul_le (n:=2) (a:=(innerSL ℝ : V→L[ℝ] V→L[ℝ] ℝ))).trans
      (by simpa using mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ (E:=V)) (show (0:ℝ)≤2 by norm_num))
  have hqd : fderiv ℝ q=L := by
    funext y
    exact (((hasFDerivAt_id (𝕜:=ℝ) y).norm_sq).const_add 1).fderiv
  have hq1 : ‖iteratedFDeriv ℝ 1 q x‖≤2*J := by
    rw [norm_iteratedFDeriv_one,hqd]
    exact (L.le_opNorm x).trans (mul_le_mul hL hxJ (norm_nonneg _) (by norm_num))
  have hq2 : ‖iteratedFDeriv ℝ 2 q x‖≤2 := by
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,hqd,L.fderiv]
    exact hL
  have hqz (i : ℕ) (hi : 3 ≤ i) : iteratedFDeriv ℝ i q x=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    apply norm_eq_zero.mp
    rw [hk,←norm_iteratedFDeriv_fderiv,hqd]
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [ha,←norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ L=fun _=>L := funext fun _=>L.fderiv
    rw [he,iteratedFDeriv_const_of_ne (by omega : a≠0)]
    simp
  let F : V→ℝ := (J^2)⁻¹ • q
  have hF : ContDiff ℝ n F := (hq.of_le (show (n:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).const_smul ((J^2)⁻¹)
  have hFx : F x=1 := by
    change (J^2)⁻¹*q x=1
    rw [←hJ2,inv_mul_cancel₀ (pow_ne_zero _ hJ0.ne')]
  have hFp (y : V) : 0<F y := by
    change 0<(J^2)⁻¹*q y
    exact mul_pos (inv_pos.mpr (pow_pos hJ0 _)) (by unfold q; positivity)
  have hFb (i : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) : ‖iteratedFDeriv ℝ i F x‖≤(2/J)^i := by
    unfold F
    rw [iteratedFDeriv_const_smul_apply ((hq.of_le (show (i:ℕ∞ω)≤↑(⊤:ℕ∞) by simp)).contDiffAt),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hJ0 _))]
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact (mul_le_mul_of_nonneg_left hq1 (by positivity)).trans_eq (by field_simp)
    · by_cases h : i=2
      · subst i
        refine (mul_le_mul_of_nonneg_left hq2 (by positivity)).trans ?_
        rw [show (2/J)^2=4*(J^2)⁻¹ by field_simp; norm_num]
        nlinarith [inv_pos.mpr (pow_pos hJ0 2)]
      · rw [hqz i (by omega),norm_zero,mul_zero]; positivity
  have hs : ContDiffOn ℝ n Real.sqrt (Ioi 0) := contDiffOn_id.sqrt (fun y hy=>ne_of_gt hy)
  have hC (i : ℕ) (hi : i≤j) : ‖iteratedFDerivWithin ℝ i Real.sqrt (Ioi 0) (F x)‖≤B := by
    rw [hFx]
    have h := single_le_sum (f:=fun j=>‖iteratedFDerivWithin ℝ j Real.sqrt (Ioi 0) 1‖)
      (fun _ _=>norm_nonneg _) (mem_range.mpr (by omega : i<n+1))
    unfold B
    linarith
  have hcomp := norm_iteratedFDeriv_comp_le' (t:=Ioi 0)
    (by rintro y ⟨z,rfl⟩; exact hFp z) isOpen_Ioi.uniqueDiffOn hs hF (by exact_mod_cast hjn) x hC hFb
  have he : (fun z : V=>Real.sqrt (1+‖z‖^2))=J • (Real.sqrt ∘ F) := by
    funext z
    change Real.sqrt (q z)=J*Real.sqrt ((J^2)⁻¹*q z)
    rw [Real.sqrt_mul (by positivity),Real.sqrt_inv,Real.sqrt_sq hJ0.le]
    field_simp
  rw [he]
  have hc : ContDiffAt ℝ j (Real.sqrt ∘ F) x :=
    ((hs (F x) (hFp x)).contDiffAt (isOpen_Ioi.mem_nhds (hFp x))).comp x hF.contDiffAt
      |>.of_le (by exact_mod_cast hjn)
  rw [iteratedFDeriv_const_smul_apply hc,norm_smul,Real.norm_eq_abs,abs_of_pos hJ0]
  refine (mul_le_mul_of_nonneg_left hcomp hJ0.le).trans ?_
  have hfac : (j.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hjn
  have hpow : (2:ℝ)^j≤2^n := pow_le_pow_right₀ (by norm_num) hjn
  have hJp : J≤J^j := le_self_pow₀ hJ (by omega)
  calc
    _ = (j.factorial:ℝ)*B*2^j*(J/J^j) := by rw [div_pow]; ring
    _ ≤ (j.factorial:ℝ)*B*2^j*1 := by
      exact mul_le_mul_of_nonneg_left ((div_le_one (pow_pos hJ0 j)).mpr hJp) (by positivity)
    _ ≤ A := by unfold A; rw [mul_one]; gcongr

theorem bracket_positive_jets (n : ℕ) :
    ∃ A : ℝ,0<A ∧ ∀ j : ℕ,1≤j→j≤n→∀ z : Phase,
      ‖iteratedFDeriv ℝ j japaneseBracket z‖≤A := by
  obtain ⟨A,hA,hb⟩ := euclidean_bracket_jets (V:=WNormE) n
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ Pos Pos).symm
  let R := max 1 ‖e.toContinuousLinearMap‖
  have hR : 1≤R := le_max_left _ _
  refine ⟨A*R^n,by positivity,?_⟩
  intro j hj hjn z
  let q := fun x : WNormE=>Real.sqrt (1+‖x‖^2)
  have he : japaneseBracket = q ∘ e.toContinuousLinearMap := by
    funext z
    change Real.sqrt (1+phaseNormSq z)=Real.sqrt (1+‖e z‖^2)
    rw [←phaseNormSq_ofLp (e z)]
    rfl
  rw [he]
  have hq : ContDiff ℝ j q := (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x=>by positivity)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hq z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_mul (hb j hj hjn _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j) (by positivity) hA.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hjn) hA.le)

end

section
open Set Finset
open scoped ContDiff

theorem trig_iterated_bound (n : ℕ) :
    (∀ x,‖iteratedFDeriv ℝ n Real.sin x‖≤1) ∧
    (∀ x,‖iteratedFDeriv ℝ n Real.cos x‖≤1) := by
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  induction n with
  | zero => exact ⟨fun x=>by simpa using Real.abs_sin_le_one x,fun x=>by simpa using Real.abs_cos_le_one x⟩
  | succ n ih =>
    refine ⟨fun x=>?_,fun x=>?_⟩
    · rw [iteratedDeriv_succ',Real.deriv_sin]
      exact ih.2 x
    · rw [iteratedDeriv_succ',show deriv Real.cos = -Real.sin from Real.deriv_cos',iteratedDeriv_neg,abs_neg]
      exact ih.1 x

theorem perturb_potential_positive_jets (M n : ℕ) (C : ℕ→ℝ) (L : ℝ)
    (hn : n ≤ M+10) :
    ∃ A : ℝ,0<A ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ r : ℕ, 1 ≤ r → r ≤ n →∀ z,‖iteratedFDeriv ℝ r (PerturbPotential L B h η) z‖≤A := by
  obtain ⟨J,hJ,hjb⟩ := bracket_positive_jets n
  let Q : Phase→L[ℝ] ℝ := L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  let D := max 1 ‖Q‖
  let S := ∑ j∈range (n+1),|C j|
  let A := J+D^n+3*S
  have hD : 1≤D := le_max_left _ _
  have hS : 0≤S := sum_nonneg fun _ _=>abs_nonneg _
  refine ⟨A,by unfold A; positivity,?_⟩
  intro m ell a B h H η hη r hr hrn z
  have hrM := hrn.trans hn
  have hsin : ‖iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z‖≤D^n := by
    change ‖iteratedFDeriv ℝ r (Real.sin ∘ Q) z‖≤D^n
    have hsinC : ContDiff ℝ r Real.sin := Real.contDiff_sin
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right Q hsinC z le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [prod_const,card_univ,Fintype.card_fin]
    exact (mul_le_mul ((trig_iterated_bound r).1 _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) r)
      (by positivity) (by norm_num)).trans (by rw [one_mul]; exact pow_le_pow_right₀ hD hrn)
  have hCr : C r≤S := (le_abs_self _).trans
    (single_le_sum (f:=fun i=>|C i|) (fun i _=>abs_nonneg _) (mem_range.mpr (by omega)))
  have hB : ContDiffAt ℝ r B z := (H.background_reg.of_le (by exact_mod_cast hrM)).contDiffAt
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z :=
    ((H.bump_reg i).of_le (by exact_mod_cast hrM)).contDiffAt
  have hS' : ContDiffAt ℝ r (fun z : Phase=>∑ i,η i*h i z) z :=
    (ContDiff.sum (fun i _=>(contDiff_const.mul (H.bump_reg i)))) |>.of_le (by exact_mod_cast hrM) |>.contDiffAt
  have hsb : ‖iteratedFDeriv ℝ r (fun z : Phase=>∑ i,η i*h i z) z‖≤2*C r := by
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i))]
    calc
      _ ≤ ∑ i,‖iteratedFDeriv ℝ r (fun z=>η i*h i z) z‖ := norm_sum_le _ _
      _ = ∑ i,|η i| * ‖iteratedFDeriv ℝ r (h i) z‖ := by
        apply sum_congr rfl
        intro i _
        rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
          iteratedFDeriv_const_smul_apply' (hh i),norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖iteratedFDeriv ℝ r (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C r*(m:ℝ)^(3+r)) :=
        mul_le_mul_of_nonneg_left (H.bumps_bound r hrM z) (by linarith [H.a_pos])
      _ = 2*C r*(a*(m:ℝ)^(3+r)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg r))
        (perturb_amplitude H r hrM)
  have hjc : ContDiffAt ℝ r japaneseBracket z := (jb_smooth.of_le (by simp)).contDiffAt
  have hsc : ContDiffAt ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z :=
    (Real.contDiff_sin.comp Q.contDiff).contDiffAt
  unfold PerturbPotential
  rw [fun_iteratedFDeriv_add_apply ((hjc.neg.add hsc).add hB) hS',
    fun_iteratedFDeriv_add_apply (hjc.neg.add hsc) hB,
    fun_iteratedFDeriv_add_apply hjc.neg hsc]
  change ‖iteratedFDeriv ℝ r (-japaneseBracket) z+_+_+_‖≤A
  rw [iteratedFDeriv_neg_apply]
  have h1 := norm_add_le (-iteratedFDeriv ℝ r japaneseBracket z)
    (iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z)
  rw [norm_neg] at h1
  have h2 := norm_add_le (-iteratedFDeriv ℝ r japaneseBracket z+
    iteratedFDeriv ℝ r (fun z : Phase=>Real.sin (L*(velocity z) 0)) z) (iteratedFDeriv ℝ r B z)
  exact (norm_add_le _ _).trans (by unfold A; linarith [hjb r hr hrn z,h1,h2,hsin,H.background_bound r hrM z,hsb])

end

end RieszChaos.ProofsB.VarSupPicard
