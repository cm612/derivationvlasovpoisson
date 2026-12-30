module

public import RieszChaos.ProofsB.VarSup.PicardInitial

/-! # A bounded Lipschitz velocity score via the inverse flow

Adapted from the InfoData estimates for PerturbBracketHessian, PerturbLogHessian, PerturbScoreLipschitz, VariantScoreBound.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

structure BoundedLipschitzOn (T : ℝ) (g : ℝ → Phase → Pos) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T, ∀ z : Phase, ‖g t z‖ ≤ C
  lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc 0 T, ∀ z w, ‖g t z - g t w‖ ≤ L * phaseDist z w


section
open Set
open scoped RealInnerProductSpace ContDiff

noncomputable def BracketCovector (z : Phase) : Phase→L[ℝ] ℝ :=
  (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos) +
  (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos)

theorem BracketCovector_sub (z w : Phase) :
    BracketCovector z-BracketCovector w=BracketCovector (z-w) := by
  apply ContinuousLinearMap.ext
  intro x
  simp [BracketCovector]
  ring

theorem BracketCovector_norm (z : Phase) : ‖BracketCovector z‖≤2*‖z‖ := by
  have h1 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ z.1) (ContinuousLinearMap.fst ℝ Pos Pos)
  have h2 := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ z.2) (ContinuousLinearMap.snd ℝ Pos Pos)
  rw [innerSL_apply_norm] at h1 h2
  have h1' := h1.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos))
  have h2' := h2.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ Pos Pos))
  unfold BracketCovector
  have h := norm_add_le ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))
    ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))
  rw [Prod.norm_def]
  linarith [le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]

theorem jb_fderiv_formula (z : Phase) :
    fderiv ℝ japaneseBracket z=(japaneseBracket z)⁻¹ • BracketCovector z := by
  let P := ContinuousLinearMap.fst ℝ Pos Pos
  let Q := ContinuousLinearMap.snd ℝ Pos Pos
  have h₁ := (P.hasFDerivAt (x:=z)).norm_sq
  have h₂ := (Q.hasFDerivAt (x:=z)).norm_sq
  let D := (2 • innerSL ℝ z.1).comp P+(2 • innerSL ℝ z.2).comp Q
  have hD : HasFDerivAt (fun w : Phase=>1+phaseNormSq w) D z := by
    unfold phaseNormSq D
    exact (h₁.add h₂).const_add 1
  have h0 : 1+phaseNormSq z≠0 := ne_of_gt (by linarith [phaseNormSq_nonneg z])
  have h := hD.sqrt h0
  change fderiv ℝ (fun w=>Real.sqrt (1+phaseNormSq w)) z=_
  rw [h.fderiv]
  change (1/(2*japaneseBracket z)) • D = _
  apply ContinuousLinearMap.ext
  intro x
  simp [D,P,Q,BracketCovector]
  field_simp [(japaneseBracket_pos z).ne']

theorem jb_fderiv_lipschitz (z w : Phase) :
    ‖fderiv ℝ japaneseBracket z-fderiv ℝ japaneseBracket w‖≤6*‖z-w‖ := by
  let J := japaneseBracket
  have hz : 1≤J z := (le_max_left _ _).trans (jb_norm_comparison z).1
  have hw : 1≤J w := (le_max_left _ _).trans (jb_norm_comparison w).1
  have hzpos := japaneseBracket_pos z
  have hwpos := japaneseBracket_pos w
  have hJ : |J z-J w|≤2*‖z-w‖ := by
    rw [←Real.norm_eq_abs]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>jb_smooth.differentiable (by simp) x)
      (fun x _=>jb_fderiv_bound x) (mem_univ _) (mem_univ _)
  have hv : ‖BracketCovector w‖≤2*J w := (BracketCovector_norm w).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (jb_norm_comparison w).1) (by norm_num))
  rw [jb_fderiv_formula,jb_fderiv_formula]
  change ‖(J z)⁻¹ • BracketCovector z-(J w)⁻¹ • BracketCovector w‖≤_
  have he : (J z)⁻¹ • BracketCovector z-(J w)⁻¹ • BracketCovector w =
      (J z)⁻¹ • (BracketCovector z-BracketCovector w)+
        ((J z)⁻¹-(J w)⁻¹) • BracketCovector w := by
    apply ContinuousLinearMap.ext
    intro x
    simp
    ring
  rw [he,BracketCovector_sub]
  have h₁ : ‖(J z)⁻¹ • BracketCovector (z-w)‖≤2*‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzpos)]
    exact (mul_le_mul_of_nonneg_left (BracketCovector_norm _) (inv_nonneg.mpr hzpos.le)).trans
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hz))
  have he' : |(J z)⁻¹-(J w)⁻¹|=|J z-J w|/(J z*J w) := by
    rw [show (J z)⁻¹-(J w)⁻¹=(J w-J z)/(J z*J w) by field_simp [hzpos.ne',hwpos.ne'],
      abs_div,abs_sub_comm (J w),abs_of_pos (mul_pos hzpos hwpos)]
  have h₂ : ‖((J z)⁻¹-(J w)⁻¹) • BracketCovector w‖≤4*‖z-w‖ := by
    rw [norm_smul,Real.norm_eq_abs,he']
    calc
      _ ≤ (|J z-J w|/(J z*J w))*(2*J w) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 2*|J z-J w|/J z := by field_simp [hzpos.ne',hwpos.ne']
      _ ≤ 2*|J z-J w| := div_le_self (by positivity) hz
      _ ≤ _ := by linarith
  exact (norm_add_le _ _).trans (by linarith)

end

section
open Set Finset
open scoped ContDiff

theorem sin_linear_hessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V→L[ℝ] ℝ) (z : V) :
    ‖iteratedFDeriv ℝ 2 (fun w=>Real.sin (Q w)) z‖≤‖Q‖^2 := by
  have hd : fderiv ℝ (fun w=>Real.sin (Q w)) = fun w=>Real.cos (Q w) • Q :=
    funext fun w=>(Q.hasFDerivAt (x:=w)).sin.fderiv
  rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,hd]
  rw [((Q.hasFDerivAt (x:=z)).cos.smul_const Q).fderiv]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  calc
    _ ≤ 1*‖Q‖*‖Q‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem perturb_log_gradient_lipschitz {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (L : ℝ) :
    ∀ z w,
      ‖fderiv ℝ (fun x=>Real.log (PerturbDatum L B h η x)) z-
        fderiv ℝ (fun x=>Real.log (PerturbDatum L B h η x)) w‖≤
      (6+L^2+3*C 2)*‖z-w‖ := by
  let Q : Phase→L[ℝ] ℝ := L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp
    (ContinuousLinearMap.snd ℝ Pos Pos)
  have hQ : ‖Q‖≤|L| := by
    unfold Q
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hp : ‖EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)‖≤1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
      change |v 0|≤1*‖v‖
      simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v (0:Fin 3)
    exact (mul_le_mul hp (ContinuousLinearMap.norm_snd_le ℝ Pos Pos) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  let S := fun z : Phase=>∑ i,η i*h i z
  let U := fun z : Phase=>Real.sin (Q z)+B z+S z
  have htwo : (2:ℕ∞) ≤ ((M+10:ℕ):ℕ∞) := by exact_mod_cast (show 2≤M+10 by omega)
  have htwo' : (2:ℕ∞ω) ≤ ((M+10:ℕ):ℕ∞) := WithTop.coe_le_coe.mpr htwo
  have hB : ContDiff ℝ 2 B := H.background_reg.of_le htwo'
  have hh (i : Fin ell) : ContDiff ℝ 2 (h i) :=
    (H.bump_reg i).of_le htwo'
  have hS : ContDiff ℝ 2 S := ContDiff.sum (fun i _=>contDiff_const.mul (hh i))
  have hsin : ContDiff ℝ 2 (fun z=>Real.sin (Q z)) := Q.contDiff.sin
  have hU : ContDiff ℝ 2 U := (hsin.add hB).add hS
  have hSbd (z : Phase) : ‖iteratedFDeriv ℝ 2 S z‖≤2*C 2 := by
    unfold S
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i).contDiffAt)]
    calc
      _ ≤ ∑ i,‖iteratedFDeriv ℝ 2 (fun z=>η i*h i z) z‖ := norm_sum_le _ _
      _ = ∑ i,|η i| *‖iteratedFDeriv ℝ 2 (h i) z‖ := by
        apply sum_congr rfl
        intro i _
        rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
          iteratedFDeriv_const_smul_apply' (hh i).contDiffAt,norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ 2 (h i) z‖ := sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖iteratedFDeriv ℝ 2 (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C 2*(m:ℝ)^(3+2)) :=
        mul_le_mul_of_nonneg_left (H.bumps_bound 2 (by omega) z) (by linarith [H.a_pos])
      _ = 2*C 2*(a*(m:ℝ)^(3+2)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 2))
        (perturb_amplitude H 2 (by omega))
  have hUbd (z : Phase) : ‖iteratedFDeriv ℝ 2 U z‖≤L^2+3*C 2 := by
    unfold U
    rw [fun_iteratedFDeriv_add_apply (hsin.add hB).contDiffAt hS.contDiffAt,
      fun_iteratedFDeriv_add_apply hsin.contDiffAt hB.contDiffAt]
    have hSin := (sin_linear_hessian Q z).trans (pow_le_pow_left₀ (norm_nonneg _) hQ 2)
    rw [sq_abs] at hSin
    have hsum := norm_add_le (iteratedFDeriv ℝ 2 (fun z=>Real.sin (Q z)) z) (iteratedFDeriv ℝ 2 B z)
    exact (norm_add_le _ _).trans (by linarith [hsum,H.background_bound 2 (by omega) z,hSbd z])
  have hUL (z w : Phase) : ‖fderiv ℝ U z-fderiv ℝ U w‖≤(L^2+3*C 2)*‖z-w‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(hU.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hUbd x)
      (mem_univ _) (mem_univ _)
  have hlog : (fun z=>Real.log (PerturbDatum L B h η z))=
      fun z=>U z-japaneseBracket z-Real.log (∫ y,PerturbWeight L B h η y) := by
    funext z
    have hp := (perturb_initial_mass H η hη L).2.1 z
    unfold PerturbDatum at hp ⊢
    have hZ := (div_pos_iff.mp hp).resolve_right (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
    rw [Real.log_div (show PerturbWeight L B h η z ≠ 0 from Real.exp_ne_zero _) hZ.ne']
    unfold PerturbWeight U S Q
    rw [Real.log_exp]
    change -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+_ - _=
      Real.sin (L*(velocity z) 0)+B z+_ - japaneseBracket z-_
    ring
  have hd (z : Phase) : fderiv ℝ (fun x=>Real.log (PerturbDatum L B h η x)) z =
      fderiv ℝ U z-fderiv ℝ japaneseBracket z := by
    rw [hlog]
    exact ((hU.differentiable (by norm_num) z).hasFDerivAt.sub
      (jb_smooth.differentiable (by simp) z).hasFDerivAt |>.sub_const _).fderiv
  intro z w
  rw [hd,hd,show (fderiv ℝ U z-fderiv ℝ japaneseBracket z)-
    (fderiv ℝ U w-fderiv ℝ japaneseBracket w)=
    (fderiv ℝ U z-fderiv ℝ U w)-(fderiv ℝ japaneseBracket z-fderiv ℝ japaneseBracket w) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hUL z w,jb_fderiv_lipschitz z w])

end

section
open Set CoulombCutoff
open scoped ContDiff RealInnerProductSpace

theorem transported_score_lipschitz {T : ℝ} {g : Phase→ℝ}
    {f : ℝ→Phase→ℝ} {ψ : ℝ→Phase→Phase}
    (hg : Differentiable ℝ g)
    (hpos0 : ∀ z,0<g z)
    (htrans : ∀ t∈Icc (0:ℝ) T,∀ z,f t z=g (ψ t z))
    {B A D : ℝ} (hB : 0≤B) (hA : 0≤A) (hD : 0≤D)
    (hgb : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖≤B)
    (hgLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖≤A*‖z-w‖)
    (hψ : ∀ t∈Icc (0:ℝ) T,ContDiff ℝ 2 (ψ t))
    (hψb : ∀ t∈Icc (0:ℝ) T,∀ z,
      ‖fderiv ℝ (ψ t) z‖≤D ∧ ‖iteratedFDeriv ℝ 2 (ψ t) z‖≤D) :
    ∀ t∈Icc (0:ℝ) T,∀ z w,
      ‖velocityScore f t z-velocityScore f t w‖≤(A*D^2+B*D)*phaseDist z w := by
  intro t ht z w
  let u := fun z=>Real.log (g z)
  let J := fderiv ℝ (ψ t)
  have hu : Differentiable ℝ u := hg.log (fun z=>(hpos0 z).ne')
  have hψd : Differentiable ℝ (ψ t) := (hψ t ht).differentiable (by norm_num)
  have hψLip : ‖ψ t z-ψ t w‖≤D*‖z-w‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>hψd x) (fun x _=>(hψb t ht x).1) (mem_univ _) (mem_univ _)
  have hJL : ‖J z-J w‖≤D*‖z-w‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>((hψ t ht).fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x)
    (fun x _=>by unfold J; rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (hψb t ht x).2)
    (mem_univ _) (mem_univ _)
  have huEq : (fun v=>Real.log (f t v)) = u ∘ ψ t := by
    funext v
    rw [htrans t ht v]; rfl
  have hD' (v : Phase) : HasFDerivAt (fun q=>Real.log (f t q))
      ((fderiv ℝ u (ψ t v)).comp (J v)) v := by
    rw [huEq]
    exact (hu (ψ t v)).hasFDerivAt.comp v (hψd v).hasFDerivAt
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  have hdual (v : Phase) : innerSL ℝ (velocityScore f t v)=
      ((fderiv ℝ u (ψ t v)).comp (J v)).comp I :=
    velocity_score_dual (by rw [htrans t ht v]; exact hpos0 _) (hD' v)
  have he : innerSL ℝ (velocityScore f t z-velocityScore f t w) =
      (((fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z))+
        (fderiv ℝ u (ψ t w)).comp (J z-J w)).comp I := by
    rw [map_sub,hdual z,hdual w]
    ext v
    simp [ContinuousLinearMap.comp_apply]
  have hdiff : ‖fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)‖≤A*(D*‖z-w‖) :=
    (hgLip _ _).trans (mul_le_mul_of_nonneg_left hψLip hA)
  have hfirst : ‖(fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z)‖ ≤
      (A*D^2)*‖z-w‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hdiff (hψb t ht z).1 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hsecond : ‖(fderiv ℝ u (ψ t w)).comp (J z-J w)‖≤(B*D)*‖z-w‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hgb _) hJL (norm_nonneg _) hB).trans_eq (by ring))
  have hnorm : ‖((fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z))+
        (fderiv ℝ u (ψ t w)).comp (J z-J w)‖≤(A*D^2+B*D)*‖z-w‖ :=
    (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))
  have hphase : ‖z-w‖≤phaseDist z w := by
    rw [Prod.norm_def]
    unfold phaseDist phaseNorm phaseNormSq
    apply max_le
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith [sq_nonneg ‖(z-w).2‖])
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith [sq_nonneg ‖(z-w).1‖])
  rw [←innerSL_apply_norm (𝕜:=ℝ),he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans hnorm).trans
    (mul_le_mul_of_nonneg_left hphase (by positivity))

end

section
open Set CoulombCutoff
open scoped ContDiff RealInnerProductSpace

theorem uncut_score_bound {T : ℝ} {g : Phase→ℝ} {f : ℝ→Phase→ℝ}
    {ψ : ℝ→Phase→Phase} (hg : Differentiable ℝ g) (hpos0 : ∀ z,0<g z)
    (htrans : ∀ t∈Icc (0:ℝ) T,∀ z,f t z=g (ψ t z))
    {B A D : ℝ} (hB : 0≤B) (hA : 0≤A) (hD : 0≤D)
    (hgb : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖≤B)
    (hgLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖≤A*‖z-w‖)
    (hψ : ∀ t∈Icc (0:ℝ) T,ContDiff ℝ 2 (ψ t))
    (hψb : ∀ t∈Icc (0:ℝ) T,∀ z,
      ‖fderiv ℝ (ψ t) z‖≤D ∧ ‖iteratedFDeriv ℝ 2 (ψ t) z‖≤D) :
    BoundedLipschitzOn T (velocityScore f) := by
  refine ⟨⟨B*D,by positivity,?_⟩,⟨A*D^2+B*D,by positivity,
    transported_score_lipschitz hg hpos0 htrans hB hA hD hgb hgLip hψ hψb⟩⟩
  intro t ht z
  let u := fun z=>Real.log (g z)
  have hu : Differentiable ℝ u := hg.log (fun z=>(hpos0 z).ne')
  have hp : Differentiable ℝ (ψ t) := (hψ t ht).differentiable (by norm_num)
  have he : (fun v=>Real.log (f t v))=u ∘ ψ t := by
    funext v
    rw [htrans t ht v]; rfl
  have hd : HasFDerivAt (fun q=>Real.log (f t q))
      ((fderiv ℝ u (ψ t z)).comp (fderiv ℝ (ψ t) z)) z := by
    rw [he]
    exact (hu (ψ t z)).hasFDerivAt.comp z (hp z).hasFDerivAt
  have hh := velocity_score_dual (by rw [htrans t ht z]; exact hpos0 _) hd
  rw [←innerSL_apply_norm (𝕜:=ℝ),hh]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hgb _) (hψb t ht z).1 (norm_nonneg _) hB)

end

end RieszChaos.ProofsB.VarSupPicard
