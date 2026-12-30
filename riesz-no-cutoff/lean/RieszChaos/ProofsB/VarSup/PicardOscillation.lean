module

public import RieszChaos.ProofsB.VarSup.PicardClassical
public import RieszChaos.ProofsB.VarSup.PicardWeights
public import RieszChaos.ProofsB.VarSup.PicardScore

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard

open MeasureTheory Set CoulombCutoff
open scoped RealInnerProductSpace

set_option maxHeartbeats 250000 in
/-- Variation equation estimate for the inverse flow. On the
short window t=τ/L, the whole phase derivative differs from the
identity by O(τ) if K=O(L), sufficient for the score comparison. -/
theorem inverse_flow_jet_close {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ→E→E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t,Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ×E=>fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x,‖fderiv ℝ (F t) x‖≤K)
    {φ : ℝ→ℝ→E→E} (hφ : IsTimeDepFlow F φ)
    (t : ℝ) (ht : 0≤t) (z : E) :
    ‖fderiv ℝ (φ 0 t) z-ContinuousLinearMap.id ℝ E‖≤K*t*Real.exp (K*t) := by
  obtain ⟨D,hD,hder,hdf⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hφ t z
  have hDb (r : ℝ) : ‖D r‖≤Real.exp (K*|r-t|) := by
    rw [←(hdf r).fderiv]
    exact (flow_fderiv_continuous_bound hFc hFd hDF hK hφ r t).2.2 z
  have hb (r : ℝ) (hr : r∈Ico 0 t) :
      ‖(fderiv ℝ (F r) (φ r t z)).comp (D r)‖≤K*Real.exp (K*t) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK r _) ?_ (norm_nonneg _) K.2)
    refine (hDb r).trans (Real.exp_le_exp.mpr ?_)
    have hrt : |r-t|≤t := by rw [abs_of_nonpos (sub_nonpos.mpr hr.2.le)]; linarith [hr.1]
    exact mul_le_mul_of_nonneg_left hrt K.2
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=D) (f':=fun r=>(fderiv ℝ (F r) (φ r t z)).comp (D r))
    (C:=(K:ℝ)*Real.exp (K*t)) (a:=0) (b:=t)
    (fun r _=>(hder r).hasDerivWithinAt) hb t ⟨ht,le_rfl⟩
  rw [(hdf 0).fderiv,←hD,norm_sub_rev]
  calc
    _ ≤ (K:ℝ)*Real.exp (K*t)*(t-0) := H
    _ = _ := by ring

set_option maxHeartbeats 250000 in
/-- Velocity displacement of the inverse characteristic over the
physical interval, using the bounded force only. -/
theorem inverse_velocity_displacement (G : ℝ→Pos→Pos)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : IsTimeDepFlow (CoulombCutoff.vlasovField G) φ)
    (t : ℝ) (ht : 0≤t) (z : Phase) (R : ℝ)
    (hR : ∀ r∈Icc 0 t,∀ x,‖G r x‖≤R) :
    ‖(φ 0 t z).2-z.2‖≤R*t := by
  have hd (r : ℝ) :
      HasDerivAt (fun r=>(φ r t z).2) (G r (φ r t z).1) r := (hφ.deriv t z r).snd
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=fun r=>(φ r t z).2) (f':=fun r=>G r (φ r t z).1)
      (C:=R) (a:=0) (b:=t)
      (fun r _=>(hd r).hasDerivWithinAt) (fun r hr=>hR r ⟨hr.1,hr.2.le⟩ _) t ⟨ht,le_rfl⟩
  simpa only [hφ.self,norm_sub_rev,sub_zero] using H

set_option maxHeartbeats 250000 in
/-- Exact three-term comparison of a transported score covector:
initial remainder, inverse-flow jet error, and changed oscillatory phase. -/
theorem score_covector_transport {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V→L[ℝ] ℝ) (Q : E→L[ℝ] ℝ) (I : V→L[ℝ] E)
    (J : E→L[ℝ] E) (D : E→L[ℝ] ℝ) (a b R U Δ : ℝ)
    (hP : ‖P‖≤1) (hQ : ‖Q‖≤1) (hI : ‖I‖≤1) (hQI : Q.comp I=P)
    (hR : ‖D-a•Q‖≤R) (hU : ‖J‖≤U)
    (hΔ : ‖J-ContinuousLinearMap.id ℝ E‖≤Δ) :
    ‖D.comp (J.comp I)-b•P‖≤R*U+|a| *Δ+|a-b| := by
  have he : D.comp (J.comp I)-b•P =
      (D-a•Q).comp (J.comp I)+
      a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I))+(a-b)•P := by
    rw [←hQI]
    ext v
    simp [ContinuousLinearMap.comp_apply]
    ring
  have hR0 := (norm_nonneg _).trans hR
  have hU0 := (norm_nonneg _).trans hU
  have hΔ0 := (norm_nonneg _).trans hΔ
  have hJI : ‖J.comp I‖≤U := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hU hI (norm_nonneg _) hU0).trans_eq (mul_one _))
  have hA : ‖(D-a•Q).comp (J.comp I)‖≤R*U :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hR hJI (norm_nonneg _) hR0)
  have hJI' : ‖(J-ContinuousLinearMap.id ℝ E).comp I‖≤Δ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hΔ hI (norm_nonneg _) hΔ0).trans_eq (mul_one _))
  have hQJI : ‖Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)‖≤Δ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hQ hJI' (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
  have hB : ‖a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I))‖≤|a| *Δ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hQJI (abs_nonneg _)
  have hC : ‖(a-b)•P‖≤|a-b| := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hP
  rw [he]
  have h₁ := norm_add_le ((D-a•Q).comp (J.comp I))
    (a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)))
  have h₂ := norm_add_le ((D-a•Q).comp (J.comp I)+a•(Q.comp ((J-ContinuousLinearMap.id ℝ E).comp I)))
    ((a-b)•P)
  linarith only [hA,hB,hC,h₁,h₂]

set_option maxHeartbeats 250000 in
theorem velocity_coord_dual (a : ℝ) :
    innerSL ℝ (a•EuclideanSpace.single (0:Fin 3) (1:ℝ)) =
      a•EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3) := by
  ext v
  simp [innerSL_apply_apply,EuclideanSpace.inner_single_left]

set_option maxHeartbeats 250000 in
/-- Exact score on an actual short-time perturbation characteristic.
The full phase inverse jet error O(τ), rather than a sharper partial
variation, already proves the manuscript's O(1+τL) comparison. -/
theorem uncut_perturb_score_on_flow {α : ℝ} (_hα : 2 < α ∧ α < 3) {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L τ K : ℝ) (hL : 1≤L) (hτ : 0<τ) (hK : 0<K)
    (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ)
    (htrans : ∀ t∈Icc 0 (τ/L),∀ z,
      f t z=PerturbDatum L B h η (φ 0 t z))
    (hpos : ∀ t z,0<f t z)
    (hGc : Continuous (fun p : ℝ×Pos=>rieszField α f p.1 p.2))
    (hGd : ∀ t,Differentiable ℝ (rieszField α f t))
    (hDG : Continuous (fun p : ℝ×Pos=>fderiv ℝ (rieszField α f p.1) p.2))
    (hE : ∀ t x,‖rieszField α f t x‖≤K)
    (hDE : ∀ t x,‖fderiv ℝ (rieszField α f t) x‖≤K*L) :
    ∀ t∈Icc 0 (τ/L),∀ z,
      ‖velocityScore f t z-(L*Real.cos (L*(velocity z) 0)) •
        EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤
        ((2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K)*(1+τ*L) := by
  intro t ht z
  let G := rieszField α f
  let F := CoulombCutoff.vlasovField G
  let Dmax : NNReal := ⟨1+K*L,by positivity⟩
  have hF : CoulombCutoff.IsTimeDepFlow F φ := hφ
  have hFc : Continuous (Function.uncurry F) := by
    have hg := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    unfold F CoulombCutoff.vlasovField Function.uncurry G
    exact continuous_snd.snd.prodMk hg
  have hFd (t : ℝ) : Differentiable ℝ (F t) := fun z=>
    (CoulombCutoff.hasFDerivAt_vlasovField ((hGd t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ×Phase=>fderiv ℝ (F p.1) p.2) := by
    have he : (fun p : ℝ×Phase=>fderiv ℝ (F p.1) p.2)=
      fun p=>CoulombCutoff.vlasovLinConst+CoulombCutoff.vlasovLinPart (fderiv ℝ (G p.1) p.2.1) :=
      funext fun p=>by unfold F; rw [CoulombCutoff.fderiv_vlasovField_eq (hGd p.1)]
    rw [he]
    have hg := hDG.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
    exact continuous_const.add (CoulombCutoff.vlasovLinPart.continuous.comp hg)
  have hFdmax (r : ℝ) (w : Phase) : ‖fderiv ℝ (F r) w‖≤Dmax := by
    refine (CoulombCutoff.norm_fderiv_vlasovField_le (hGd r) w).trans ?_
    have H' := hDE r w.1
    change _≤1+K*L
    linarith
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have htL : t*L≤τ := (le_div_iff₀ hL0).mp ht.2
  have htτ : t≤τ := (le_mul_of_one_le_right ht.1 hL).trans htL
  have hDt : (Dmax:ℝ)*t≤(1+K)*τ := by
    change (1+K*L)*t≤(1+K)*τ
    nlinarith only [htτ,mul_le_mul_of_nonneg_left htL hK.le]
  let U := Real.exp ((1+K)*τ)
  let Δ := (1+K)*τ*U
  let y := φ 0 t z
  let J := fderiv ℝ (φ 0 t) z
  let D := fderiv ℝ (fun w=>Real.log (PerturbDatum L B h η w)) y
  let P := EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  let Q := P.comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hP : ‖P‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    change |v 0|≤1*‖v‖
    simpa only [one_mul,Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) v (0:Fin 3))
  have hI : ‖I‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    simp [I,Prod.norm_def]
  have hQ : ‖Q‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hP (ContinuousLinearMap.norm_snd_le ℝ Pos Pos) (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hQI : Q.comp I=P := by ext v; rfl
  have hJ : ‖J‖≤U := by
    have H' := (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hFdmax hF 0 t).2.2 z
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at H'
    exact H'.trans (Real.exp_le_exp.mpr hDt)
  have hJΔ : ‖J-ContinuousLinearMap.id ℝ Phase‖≤Δ := by
    refine (inverse_flow_jet_close hFc hFd hDF hFdmax hF t ht.1 z).trans ?_
    exact mul_le_mul hDt (Real.exp_le_exp.mpr hDt) (by positivity) (by positivity)
  have hv := inverse_velocity_displacement G hF t ht.1 z K
    (fun r hr x=>hE r x)
  have hv1 : |(velocity y) 0-(velocity z) 0|≤K*t := by
    refine le_trans ?_ hv
    change |(y.2-z.2) 0|≤‖y.2-z.2‖
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p:=2) (y.2-z.2) (0:Fin 3))
  let ay := L*Real.cos (L*(velocity y) 0)
  let az := L*Real.cos (L*(velocity z) 0)
  have hay : |ay|≤L := by
    unfold ay
    rw [abs_mul,abs_of_nonneg hL0.le]
    exact mul_le_of_le_one_right hL0.le (Real.abs_cos_le_one _)
  have haz : |ay-az|≤K*τ*L := by
    unfold ay az
    rw [←mul_sub,abs_mul,abs_of_nonneg hL0.le]
    calc
      _ ≤ L*|L*(velocity y) 0-L*(velocity z) 0| :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hL0.le
      _ = L*L*|(velocity y) 0-(velocity z) 0| := by
        rw [←mul_sub,abs_mul,abs_of_nonneg hL0.le]; ring
      _ ≤ L*L*(K*t) := mul_le_mul_of_nonneg_left hv1 (by positivity)
      _ ≤ K*τ*L := by nlinarith only [mul_le_mul_of_nonneg_left htL (show 0≤K*L by positivity)]
  have hR : ‖D-ay•Q‖≤2+3*C 1 := by
    have H' := (perturb_log_bounds H η hη L y).2
    have he : ay • Q = Real.cos (L*(velocity y) 0) • L • Q := by
      unfold ay
      rw [smul_smul,mul_comm]
    rw [he]
    exact H'
  have hfd0 : Differentiable ℝ (fun w=>Real.log (PerturbDatum L B h η w)) :=
    (perturb_contDiff H η L).differentiable (by norm_cast) |>.log
      (fun w=>(perturb_initial_mass H η hη L).2.1 w |>.ne')
  have hdf : HasFDerivAt (fun w=>Real.log (f t w)) (D.comp J) z := by
    have hdφ := ((CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hFdmax hF 0 t).1 z).hasFDerivAt
    have hd := (hfd0 y).hasFDerivAt.comp z hdφ
    convert hd using 1
    funext w
    simp only [Function.comp_apply,htrans t ht w]
  have hdual := velocity_score_dual (hpos t z) hdf
  have hco := score_covector_transport P Q I J D ay az (2+3*C 1) U Δ
    hP hQ hI hQI hR hJ hJΔ
  have hcscore :
      ‖velocityScore f t z-az•EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤
        (2+3*C 1)*U+|ay| *Δ+|ay-az| := by
    rw [←innerSL_apply_norm ℝ,map_sub,hdual,velocity_coord_dual]
    exact hco
  calc
    _ ≤ _ := hcscore
    _ ≤ (2+3*|C 1|)*U+L*Δ+K*τ*L := by
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C 1)]) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hay (by positivity))) haz
    _ ≤ _ := by
      unfold Δ
      have h₁ : 0≤(2+3*|C 1|)*U*(τ*L) := by positivity
      have h₂ : 0≤(1+K)*U+K := by positivity
      change _≤((2+3*|C 1|)*U+(1+K)*U+K)*(1+τ*L)
      nlinarith only [h₁,h₂]

set_option maxHeartbeats 250000 in
/-- The actual velocity score is jointly continuous whenever the positive
density and its spatial Fréchet derivative are jointly continuous. -/
theorem uncut_score_continuous (f : ℝ → Phase → ℝ)
    (hf : ∀ t,Differentiable ℝ (f t)) (hp : ∀ t z,0<f t z)
    (hc : Continuous (fun p : ℝ×Phase=>f p.1 p.2))
    (hD : Continuous (fun p : ℝ×Phase=>fderiv ℝ (f p.1) p.2)) :
    Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2) := by
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  let A (p : ℝ×Phase) : Pos→L[ℝ]ℝ :=
    (f p.1 p.2)⁻¹ • (fderiv ℝ (f p.1) p.2).comp I
  have hac : Continuous A := by
    unfold A
    exact (hc.inv₀ (fun p=>(hp p.1 p.2).ne')).smul
      (hD.clm_comp continuous_const)
  have he (p : ℝ×Phase) : (InnerProductSpace.toDual ℝ Pos).symm (A p)=velocityScore f p.1 p.2 := by
    have H := ((hf p.1) p.2).hasFDerivAt.log (hp p.1 p.2).ne'
    have H' := velocity_score_dual (hp p.1 p.2) H
    apply (InnerProductSpace.toDual ℝ Pos).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change A p=innerSL ℝ (velocityScore f p.1 p.2)
    rw [H']
    unfold A
    ext w
    rfl
  exact ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hac).congr he

set_option maxHeartbeats 250000 in
/-- Positive lower density on every fixed compact, uniformly in the
frequency and all perturbation blocks, and uniform spatial upper cap
on short variants with bounded fields. -/
theorem uncut_compact_density (M : ℕ) (C : ℕ→ℝ) (T₀ R P : ℝ)
    (hT₀ : 0≤T₀) (hR : 0≤R) (hP : 0≤P) :
    ∃ A c : ℝ,0≤A ∧ 0<c ∧
      ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      PerturbInput M m ell a C B h→∀ η∈doubledParameterBox a ell,
      ∀ (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase) (f : ℝ→Phase→ℝ),
      IsTimeDepFlow (CoulombCutoff.vlasovField E) φ→
      (∀ s∈Icc (-T₀) T₀,∀ x,‖E s x‖≤R)→
      (∀ t∈Icc (-T₀) T₀,∀ z,f t z=PerturbDatum L B h η (φ 0 t z))→
      (∀ t∈Icc (-T₀) T₀,∀ z,‖f t z‖≤A*PhaseWeight z) ∧
      ∀ t∈Icc (-T₀) T₀,∀ z,‖z‖≤P→c≤f t z := by
  obtain ⟨A₀,B₀,hA₀,hB₀,H⟩ := uncut_initial_weight_constants M C
  obtain ⟨U,hU,HU⟩ := uniform_inverse_bracket hT₀ hR
  let J := ∫ z : Phase,Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos varSup_exp_integrable
  let Q := 1+3*C 0
  let P' := vlasovRadius T₀ R P
  let c := (Real.exp (-Q)*Real.exp (-(1+2*P')))/(Real.exp Q*J)
  have hc : 0<c := by unfold c; positivity
  refine ⟨A₀*U^10,c,by positivity,hc,?_⟩
  intro L hL m ell a B h Hinput η hη E φ f hφ hE htr
  have hi : Integrable (PerturbWeight L B h η) := by
    have hh : Continuous (PerturbWeight L B h η) := by
      unfold PerturbWeight
      apply Real.continuous_exp.comp
      have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
      exact (((continuous_neg.comp jb_smooth.continuous).add (Real.continuous_sin.comp (continuous_const.mul hv))).add
        Hinput.background_reg.continuous).add (continuous_finsetSum _ (fun i _=>continuous_const.mul (Hinput.bump_reg i).continuous))
    refine (varSup_exp_integrable.const_mul (Real.exp Q)).mono' hh.aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    rw [Real.norm_eq_abs,abs_of_pos (show 0<PerturbWeight L B h η z by unfold PerturbWeight; positivity)]
    exact (perturb_weight_bounds Hinput η hη L z).2
  let Z := ∫ z,PerturbWeight L B h η z
  have hZ : 0<Z := MeasureTheory.integral_exp_pos hi
  have hZb : Z≤Real.exp Q*J := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono hi (varSup_exp_integrable.const_mul _) (fun z=>(perturb_weight_bounds Hinput η hη L z).2)
  refine ⟨?_,?_⟩
  · intro t ht z
    rw [htr t ht z]
    have H' := (H L hL m ell a B h Hinput η hη (φ 0 t z)).1
    have hcmp := HU E φ hE hφ t ht z
    have hW : PhaseWeight (φ 0 t z)≤U^10*PhaseWeight z := by
      unfold PhaseWeight
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (pow_pos (japaneseBracket_pos _) _) (pow_pos (japaneseBracket_pos _) _),one_mul,←mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos z).le hcmp _
    exact H'.trans ((mul_le_mul_of_nonneg_left hW hA₀).trans_eq (by ring))
  · intro t ht z hz
    have h0 : (0:ℝ)∈Icc (-T₀) T₀ := ⟨by linarith,hT₀⟩
    have hy := norm_le_vlasovRadius (γ:=fun s=>φ s t z) (g:=fun s=>E s (φ s t z).1)
      hT₀ hR (fun s _=>hφ.deriv t z s) (fun s hs=>hE s hs _) ht h0 (ρ:=P) (by rw [hφ.self]; exact hz)
    have hj : japaneseBracket (φ 0 t z)≤1+2*P' := (jb_norm_comparison _).2.trans (by unfold P'; linarith)
    have hw := (perturb_weight_bounds Hinput η hη L (φ 0 t z)).1
    rw [htr t ht z]
    change c≤PerturbWeight L B h η (φ 0 t z)/Z
    unfold c
    exact div_le_div₀ (by unfold PerturbWeight; positivity) ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)).trans hw)
      hZ hZb

end RieszChaos.ProofsB.VarSupPicard
