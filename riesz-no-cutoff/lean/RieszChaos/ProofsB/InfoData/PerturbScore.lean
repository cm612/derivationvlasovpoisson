module
public import RieszChaos.ProofsB.InfoData.PerturbScoreAlgebra

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Exact score on an actual short-time perturbation characteristic.
The full phase inverse jet error O(τ), rather than a sharper partial
variation, already proves the manuscript's O(1+τL) comparison. -/
theorem w1_perturb_score_on_flow {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (L τ K : ℝ) (hL : 1≤L) (hτ : 0<τ) (hK : 0<K)
    (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
    (hφ : CoulombCutoff.IsVlasovCharacteristic 1 f φ)
    (htrans : ∀ t∈fixedTimeInterval (τ/L),∀ z,
      f t z=w1PerturbDatum L B h η (φ 0 t z))
    (hpos : ∀ t z,0<f t z)
    (hGc : Continuous (fun p : ℝ×Pos=>CoulombCutoff.selfField 1 f p.1 p.2))
    (hGd : ∀ t,Differentiable ℝ (CoulombCutoff.selfField 1 f t))
    (hDG : Continuous (fun p : ℝ×Pos=>fderiv ℝ (CoulombCutoff.selfField 1 f p.1) p.2))
    (hE : ∀ t x,‖rieszField 2 f t x‖≤K)
    (hDE : ∀ t x,‖fderiv ℝ (rieszField 2 f t) x‖≤K*L) :
    ∀ t∈fixedTimeInterval (τ/L),∀ z,
      ‖velocityScore f t z-(L*Real.cos (L*(velocity z) 0)) •
        EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤
        ((2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K)*(1+τ*L) := by
  intro t ht z
  let G := CoulombCutoff.selfField 1 f
  let F := CoulombCutoff.vlasovField G
  let Dmax : NNReal := ⟨1+K*L,by positivity⟩
  have hF : CoulombCutoff.IsTimeDepFlow F φ := (CoulombCutoff.isVlasovCharacteristic_iff 1 f φ).mp hφ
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
    rw [w1_riesz_coulomb_field] at H'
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
  let D := fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) y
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
    refine (CoulombCutoff.w1_inverse_flow_jet_close hFc hFd hDF hFdmax hF t ht.1 z).trans ?_
    exact mul_le_mul hDt (Real.exp_le_exp.mpr hDt) (by positivity) (by positivity)
  have hv := CoulombCutoff.w1_inverse_velocity_displacement G hF t ht.1 z K
    (fun r hr x=>by unfold G; rw [←w1_riesz_coulomb_field]; exact hE r x)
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
    have H' := (w1_perturb_log_bounds H η hη L y).2
    have he : ay • Q = Real.cos (L*(velocity y) 0) • L • Q := by
      unfold ay
      rw [smul_smul,mul_comm]
    rw [he]
    exact H'
  have hfd0 : Differentiable ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) :=
    (w1_perturb_contDiff H η L).differentiable (by norm_cast) |>.log
      (fun w=>(w1_perturb_initial_mass H η hη L).2.1 w |>.ne')
  have hdf : HasFDerivAt (fun w=>Real.log (f t w)) (D.comp J) z := by
    have hdφ := ((CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hFdmax hF 0 t).1 z).hasFDerivAt
    have hd := (hfd0 y).hasFDerivAt.comp z hdφ
    convert hd using 1
    funext w
    simp only [Function.comp_apply,htrans t ht w]
  have hdual := w1_velocity_score_dual (hpos t z) hdf
  have hco := w1_score_covector_transport P Q I J D ay az (2+3*C 1) U Δ
    hP hQ hI hQI hR hJ hJΔ
  have hcscore :
      ‖velocityScore f t z-az•EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤
        (2+3*C 1)*U+|ay| *Δ+|ay-az| := by
    rw [←innerSL_apply_norm ℝ,map_sub,hdual,w1_velocity_coord_dual]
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

/-- The complete displayed quantitative estimates immediately after
eq:perturb, with a genuine classical solution and its transport.
This does not yet assert the higher phase jets or differentiability
of the family in its parameter. -/
theorem w1_perturb_classical_score_uniform (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ K : ℝ,0<τ ∧ 0<K ∧
      ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      ∀ H : W1PerturbInput M m ell a C B h,∀ η∈doubledParameterBox a ell,
      ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
        f 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) f ∧
        CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z, f t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ x,
          |spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L) ∧
        ∀ t∈fixedTimeInterval (τ/L),∀ z,
          ‖velocityScore f t z-(L*Real.cos (L*(velocity z) 0)) •
            EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤K*(1+τ*L) := by
  obtain ⟨τ,K,hτ,hK,hsol⟩ := w1_perturb_classical_global M C
  let R := (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  have hR : 0≤R := by unfold R; positivity
  refine ⟨τ,K+R,hτ,by positivity,?_⟩
  intro L hL m ell a B h H η hη
  obtain ⟨f,φ,h0,hcl,hφ,ht,hpos,hmass,hGc,hGd,hDG,hfields⟩ :=
    hsol L hL m ell a B h H η hη
  have hscore := w1_perturb_score_on_flow H η hη L τ K hL hτ hK f φ hφ ht hpos hGc hGd hDG
    (fun t x=>(hfields t x).2.1) (fun t x=>(hfields t x).2.2)
  refine ⟨f,φ,h0,hcl,hφ,ht,hpos,hmass,?_,?_⟩
  · intro t ht' x
    exact ⟨(hfields t x).1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.1.trans (le_add_of_nonneg_right hR),
      (hfields t x).2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR)
        (zero_le_one.trans hL))⟩
  · intro t ht' z
    exact (hscore t ht' z).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hK.le) (by positivity))

end RieszChaos.ProofsB
