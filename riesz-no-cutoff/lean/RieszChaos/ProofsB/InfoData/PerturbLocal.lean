module
public import RieszChaos.ProofsB.InfoData.PerturbLog
public import RieszChaos.ProofsB.InfoData.PerturbFixedPoint
public import RieszChaos.ProofsB.InfoData.PerturbLinearHolder
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset

/-- Initial regularity at all orders supplied by the finite input. -/
theorem w1_perturb_contDiff {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) (η : ParameterSpace ell) (L : ℝ) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (w1PerturbDatum L B h η) := by
  have hv : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>(velocity z) 0) := by
    change ContDiff ℝ _ (fun z : Phase=>
      ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos)) z)
    exact ContinuousLinearMap.contDiff _
  have hs : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>∑ i,η i*h i z) :=
    ContDiff.sum (fun i _=>contDiff_const.mul (H.bump_reg i))
  have hj : ContDiff ℝ ((M+10:ℕ):ℕ∞) japaneseBracket := w1_jb_smooth.of_le (by simp)
  have hsin : ContDiff ℝ ((M+10:ℕ):ℕ∞) (fun z : Phase=>Real.sin (L*(velocity z) 0)) :=
    (contDiff_const.mul hv).sin
  have hd := (hj.neg.add hsin).add H.background_reg |>.add hs
  unfold w1PerturbDatum w1PerturbWeight
  exact hd.exp.div_const _

/-- The velocity tail constant in the local theory is independent
of frequency, dimension and all frozen perturbation values. -/
theorem w1_perturb_initial_local (M : ℕ) (C : ℕ→ℝ) :
    ∃ A : ℝ,0<A ∧ ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      ∀ H : W1PerturbInput M m ell a C B h,∀ η∈doubledParameterBox a ell,∀ L : ℝ,
      CoulombCutoff.IsLocalDatum A 1 (w1PerturbDatum L B h η) := by
  let J := ∫ z : Phase, Real.exp (-japaneseBracket z)
  have hJ : 0<J := MeasureTheory.integral_exp_pos w1_perturb_exp_integrable
  let K := 1+3*C 0
  let A := Real.exp K/(Real.exp (-K)*J)
  have hA : 0<A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro m ell a B h H η hη L
  obtain ⟨hi,hpos,hmass⟩ := w1_perturb_initial_mass H η hη L
  let Z := ∫ z,w1PerturbWeight L B h η z
  have hZ : 0<Z := by
    have hp := hpos 0
    change 0<w1PerturbWeight L B h η 0/Z at hp
    exact (div_pos_iff.mp hp).resolve_right
      (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
  have hiw : Integrable (w1PerturbWeight L B h η) := by
    have he : w1PerturbWeight L B h η = fun z=>w1PerturbDatum L B h η z*Z := by
      funext z
      unfold w1PerturbDatum
      change _=w1PerturbWeight L B h η z/Z*Z
      field_simp
    rw [he]
    exact hi.mul_const _
  have hZlow : Real.exp (-K)*J≤Z := by
    unfold Z J
    rw [←integral_const_mul]
    exact integral_mono (w1_perturb_exp_integrable.const_mul _) hiw
      (fun z=>(w1_perturb_weight_bounds H η hη L z).1)
  refine ⟨by norm_num,hpos,(w1_perturb_contDiff H η L).of_le (by norm_cast; omega),
    hi,hmass,?_,⟨_,w1_perturb_log_deriv H η hη L⟩⟩
  intro z
  change w1PerturbWeight L B h η z/Z≤A*Real.exp (-(1*‖z.2‖))
  calc
    _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/Z :=
      div_le_div_of_nonneg_right (w1_perturb_weight_bounds H η hη L z).2 hZ.le
    _ ≤ (Real.exp K*Real.exp (-japaneseBracket z))/(Real.exp (-K)*J) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hZlow
    _ = A*Real.exp (-japaneseBracket z) := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [(w1_jb_component_le z).2])) hA.le

theorem w1_riesz_coulomb_field (f : ℝ→Phase→ℝ) (t : ℝ) :
    rieszField 2 f t=CoulombCutoff.selfField 1 f t := by
  funext x
  unfold rieszField CoulombCutoff.selfField
  apply integral_congr_ae
  filter_upwards with y
  change (CoulombCutoff.spatialDensity f t y) • rieszKernel 2 (x-y)=_
  rw [show rieszKernel 2 (x-y)=coulombKernel (x-y) from rfl,coulombKernel_eq_inv_cube]
  simp [CoulombCutoff.coulombKernel]

/-- Restrict the classical open-window solution to the exact
closed Riesz information-theory window. -/
theorem w1_fixedClassical_of_localClass {δ A c H α T : ℝ} {f : ℝ→Phase→ℝ}
    (hT : 0<T) (hδ : T<δ) (hc : 0<c) (hα : 0<α)
    (hcl : CoulombCutoff.IsLEClass δ A c H α f)
    (hf : CoulombCutoff.IsClassicalVPSolutionOn 1 (Ioo (-δ) δ) f) :
    IsFixedClassicalVlasovOn 2 T f := by
  have hsub : fixedTimeInterval T⊆Ioo (-δ) δ := fun t ht=>⟨by linarith [ht.1],ht.2.trans_lt hδ⟩
  have hS : (fixedTimeInterval T ×ˢ (Set.univ:Set Phase))⊆Ioo (-δ) δ ×ˢ Set.univ :=
    fun p hp=>⟨hsub hp.1,hp.2⟩
  obtain ⟨Cκ,hCκ,hD⟩ := CoulombCutoff.IsLEClass.density_bounds hc
  refine ⟨hf.contDiffOn.mono hS,fun t _=>hcl.integrable t,
    fun t _ x=>hcl.integrable_slice hc t x,?_,?_⟩
  · intro t ht x
    obtain ⟨hρ,hi,_,_⟩ := hD δ A H α f hcl hα t
    have habs (y : Pos) : |CoulombCutoff.spatialDensity f t y|≤Cκ*A := by
      rw [abs_of_nonneg (hρ y).1]; exact (hρ y).2
    have hK := CoulombCutoff.integrable_kernelConv_integrand 1 hi habs x
    refine hK.congr ?_
    filter_upwards with y
    change (CoulombCutoff.spatialDensity f t y) • CoulombCutoff.coulombKernel 1 (x-y)=
      spatialDensity f t y • rieszKernel 2 (x-y)
    rw [show rieszKernel 2 (x-y)=coulombKernel (x-y) from rfl,coulombKernel_eq_inv_cube]
    simp [CoulombCutoff.coulombKernel,CoulombCutoff.spatialDensity,spatialDensity]
  · intro t ht z
    have hmem : (t,z)∈Ioo (-δ) δ ×ˢ (Set.univ:Set Phase) := ⟨hsub ht,mem_univ _⟩
    have hopen : IsOpen (Ioo (-δ) δ ×ˢ (Set.univ:Set Phase)) := isOpen_Ioo.prod isOpen_univ
    have hd := (hf.contDiffOn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
    have hU : UniqueDiffOn ℝ (fixedTimeInterval T ×ˢ (Set.univ:Set Phase)) :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc hT) uniqueDiffOn_univ
    have hu : UniqueDiffWithinAt ℝ (fixedTimeInterval T ×ˢ (Set.univ:Set Phase)) (t,z) :=
      hU (t,z) ⟨ht,mem_univ _⟩
    rw [hd.fderivWithin hu,w1_riesz_coulomb_field]
    exact hf.equation t (hsub ht) z.1 z.2

/-- Classical local solution with exactly the uniform short time
and the three field estimates of the manuscript. The higher phase and
parameter derivatives and the sharp score comparison are separate. -/
theorem w1_perturb_classical_uniform (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ K : ℝ,0<τ ∧ 0<K ∧
      ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      ∀ H : W1PerturbInput M m ell a C B h,∀ η∈doubledParameterBox a ell,
      ∃ (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase),
        f 0=w1PerturbDatum L B h η ∧ IsFixedClassicalVlasovOn 2 (τ/L) f ∧
        CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧
        (∀ t∈fixedTimeInterval (τ/L),∀ z, f t z=w1PerturbDatum L B h η (φ 0 t z)) ∧
        (∀ t z,0<f t z) ∧ (∀ t,∫ z,f t z=1) ∧
        ∀ t ∈ fixedTimeInterval (τ/L),∀ x,
          |spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L := by
  obtain ⟨A,hA,hinit⟩ := w1_perturb_initial_local M C
  obtain ⟨δ,α,Cφ,hδ,hα,hα1,hCφ,hF⟩ :=
    CoulombCutoff.w1_exists_leFixedPoint_quantitative (ω:=1) (Or.inl rfl) (A:=A) (c:=1) (by norm_num)
  obtain ⟨D,hD,hbounds⟩ := CoulombCutoff.w1_class_linear_field_bound A 1 α (by norm_num) hα hα1
  let τ := min (δ/2) 1
  let K := D*(1+(3+3*|C 1|)*Cφ)
  have hτ : 0<τ := lt_min (by positivity) (by norm_num)
  have hK : 0<K := by unfold K; positivity
  refine ⟨τ,K,hτ,hK,?_⟩
  intro L hL m ell a B h H η hη
  have hL0 : 0<L := zero_lt_one.trans_le hL
  let b := 2+L+3*C 1
  have hb0 : 0≤b := by unfold b; linarith [H.const_nonneg 1]
  have hgrad : ∀ z, ‖fderiv ℝ (fun w=>Real.log (w1PerturbDatum L B h η w)) z‖≤b := by
    intro z
    simpa [b,abs_of_nonneg hL0.le] using w1_perturb_log_deriv H η hη L z
  have hd := hinit m ell a B h H η hη L
  obtain ⟨f,φ,hf,hφ,hfix⟩ := hF _ b hd hgrad
  have hclass := hf.isClassicalVPSolutionOn (ω:=1) (Or.inl rfl) hδ (by norm_num) hα hα1 hd hφ hfix
  have hT : 0<τ/L := div_pos hτ hL0
  have hTδ : τ/L<δ := (div_le_self hτ.le hL).trans_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  refine ⟨f,φ,?_,w1_fixedClassical_of_localClass hT hTδ (by norm_num) hα hf hclass,hφ,?_,hf.pos,hf.integral_eq_one,?_⟩
  · funext z
    rw [hfix,CoulombCutoff.clampLE_zero hδ.le,hφ.self]
  · intro t ht z
    rw [hfix,show CoulombCutoff.clampLE δ t=t from by
      unfold CoulombCutoff.clampLE
      rw [min_eq_right (ht.2.trans hTδ.le),max_eq_right (by linarith [ht.1])]]
  · intro t ht x
    have h := hbounds δ (b*Cφ) f (mul_nonneg hb0 (zero_le_one.trans hCφ)) hf t x
    rw [w1_riesz_coulomb_field]
    have hDK : D≤K := by
      unfold K
      exact le_mul_of_one_le_right hD.le (by
        have hx : 0≤(3+3*|C 1|)*Cφ := by positivity
        linarith)
    have hb : b≤(3+3*|C 1|)*L := by
      unfold b
      nlinarith only [hL,le_abs_self (C 1),mul_nonneg (abs_nonneg (C 1)) (sub_nonneg.mpr hL)]
    have hB : 1+b*Cφ≤(1+(3+3*|C 1|)*Cφ)*L := by
      calc
        _ ≤ 1+((3+3*|C 1|)*L)*Cφ := by linarith only [mul_le_mul_of_nonneg_right hb (zero_le_one.trans hCφ)]
        _ ≤ L+((3+3*|C 1|)*L)*Cφ := by linarith
        _ = _ := by ring
    exact ⟨h.1.trans hDK,h.2.1.trans hDK,h.2.2.trans
      ((mul_le_mul_of_nonneg_left hB hD.le).trans_eq (by unfold K; ring))⟩

end RieszChaos.ProofsB
