module
public import RepulsiveChaos.Stress.Chord.CorrectionLocal
public import RepulsiveChaos.Stress.Rest.PairSpecialize
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Smooth dependence on the two endpoint velocities, direction, and
two projected space-time points, before composing with the AC path. -/
abbrev CIState (d : ℕ) := Pos × Pos × Pos × Space (d+1) × Space (d+1)

noncomputable def ciStateInner {d : ℕ} (P : CoordinateProj d) (b : Frame) (φ : Space (d+1) → ℝ)
    (q : CIState d × ℝ) : ℝ :=
  inner ℝ (locSecond P b (chord q.2 q.1.1 q.1.2.1) q.1.2.2.1)
    (gradient φ (chord q.2 q.1.2.2.2.1 q.1.2.2.2.2))

theorem ciStateInner_smooth {d : ℕ} (P : CoordinateProj d) (b : Frame)
    {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) : ContDiff ℝ 1 (ciStateInner P b φ) := by
  have hA : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (locA P b))) :=
    ((locA_contDiff P b).fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hV : ContDiff ℝ 1 (fun q : CIState d × ℝ => chord q.2 q.1.1 q.1.2.1) := by
    unfold chord; fun_prop
  have hn : ContDiff ℝ 1 (fun q : CIState d × ℝ => q.1.2.2.1) := by fun_prop
  have hZ : ContDiff ℝ 1 (fun q : CIState d × ℝ => chord q.2 q.1.2.2.2.1 q.1.2.2.2.2) := by
    unfold chord; fun_prop
  unfold ciStateInner
  simp_rw [StressRest.locSecond_eq]
  have hgrad : ContDiff ℝ 1 (gradient φ) := (gradient_contDiff hφ).of_le (by simp)
  exact (((hA.comp hV).clm_apply hn).clm_apply hn).inner ℝ (hgrad.comp hZ)

/-- The C¹ parameter integral is C¹; the AC chain rule then applies directly.
This applies both to the correction integrand and a direction-frozen variant. -/
theorem ac_parametric_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hz : AbsolutelyContinuousOnInterval z 0 T) :
    AbsolutelyContinuousOnInterval (fun τ => ∫ u in Icc (0:ℝ) 1, f (z τ,u)) 0 T := by
  let F := fun x : E => fun u : ℝ => f (x,u)
  have hf' : ContDiff ℝ 1 F.uncurry := hf
  have hF : ContDiff ℝ 1 (fun x => ∫ u in Icc (0:ℝ) 1,F x u) :=
    hf'.parametric_integral (μ := volume) isCompact_Icc (Subset.rfl) (by simp [Real.volume_Icc])
  exact ac_comp_contDiffOn isOpen_univ hF.contDiffOn hT hz (fun _ _ => mem_univ _)

theorem hasDerivAt_parametric_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℝ → E} {τ : ℝ} {v : E}
    (hz : HasDerivAt z v τ) :
    HasDerivAt (fun t => ∫ u in Icc (0:ℝ) 1,f (z t,u))
      (∫ u in Icc (0:ℝ) 1,fderiv ℝ (fun x => f (x,u)) (z τ) v) τ := by
  let F := fun x : E => fun u : ℝ => f (x,u)
  have hd := hasFDerivAt_integral_of_contDiffOn (μ:=volume)
    (f := F) (x₀ := z τ) (u := univ) (k := Icc (0:ℝ) 1) (s := Icc (0:ℝ) 1)
    univ_mem isCompact_Icc (by simp [Real.volume_Icc]) Subset.rfl (hf.contDiffOn)
  have hh := hd.comp_hasDerivAt τ hz
  have hc : Continuous (fun u : ℝ => fderiv ℝ (fun x => f (x,u)) (z τ)) := by
    have hf' : ContDiffOn ℝ 1 F.uncurry ((univ : Set E) ×ˢ (univ : Set ℝ)) := hf.contDiffOn
    have hc' := (hf'.fderiv_left isOpen_univ (n := 0)).continuousOn
    exact hc'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have hi : IntegrableOn (fun u : ℝ => fderiv ℝ (fun x => F x u) (z τ)) (Icc (0:ℝ) 1) volume :=
    hc.continuousOn.integrableOn_Icc
  rw [ContinuousLinearMap.integral_apply hi] at hh
  exact hh

/-- AC paths into a product, using the smooth coordinate inclusions. -/
theorem ac_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {T : ℝ}
    (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hg : AbsolutelyContinuousOnInterval g 0 T) :
    AbsolutelyContinuousOnInterval (fun t => (f t,g t)) 0 T := by
  have h1 : ContDiff ℝ 1 (fun x : E => (x,(0:F))) := contDiff_prodMk_left _
  have h2 : ContDiff ℝ 1 (fun x : F => ((0:E),x)) := contDiff_prodMk_right _
  have h1' := ac_comp_contDiffOn isOpen_univ h1.contDiffOn hT hf (fun _ _ => mem_univ _)
  have h2' := ac_comp_contDiffOn isOpen_univ h2.contDiffOn hT hg (fun _ _ => mem_univ _)
  convert h1'.add h2' using 1
  funext t
  change (f t,g t) = (f t,0) + (0,g t)
  simp

noncomputable def ciPathState {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H : ℝ)
    (b : Frame) (i j : Fin n) (τ : ℝ) : CIState d :=
  (scaledV a H τ i,scaledV a H τ j,scaledN a H τ i j,frameZ a P H τ b i,frameZ a P H τ b j)

noncomputable def ciPathStateDot {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) : CIState d :=
  (scaledAccel p a H τ i,scaledAccel p a H τ j,nDot a H τ i j,
    frameH a P H τ b i,frameH a P H τ b j)

theorem ciPathState_ac_deriv {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (b : Frame) {i j : Fin n} (hij : i ≠ j) :
    AbsolutelyContinuousOnInterval (ciPathState a P H b i j) 0 (H*s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H*s) → HasDerivAt (ciPathState a P H b i j) (ciPathStateDot p a P H b i j τ) τ := by
  have ht : 0 ≤ H*s := mul_nonneg (speedScale_pos hH).le hs.1
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  obtain ⟨hi,hi',_,_,hiC⟩ := path_regularity p a ha hH hs i
  obtain ⟨hj,hj',_,_,hjC⟩ := path_regularity p a ha hH hs j
  obtain ⟨hZi,_,_,_,hZi',_⟩ := chord_frame_facts p a ha hH hs P b i
  obtain ⟨hZj,_,_,_,hZj',_⟩ := chord_frame_facts p a ha hH hs P b j
  obtain ⟨hr,_,_,_,hn'⟩ := pair_radius_regularity p a ha hH hs hij
  have hnC := scaledN_cont ha hH1 hs hij
  have hrd := RepulsiveChaos.scaledR_cont ha hH1 hs i j
  have hW : ContinuousOn (fun τ => scaledW a H τ i j) (Icc 0 (H*s)) := hiC.sub hjC
  have hnDotC : ContinuousOn (fun τ => nDot a H τ i j) (Icc 0 (H*s)) := by
    -- nDot takes time before the labels; express it explicitly
    have hiN : ContinuousOn (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) (Icc 0 (H*s)) := hnC.inner hW
    unfold nDot
    exact (hrd.inv₀ (fun t ht => (hr t ht).ne')).smul (hW.sub (hiN.smul hnC))
  have hnI : IntervalIntegrable (fun τ => nDot a H τ i j) volume 0 (H*s) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hnDotC)
  have hn : AbsolutelyContinuousOnInterval (fun τ => scaledN a H τ i j) 0 (H*s) :=
    chord_ac_of_deriv ht hnC hn' hnI
  let zz : ℝ → Space (d+1) × Space (d+1) := fun t => (frameZ a P H t b i,frameZ a P H t b j)
  let nzz : ℝ → Pos × Space (d+1) × Space (d+1) := fun t => (scaledN a H t i j,zz t)
  let vjNZZ : ℝ → Pos × Pos × Space (d+1) × Space (d+1) := fun t => (scaledV a H t j,nzz t)
  have hzz : AbsolutelyContinuousOnInterval zz 0 (H*s) := ac_prod ht hZi hZj
  have hnzz : AbsolutelyContinuousOnInterval nzz 0 (H*s) := ac_prod ht hn hzz
  have hvjNZZ : AbsolutelyContinuousOnInterval vjNZZ 0 (H*s) := ac_prod ht hj hnzz
  constructor
  · exact ac_prod ht hi hvjNZZ
  · filter_upwards [hi',hj'] with τ hvi hvj hτ
    have hzz' : HasDerivAt zz (frameH a P H τ b i,frameH a P H τ b j) τ :=
      (hZi' τ hτ).prodMk (hZj' τ hτ)
    have hnzz' : HasDerivAt nzz (nDot a H τ i j,frameH a P H τ b i,frameH a P H τ b j) τ :=
      (hn' τ hτ).prodMk hzz'
    have hvjNZZ' : HasDerivAt vjNZZ (scaledAccel p a H τ j,nDot a H τ i j,frameH a P H τ b i,frameH a P H τ b j) τ :=
      (hvj hτ).prodMk hnzz'
    exact (hvi hτ).prodMk hvjNZZ'

theorem locSecond2_eq_fderiv {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y : Pos) :
    locSecond2 P b v x y = fderiv ℝ (fderiv ℝ (locA P b)) v y x := by
  unfold locSecond2
  rw [fderiv_clm_apply]
  · simp
  · exact ((locA_contDiff P b).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) v
  · exact differentiableAt_const _

/-- The differential of the second derivative of the local field along a
moving velocity and a moving direction, with the two directional terms kept. -/
theorem locSecond_along_deriv {d : ℕ} (P : CoordinateProj d) (b : Frame)
    {v N : ℝ → Pos} {τ : ℝ} {vd Nd : Pos} (hv : HasDerivAt v vd τ) (hn : HasDerivAt N Nd τ) :
    HasDerivAt (fun t => locSecond P b (v t) (N t))
      (fderiv ℝ (fun w : Pos => locSecond P b w (N τ)) (v τ) vd +
        (locSecond2 P b (v τ) Nd (N τ) + locSecond2 P b (v τ) (N τ) Nd)) τ := by
  let B := fderiv ℝ (fderiv ℝ (locA P b))
  have hB : ContDiff ℝ 1 B := ((locA_contDiff P b).fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hB' : HasDerivAt (fun t => B (v t)) (fderiv ℝ B (v τ) vd) τ :=
    ((hB.differentiable (by simp) (v τ)).hasFDerivAt).comp_hasDerivAt τ hv
  have hz := (hB'.clm_apply hn).clm_apply hn
  have hc : HasFDerivAt (fun w : Pos => B w (N τ) (N τ)) _ (v τ) :=
    (((hB.differentiable (by simp) (v τ)).hasFDerivAt).clm_apply
      (hasFDerivAt_const (N τ) (v τ))).clm_apply (hasFDerivAt_const (N τ) (v τ))
  have he : (fun w : Pos => locSecond P b w (N τ)) = fun w => B w (N τ) (N τ) :=
    funext (fun w => StressRest.locSecond_eq P b w (N τ))
  rw [he,hc.fderiv]
  simp_rw [StressRest.locSecond_eq,locSecond2_eq_fderiv]
  convert hz using 1
  simp [B,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

/-- State-space differentiation in the direction of the physical trajectory. -/
theorem ciStateInner_directional {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (u : ℝ) :
    fderiv ℝ (fun z : CIState d => ciStateInner P b φ (z,u))
      (ciPathState a P H b i j τ) (ciPathStateDot p a P H b i j τ) =
      ciInnerDeriv p a P H τ φ b i j u := by
  let v := Vu a H τ i j u
  let vd := chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)
  let N := scaledN a H τ i j
  let Nd := nDot a H τ i j
  let Z := Zu a P H τ b i j u
  let Zd := Hu a P H τ b i j u
  let g : ℝ → CIState d := fun t =>
    (scaledV a H τ i + t • scaledAccel p a H τ i,
     scaledV a H τ j + t • scaledAccel p a H τ j,
     N+t • Nd,
     frameZ a P H τ b i+t • frameH a P H τ b i,
     frameZ a P H τ b j+t • frameH a P H τ b j)
  have hvi : HasDerivAt (fun t : ℝ => scaledV a H τ i+t • scaledAccel p a H τ i) (scaledAccel p a H τ i) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (scaledAccel p a H τ i)).const_add (scaledV a H τ i)
  have hvj : HasDerivAt (fun t : ℝ => scaledV a H τ j+t • scaledAccel p a H τ j) (scaledAccel p a H τ j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (scaledAccel p a H τ j)).const_add (scaledV a H τ j)
  have hNd : HasDerivAt (fun t : ℝ => N+t • Nd) Nd 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const Nd).const_add N
  have hzi : HasDerivAt (fun t : ℝ => frameZ a P H τ b i+t • frameH a P H τ b i) (frameH a P H τ b i) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (frameH a P H τ b i)).const_add (frameZ a P H τ b i)
  have hzj : HasDerivAt (fun t : ℝ => frameZ a P H τ b j+t • frameH a P H τ b j) (frameH a P H τ b j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (frameH a P H τ b j)).const_add (frameZ a P H τ b j)
  have hg : HasDerivAt g (ciPathStateDot p a P H b i j τ) 0 :=
    hvi.prodMk (hvj.prodMk (hNd.prodMk (hzi.prodMk hzj)))
  have hcd : ContDiff ℝ 1 (fun z : CIState d => ciStateInner P b φ (z,u)) :=
    (ciStateInner_smooth P b hφ).comp (contDiff_prodMk_left u)
  have h1 := ((hcd.differentiable (by simp) (g 0)).hasFDerivAt).comp_hasDerivAt 0 hg
  have hV : HasDerivAt (fun t : ℝ => chord u (g t).1 (g t).2.1) vd 0 :=
    (hvj.const_smul (1-u)).add (hvi.const_smul u)
  have hN : HasDerivAt (fun t : ℝ => (g t).2.2.1) Nd 0 := hNd
  have hZ : HasDerivAt (fun t : ℝ => chord u (g t).2.2.2.1 (g t).2.2.2.2) Zd 0 :=
    (hzj.const_smul (1-u)).add (hzi.const_smul u)
  have hA := locSecond_along_deriv P b hV hN
  have hgrad : HasDerivAt (fun t => gradient φ (chord u (g t).2.2.2.1 (g t).2.2.2.2))
      (fderiv ℝ (gradient φ) (chord u (g 0).2.2.2.1 (g 0).2.2.2.2) Zd) 0 :=
    ((gradient_differentiable_of_contDiff hφ.2.1 _).hasFDerivAt).comp_hasDerivAt 0 hZ
  have h2 := hA.inner ℝ hgrad
  have h2' : HasDerivAt ((fun z => ciStateInner P b φ (z,u)) ∘ g)
      (ciInnerDeriv p a P H τ φ b i j u) 0 := by
    refine h2.congr_deriv ?_
    simp [g,ciPathState,ciPathStateDot, v, vd, N, Nd, Z, Zd, ciInnerDeriv, Vu, Zu, Hu, inner_add_left]
    <;> ring
  have hg0 : g 0 = ciPathState a P H b i j τ := by simp [g,ciPathState,N]
  simpa [hg0] using h1.unique h2'

/-- F10. The chord-integral correction has the required AC representative
and its explicitly differentiated a.e. derivative. -/
theorem ci_ac_deriv {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid)
    {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j) :
    AbsolutelyContinuousOnInterval (fun τ => correctionIntegrand a P H τ c b i j) 0 (H * s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => correctionIntegrand a P H τ c b i j)
      (ciDeriv p a P H τ (c.test b) b i j) τ := by
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hState,hState'⟩ := ciPathState_ac_deriv p a ha P hH hs b hij
  have hinnerAC := ac_parametric_integral (ciStateInner_smooth P b (hc b hb)) ht hState
  have hW : AbsolutelyContinuousOnInterval (fun τ => scaledW a H τ i j) 0 (H*s) :=
    (path_regularity p a ha hH hs i).1.sub (path_regularity p a ha hH hs j).1
  have hp : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  have hpsi := ac_comp_contDiffOn isOpen_univ hp.contDiffOn ht hW (fun _ _ => mem_univ _)
  constructor
  · exact hpsi.mul hinnerAC
  · filter_upwards [hState',(path_regularity p a ha hH hs i).2.1,
      (path_regularity p a ha hH hs j).2.1] with τ hsv hvi hvj hτ
    have hW' := (hvi hτ).sub (hvj hτ)
    have hψ' := ((stressPsi_facts.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ hW'
    have hInt := hasDerivAt_parametric_integral (ciStateInner_smooth P b (hc b hb)) (hsv hτ)
    simp_rw [ciStateInner_directional p a P H τ (hc b hb) b i j] at hInt
    exact hψ'.mul hInt

end RepulsiveChaos.StressChord
