module
public import RepulsiveChaos.Stress.Rest.CorrectionFTC
public import RepulsiveChaos.Stress.Rest.DirectionVariation
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

abbrev I1State (d : ℕ) := Pos × Pos × Space (d+1) × Space (d+1) × Space (d+1) × Space (d+1)

noncomputable def frozenI1StateInner {d : ℕ} (b : Frame) (φ : Space (d+1) → ℝ) (n₀ : Pos)
    (q : I1State d × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ velocityWeight) (chord q.2 q.1.1 q.1.2.1-frameVec b) n₀ n₀ *
    inner ℝ (chord q.2 q.1.2.2.2.2.1 q.1.2.2.2.2.2)
      (gradient φ (chord q.2 q.1.2.2.1 q.1.2.2.2.1))

theorem frozenI1StateInner_smooth {d : ℕ} (b : Frame) {φ : Space (d+1) → ℝ}
    (hφ : AdmissibleTest φ) (n₀ : Pos) :
    ContDiff ℝ 1 (frozenI1StateInner b φ n₀) := by
  have hχ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ velocityWeight)) := vw_cd2.of_le (by simp)
  have hgrad : ContDiff ℝ 1 (gradient φ) := (gradient_contDiff hφ).of_le (by simp)
  have hV : ContDiff ℝ 1 (fun q : I1State d × ℝ => chord q.2 q.1.1 q.1.2.1-frameVec b) := by
    unfold chord; fun_prop
  have hZ : ContDiff ℝ 1 (fun q : I1State d × ℝ => chord q.2 q.1.2.2.1 q.1.2.2.2.1) := by
    unfold chord; fun_prop
  have hU : ContDiff ℝ 1 (fun q : I1State d × ℝ => chord q.2 q.1.2.2.2.2.1 q.1.2.2.2.2.2) := by
    unfold chord; fun_prop
  exact (((hχ.comp hV).clm_apply contDiff_const).clm_apply contDiff_const).mul
    (hU.inner ℝ (hgrad.comp hZ))

noncomputable def i1PathState {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H : ℝ)
    (b : Frame) (i j : Fin n) (τ : ℝ) : I1State d :=
  (scaledV a H τ i,scaledV a H τ j,frameZ a P H τ b i,frameZ a P H τ b j,
    frameH a P H τ b i,frameH a P H τ b j)

noncomputable def i1PathStateDot {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) : I1State d :=
  (scaledAccel p a H τ i,scaledAccel p a H τ j,frameH a P H τ b i,frameH a P H τ b j,
    accelVec P (scaledAccel p a H τ i),accelVec P (scaledAccel p a H τ j))

theorem i1PathState_ac_deriv {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (b : Frame) (i j : Fin n) :
    AbsolutelyContinuousOnInterval (i1PathState a P H b i j) 0 (H*s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H*s) → HasDerivAt (i1PathState a P H b i j) (i1PathStateDot p a P H b i j τ) τ := by
  have ht : 0 ≤ H*s := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hi,hi',_,_,_⟩ := path_regularity p a ha hH hs i
  obtain ⟨hj,hj',_,_,_⟩ := path_regularity p a ha hH hs j
  obtain ⟨hZi,_,_,hHi,hZi',hHi'⟩ := chord_frame_facts p a ha hH hs P b i
  obtain ⟨hZj,_,_,hHj,hZj',hHj'⟩ := chord_frame_facts p a ha hH hs P b j
  constructor
  · exact ac_prod ht hi (ac_prod ht hj (ac_prod ht hZi (ac_prod ht hZj (ac_prod ht hHi hHj))))
  · filter_upwards [hi',hj',hHi',hHj'] with τ hvi hvj hhi hhj hτ
    exact (hvi hτ).prodMk ((hvj hτ).prodMk ((hZi' τ hτ).prodMk ((hZj' τ hτ).prodMk ((hhi hτ).prodMk (hhj hτ)))))

set_option maxHeartbeats 2000000 in
/-- The explicit fixed-direction integrand derivative equals the state differential. -/
theorem i1StateInner_directional {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n)
    (n₀ : Pos) (u : ℝ) :
    fderiv ℝ (fun z : I1State d => frozenI1StateInner b φ n₀ (z,u))
      (i1PathState a P H b i j τ) (i1PathStateDot p a P H b i j τ) =
    (fderiv ℝ (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀)
        (Vu a H τ i j u-frameVec b) (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) *
        inner ℝ (Hu a P H τ b i j u) (gradient φ (Zu a P H τ b i j u))) +
      fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u-frameVec b) n₀ n₀ *
        (inner ℝ (accelVec P (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)))
          (gradient φ (Zu a P H τ b i j u)) + chordK a P H τ b φ i j u) := by
  let z : ℝ → I1State d := fun t =>
    (scaledV a H τ i+t • scaledAccel p a H τ i,
     scaledV a H τ j+t • scaledAccel p a H τ j,
     frameZ a P H τ b i+t • frameH a P H τ b i,
     frameZ a P H τ b j+t • frameH a P H τ b j,
     frameH a P H τ b i+t • accelVec P (scaledAccel p a H τ i),
     frameH a P H τ b j+t • accelVec P (scaledAccel p a H τ j))
  have hvi : HasDerivAt (fun t : ℝ => scaledV a H τ i+t • scaledAccel p a H τ i) (scaledAccel p a H τ i) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (scaledAccel p a H τ i)).const_add (scaledV a H τ i)
  have hvj : HasDerivAt (fun t : ℝ => scaledV a H τ j+t • scaledAccel p a H τ j) (scaledAccel p a H τ j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (scaledAccel p a H τ j)).const_add (scaledV a H τ j)
  have hzi : HasDerivAt (fun t : ℝ => frameZ a P H τ b i+t • frameH a P H τ b i) (frameH a P H τ b i) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (frameH a P H τ b i)).const_add (frameZ a P H τ b i)
  have hzj : HasDerivAt (fun t : ℝ => frameZ a P H τ b j+t • frameH a P H τ b j) (frameH a P H τ b j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (frameH a P H τ b j)).const_add (frameZ a P H τ b j)
  have hhi : HasDerivAt (fun t : ℝ => frameH a P H τ b i+t • accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ i)) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (accelVec P (scaledAccel p a H τ i))).const_add (frameH a P H τ b i)
  have hhj : HasDerivAt (fun t : ℝ => frameH a P H τ b j+t • accelVec P (scaledAccel p a H τ j)) (accelVec P (scaledAccel p a H τ j)) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (accelVec P (scaledAccel p a H τ j))).const_add (frameH a P H τ b j)
  have hz : HasDerivAt z (i1PathStateDot p a P H b i j τ) 0 :=
    hvi.prodMk (hvj.prodMk (hzi.prodMk (hzj.prodMk (hhi.prodMk hhj))))
  have hcd : ContDiff ℝ 1 (fun z : I1State d => frozenI1StateInner b φ n₀ (z,u)) :=
    (frozenI1StateInner_smooth b hφ n₀).comp (contDiff_prodMk_left u)
  have h1 := ((hcd.differentiable (by simp) (z 0)).hasFDerivAt).comp_hasDerivAt 0 hz
  have hV : HasDerivAt (fun t => chord u (z t).1 (z t).2.1-frameVec b)
      (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) 0 :=
    ((hvj.const_smul (1-u)).add (hvi.const_smul u)).sub_const _
  have hZ : HasDerivAt (fun t => chord u (z t).2.2.1 (z t).2.2.2.1) (Hu a P H τ b i j u) 0 :=
    (hzj.const_smul (1-u)).add (hzi.const_smul u)
  have hU : HasDerivAt (fun t => chord u (z t).2.2.2.2.1 (z t).2.2.2.2.2)
      (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j))) 0 :=
    (hhj.const_smul (1-u)).add (hhi.const_smul u)
  have hχ : ContDiff ℝ 1 (fun w : Pos => fderiv ℝ (fderiv ℝ velocityWeight) w n₀ n₀) :=
    ((vw_cd2.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)
  have hχ' := ((hχ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hV
  have hG' := ((gradient_differentiable_of_contDiff hφ.2.1 _).hasFDerivAt).comp_hasDerivAt 0 hZ
  have h2 := hχ'.mul (hU.inner ℝ hG')
  have hlin : chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)) =
      accelVec P (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) :=
    (spaceTimeVector_linear P u _ _).1.symm
  have hz0 : z 0 = i1PathState a P H b i j τ := by simp [z,i1PathState]
  have he := h1.unique h2
  simp only [hz0,i1PathState] at he
  rw [hlin] at he
  simp [z,Vu,Zu,Hu,chordK,quad,inner_add_left,real_inner_comm,add_comm] at he ⊢
  simpa only [i1PathState] using he

theorem i1Core_ac_deriv {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (n₀ : Pos) :
    AbsolutelyContinuousOnInterval (fun τ => i1Core a P H τ φ b i j n₀) 0 (H*s) ∧
    ∀ᵐ τ, τ ∈ Ioo 0 (H*s) →
      HasDerivAt (fun t => i1Core a P H t φ b i j n₀) (i1CoreDeriv p a P H τ φ b i j n₀) τ := by
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hState,hState'⟩ := i1PathState_ac_deriv p a ha P hH hs b i j
  have hinnerAC := ac_parametric_integral (frozenI1StateInner_smooth b hφ n₀) ht hState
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
    have hInt := hasDerivAt_parametric_integral (frozenI1StateInner_smooth b hφ n₀) (hsv hτ)
    simp_rw [i1StateInner_directional p a P H τ hφ b i j n₀] at hInt
    exact hψ'.mul hInt

theorem retained_i1_variation :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      ∑ b ∈ c.frames, |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) -
          i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)| ≤
        C₁ * excursionDirection a H i j e +
          ∑ b ∈ c.frames, ∫ τ in Icc e.1 e.2, |i1CoreDeriv p a P H τ (c.test b) b i j (scaledN a H e.1 i j)| := by
  obtain ⟨C,hC,hreduce⟩ := retained_i1_variation_of_ftc
  refine ⟨C,hC,?_⟩
  intro n d p a ha H s rho hH hs P c hc i j hij e he
  apply hreduce p a ha hH hs P c hc i j hij e he
  intro b hb
  obtain ⟨hAC,hd⟩ := i1Core_ac_deriv p a ha P hH hs (hc b hb) b i j (scaledN a H e.1 i j)
  obtain ⟨hi,hftc⟩ := ac_ftc_subinterval (mul_nonneg (speedScale_pos hH).le hs.1) hAC hd
  rw [hftc e.1 e.2 he.1.1 he.1.2.1.le he.1.2.2.1, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := volume.restrict (Icc e.1 e.2)) (f := fun t => i1CoreDeriv p a P H t (c.test b) b i j (scaledN a H e.1 i j))

end RepulsiveChaos.StressRest

