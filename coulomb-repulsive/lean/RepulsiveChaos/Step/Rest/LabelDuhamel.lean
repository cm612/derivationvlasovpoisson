module
public import RepulsiveChaos.Step.Rest.RelativeDuhamel
public import RepulsiveChaos.Step.Rest.Rows
public import RepulsiveChaos.Likelihood.Outer.ExteriorCaps

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

noncomputable def labelPosError {N : ℕ} (s : PhysicalStep N) (back : Bool) (i : Fin N) (t : ℝ) : Pos :=
  (physical s t i).1-(refStep s back t i).1
noncomputable def labelVelError {N : ℕ} (s : PhysicalStep N) (back : Bool) (i : Fin N) (t : ℝ) : Pos :=
  (physical s t i).2-(refStep s back t i).2
noncomputable def labelAccelError {N : ℕ} (s : PhysicalStep N) (back : Bool) (i : Fin N) (t : ℝ) : Pos :=
  force s.δ s.σ (physical s t) i-E s.f t (refStep s back t i).1

theorem step_label_deriv {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    HasDerivAt (labelPosError s back i) (labelVelError s back i t) t ∧
      HasDerivAt (labelVelError s back i) (labelAccelError s back i t) t := by
  have hp := flow_hasDerivAt hs.2.2.2.2.2.2.2.2.1 t i
  have hr := refStep_deriv T pad C c s hs back t ht i
  have hp₁ : HasDerivAt (fun v => (physical s v i).1) (physical s t i).2 t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hp
  have hp₂ : HasDerivAt (fun v => (physical s v i).2) (force s.δ s.σ (physical s t) i) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hp
  have hr₁ : HasDerivAt (fun v => (refStep s back v i).1) (refStep s back t i).2 t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hr
  have hr₂ : HasDerivAt (fun v => (refStep s back v i).2) (E s.f t (refStep s back t i).1) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hr
  exact ⟨hp₁.sub hr₁,hp₂.sub hr₂⟩

theorem labelAccel_continuousOn {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) : ContinuousOn (labelAccelError s back i) (Icc s.a s.b) := by
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hd,htr,hi,ha,hb,hlen⟩ := hs
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius s.δ N := by unfold coreRadius; positivity
  have hcore := (coreForce_bound_proof hε hσ (by linarith)).1
  have hforce : Continuous (fun t => force s.δ s.σ (physical s t) i) := by
    unfold force CoulombCutoff.particleForce
    have hsum : Continuous (fun t : ℝ => ∑ j ∈ Finset.univ.erase i, coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1)) := by
      apply continuous_finsetSum
      intro j hj
      exact hcore.comp ((continuous_fst.comp (physical_continuous s hi i)).sub (continuous_fst.comp (physical_continuous s hi j)))
    exact hsum.const_smul ((N:ℝ)⁻¹)
  let k (t : ℝ) := max s.a (min t s.b)
  have hk : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hmem (t : ℝ) : k t ∈ Icc s.a s.b := ⟨le_max_left _ _,max_le hb.1 (min_le_right _ _)⟩
  have hkc (t : ℝ) : k t ∈ paddedWindow T pad :=
    paddedWindow_of_Icc hd.pad_pos ⟨ha.1.trans (hmem t).1,(hmem t).2.trans hb.2⟩
  have hE := reference_clamped_field hd k hk hkc
  have href : ContinuousOn (fun t => E s.f t (refStep s back t i).1) (Icc s.a s.b) := by
    have hr := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back i)
    apply (hE.comp_continuousOn (continuousOn_id.prodMk hr)).congr
    intro t ht
    change E s.f t (refStep s back t i).1 = E s.f (k t) (refStep s back t i).1
    rw [show k t=t by simp [k,min_eq_left ht.2,max_eq_right ht.1]]
  exact hforce.continuousOn.sub href

/-- Both actual arrays give continuous force rows; this includes continuity
of their squares, unlike the insufficient bare CP6 integrability premise. -/
theorem step_forceRow_continuousOn {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (Y : ℝ → Config N) (hY : ContinuousOn Y (Icc s.a s.b)) (i j : Fin N) :
    ContinuousOn (fun t => forceRow s.δ s.σ s.f t (Y t) i j) (Icc s.a s.b) := by
  have hd := hs.2.2.2.2.2.2.1
  have hf := outer_forceRow_joint (δ:=s.δ) (σ:=s.σ) hd (show 1 ≤ N by have := hs.1; omega)
    hs.2.2.2.1 (by linarith [hs.2.2.2.2.1,hs.2.2.1] : s.σ < 1) i j
  apply (hf.comp_continuousOn (continuousOn_id.prodMk hY)).congr
  intro t ht
  change forceRow s.δ s.σ s.f t (Y t) i j = forceRow s.δ s.σ s.f (tpClamp T t) (Y t) i j
  rw [tpClamp_of_mem ⟨hs.2.2.2.2.2.2.2.2.2.1.1.trans ht.1,ht.2.trans hs.2.2.2.2.2.2.2.2.2.2.1.2⟩]

/-- Weighted phase impulse integrand. -/
noncomputable def phaseWeight (D t : ℝ) (v : ℝ) (a : Pos) : Phase :=
  (((t-v)/D) • a,a)

theorem phaseWeight_continuousOn (D t : ℝ) (a : ℝ → Pos) (J : Set ℝ) (ha : ContinuousOn a J) :
    ContinuousOn (fun v => phaseWeight D t v (a v)) J :=
  (((continuousOn_const.sub continuousOn_id).div_const D).smul ha).prodMk ha

theorem phaseWeight_sub (D t v : ℝ) (x y : Pos) :
    phaseWeight D t v (x-y) = phaseWeight D t v x-phaseWeight D t v y := by
  unfold phaseWeight
  simp [smul_sub]

theorem phaseWeight_sum {ι : Type*} (D t v : ℝ) (E : Finset ι) (a : ι → Pos) :
    phaseWeight D t v (∑ e ∈ E,a e)=∑ e ∈ E,phaseWeight D t v (a e) := by
  unfold phaseWeight
  apply Prod.ext <;> simp [Finset.smul_sum,Prod.fst_sum,Prod.snd_sum]

theorem scaled_error_integral {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    scaledError s back t i =
      ∫ v in stepLaunch s back..t,phaseWeight (spacingD N) t v (labelAccelError s back i v) := by
  let l := stepLaunch s back
  let J := uIcc l t
  have hl := launch_mem_step T pad C c s hs back
  have hsub : J ⊆ Icc s.a s.b := fun v hv => ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  have hA := (labelAccel_continuousOn T pad C c s hs back i).mono hsub
  have hAint : IntervalIntegrable (labelAccelError s back i) volume l t := hA.intervalIntegrable
  have hZ0 : labelPosError s back i l=0 := by unfold labelPosError l; rw [refStep_self T pad C c s hs back i,sub_self]
  have hW0 : labelVelError s back i l=0 := by unfold labelVelError l; rw [refStep_self T pad C c s hs back i,sub_self]
  have hDuh := duhamel_relative l t (labelPosError s back i) (labelVelError s back i) (labelAccelError s back i)
    (fun v hv => (step_label_deriv T pad C c s hs back i v (hsub hv)).1)
    (fun v hv => (step_label_deriv T pad C c s hs back i v (hsub hv)).2) hAint hZ0 hW0
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => (step_label_deriv T pad C c s hs back i v (hsub hv)).2) hAint
  rw [hW0,sub_zero] at hFTC
  have hPint : IntervalIntegrable (fun v => phaseWeight (spacingD N) t v (labelAccelError s back i v)) volume l t :=
    (phaseWeight_continuousOn _ _ _ J hA).intervalIntegrable
  apply Prod.ext
  · have h := (ContinuousLinearMap.fst ℝ Pos Pos).intervalIntegral_comp_comm hPint
    change (∫ v in l..t,((t-v)/spacingD N) • labelAccelError s back i v) =
      (∫ v in l..t,phaseWeight (spacingD N) t v (labelAccelError s back i v)).1 at h
    change (spacingD N)⁻¹ • labelPosError s back i t = _
    rw [← h,hDuh,← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v hv
    change (spacingD N)⁻¹ • ((t-v) • labelAccelError s back i v) = ((t-v)/spacingD N) • labelAccelError s back i v
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  · have h := (ContinuousLinearMap.snd ℝ Pos Pos).intervalIntegral_comp_comm hPint
    change (∫ v in l..t,labelAccelError s back i v) =
      (∫ v in l..t,phaseWeight (spacingD N) t v (labelAccelError s back i v)).2 at h
    change labelVelError s back i t = _
    rw [← h,hFTC]

end RepulsiveChaos.StepRest
