module
public import RepulsiveChaos.Step.Rest.ComponentForce
public import RepulsiveChaos.Step.Rest.Duhamel

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

noncomputable def relPosError {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) (t : ℝ) : Pos :=
  ((physical s t e.1).1-(physical s t e.2).1)-
  ((refStep s back t e.1).1-(refStep s back t e.2).1)

noncomputable def relVelError {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) (t : ℝ) : Pos :=
  ((physical s t e.1).2-(physical s t e.2).2)-
  ((refStep s back t e.1).2-(refStep s back t e.2).2)

noncomputable def relAccelError {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) (t : ℝ) : Pos :=
  (force s.δ s.σ (physical s t) e.1-force s.δ s.σ (physical s t) e.2)-
  (E s.f t (refStep s back t e.1).1-E s.f t (refStep s back t e.2).1)

theorem step_rel_deriv {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (e : EdgeLabel N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    HasDerivAt (relPosError s back e) (relVelError s back e t) t ∧
      HasDerivAt (relVelError s back e) (relAccelError s back e t) t := by
  have hp (i : Fin N) := flow_hasDerivAt hs.2.2.2.2.2.2.2.2.1 t i
  have hp₁ (i : Fin N) : HasDerivAt (fun v => (physical s v i).1) (physical s t i).2 t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hp i)
  have hp₂ (i : Fin N) : HasDerivAt (fun v => (physical s v i).2) (force s.δ s.σ (physical s t) i) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hp i)
  have hr₁ (i : Fin N) : HasDerivAt (fun v => (refStep s back v i).1) (refStep s back t i).2 t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (refStep_deriv T pad C c s hs back t ht i)
  have hr₂ (i : Fin N) : HasDerivAt (fun v => (refStep s back v i).2) (E s.f t (refStep s back t i).1) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (refStep_deriv T pad C c s hs back t ht i)
  exact ⟨((hp₁ e.1).sub (hp₁ e.2)).sub ((hr₁ e.1).sub (hr₁ e.2)),
    ((hp₂ e.1).sub (hp₂ e.2)).sub ((hr₂ e.1).sub (hr₂ e.2))⟩

theorem relAccel_continuousOn {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (e : EdgeLabel N) : ContinuousOn (relAccelError s back e) (Icc s.a s.b) := by
  obtain ⟨hN,hδ,hδ',hσ,hσ',ht,hd,htr,hi,ha,hb,hlen⟩ := hs
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius s.δ N := by unfold coreRadius; positivity
  have hcore := (coreForce_bound_proof hε hσ (by linarith)).1
  have hforce (i : Fin N) : Continuous (fun t => force s.δ s.σ (physical s t) i) := by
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
  have href (i : Fin N) : ContinuousOn (fun t => E s.f t (refStep s back t i).1) (Icc s.a s.b) := by
    have hr := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back i)
    apply (hE.comp_continuousOn (continuousOn_id.prodMk hr)).congr
    intro t ht
    change E s.f t (refStep s back t i).1 = E s.f (k t) (refStep s back t i).1
    rw [show k t=t by simp [k,min_eq_left ht.2,max_eq_right ht.1]]
  exact ((hforce e.1).sub (hforce e.2)).continuousOn.sub ((href e.1).sub (href e.2))

theorem step_rel_duhamel {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (e : EdgeLabel N) (t : ℝ) (ht : t ∈ Icc s.a s.b) :
    ‖relPosError s back e t‖ ≤ ∫ v in uIcc (stepLaunch s back) t, |t-v| * ‖relAccelError s back e v‖ := by
  have hl := launch_mem_step T pad C c s hs back
  have hsub : uIcc (stepLaunch s back) t ⊆ Icc s.a s.b := by
    intro v hv
    exact ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  apply duhamel_relative_norm (stepLaunch s back) t (relPosError s back e) (relVelError s back e) (relAccelError s back e)
  · exact fun v hv => (step_rel_deriv T pad C c s hs back e v (hsub hv)).1
  · exact fun v hv => (step_rel_deriv T pad C c s hs back e v (hsub hv)).2
  · exact (relAccel_continuousOn T pad C c s hs back e).mono hsub
  · unfold relPosError
    rw [refStep_self T pad C c s hs back e.1,refStep_self T pad C c s hs back e.2,sub_self]
  · unfold relVelError
    rw [refStep_self T pad C c s hs back e.1,refStep_self T pad C c s hs back e.2,sub_self]

end RepulsiveChaos.StepRest
