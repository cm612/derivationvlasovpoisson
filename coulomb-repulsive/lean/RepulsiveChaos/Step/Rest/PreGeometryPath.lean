module
public import RepulsiveChaos.Step.Rest.SmallComponentImpulse
public import RepulsiveChaos.Step.Rest.PackedRowBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The integral norm of a derivative over the whole interval controls
increments between arbitrary times in that interval. -/
theorem integral_increment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b l t : ℝ) (hl : l∈Icc a b) (ht : t∈Icc a b)
    (F G : ℝ → E) (hG : ContinuousOn G (Icc a b))
    (hder : ∀ v∈Icc a b, HasDerivAt F (G v) v) :
    ‖F t-F l‖≤∫ v in Icc a b,‖G v‖ := by
  have hsub : uIcc l t⊆Icc a b := fun v hv => ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩
  have hI : IntervalIntegrable G volume l t := (hG.mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => hder v (hsub hv)) hI]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  exact setIntegral_mono_set (hG.norm.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun v hv => hsub (uIoc_subset_uIcc hv))

/-- Acceleration budget gives both speed variation and a co-moving
physical/reference displacement bound in either direction. -/
theorem pregeometry_path_bounds {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (i : Fin N) (M : ℝ)
    (hM : (∫ t in Icc s.a s.b,‖force s.δ s.σ (physical s t) i‖)≤M) :
    (∀ t∈Icc s.a s.b, ‖(physical s t i).2‖≤‖(physical s s.a i).2‖+M) ∧
    (∀ back : Bool,∀ t∈Icc s.a s.b, ‖(physical s t i).1-(refStep s back t i).1‖≤
        (s.b-s.a)*(M+Cd*(s.b-s.a))) := by
  have ha := hs.2.2.2.2.2.2.2.2.2.1
  have hb := hs.2.2.2.2.2.2.2.2.2.2.1
  have hd := hs.2.2.2.2.2.2.1
  have hZ := hs.2.2.2.2.2.2.2.2.1
  have hN : 1≤N := by have := hs.1; omega
  have hσ := hs.2.2.2.1
  have hσ1 : s.σ<1 := by linarith [hs.2.2.1,hs.2.2.2.2.1]
  have hγ := particleFlow_cont_all s.δ s.σ s.initial
  have hF := physicalForce_continuous hN s.δ s.σ hσ hσ1 (physical s) hγ i
  have hVd (v : ℝ) : HasDerivAt (fun t => (physical s t i).2) (force s.δ s.σ (physical s v) i) v :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (flow_hasDerivAt hZ v i)
  have hV (l t : ℝ) (hl : l∈Icc s.a s.b) (ht : t∈Icc s.a s.b) :
      ‖(physical s t i).2-(physical s l i).2‖≤M :=
    (integral_increment_le s.a s.b l t hl ht _ _ hF.continuousOn (fun v _ => hVd v)).trans hM
  refine ⟨?_,?_⟩
  · intro t ht
    have h := norm_add_le ((physical s s.a i).2) ((physical s t i).2-(physical s s.a i).2)
    have he : (physical s s.a i).2+((physical s t i).2-(physical s s.a i).2)=(physical s t i).2 := by abel
    rw [he] at h
    exact h.trans (add_le_add_right (hV s.a t (left_mem_Icc.mpr hb.1) ht) _)
  · intro back t ht
    let l := stepLaunch s back
    have hl := launch_mem_step T pad Cd cd s hs back
    have hR (v : ℝ) (hv : v∈Icc s.a s.b) :
        ‖(refStep s back v i).2-(refStep s back l i).2‖≤Cd*(s.b-s.a) := by
      have hder (r : ℝ) (hr : r∈Icc s.a s.b) :
          HasDerivAt (fun t => (refStep s back t i).2) (E s.f r (refStep s back r i).1) r :=
        (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r (refStep_deriv T pad Cd cd s hs back r hr i)
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun t => (refStep s back t i).2) (C:=Cd)
        (fun r hr => (hder r hr).differentiableAt)
        (fun r hr => by rw [(hder r hr).deriv];exact E_norm_le hd (stop_padded hd ⟨ha.1.trans hr.1,hr.2.trans hb.2⟩) _)
        (convex_Icc s.a s.b) hl hv
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hl.2,hv.1],by linarith [hl.1,hv.2]⟩) hd.C_pos.le)
    have hVel (v : ℝ) (hv : v∈Icc s.a s.b) :
        ‖labelVelError s back i v‖≤M+Cd*(s.b-s.a) := by
      unfold labelVelError
      have hself : refStep s back l i=physical s l i := refStep_self T pad Cd cd s hs back i
      have he : (physical s v i).2-(refStep s back v i).2 =
          ((physical s v i).2-(physical s l i).2)-((refStep s back v i).2-(refStep s back l i).2) := by rw [hself];abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hV l v hl hv) (hR v hv))
    have hder (v : ℝ) (hv : v∈Icc s.a s.b) :
        HasDerivAt (labelPosError s back i) (labelVelError s back i v) v :=
      (step_label_deriv T pad Cd cd s hs back i v hv).1
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=labelPosError s back i) (C:=M+Cd*(s.b-s.a))
      (fun v hv => (hder v hv).differentiableAt) (fun v hv => by rw [(hder v hv).deriv];exact hVel v hv)
      (convex_Icc s.a s.b) hl ht
    have hself : labelPosError s back i l=0 := by unfold labelPosError l;rw [refStep_self T pad Cd cd s hs back i,sub_self]
    rw [hself,sub_zero,Real.norm_eq_abs] at hmv
    have hM0 : 0≤M := (integral_nonneg fun _ => norm_nonneg _).trans hM
    have habs : |t-l|≤s.b-s.a := abs_le.mpr ⟨by linarith [hl.2,ht.1],by linarith [hl.1,ht.2]⟩
    have hM' : 0≤M+Cd*(s.b-s.a) := add_nonneg hM0 (mul_nonneg hd.C_pos.le (sub_nonneg.mpr hb.1))
    exact hmv.trans ((mul_le_mul_of_nonneg_left habs hM').trans_eq (mul_comm _ _))

end RepulsiveChaos.StepRest
