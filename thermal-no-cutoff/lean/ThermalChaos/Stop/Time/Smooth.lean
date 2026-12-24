module
public import ThermalChaos.Stop.Time.Closed
public import ThermalChaos.Infra.Torus.SplitIdentity
public import ThermalChaos.Setting.Equilibrium.ReferenceDescent

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set

theorem stop_smooth_row_cont (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0<Cρ)
    (ha : 0<a) (ha' : a<1/16) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Continuous (smoothRowPotential g a ρ) := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨C,hC,hb⟩ := GreenProofs.ge_smooth_bound g hg
  have hc := (GreenProofs.ge_smooth g hg a ha).continuous
  unfold smoothRowPotential
  apply continuous_of_dominated (bound:=fun _=>C/a)
  · intro x
    exact (hc.measurable.comp (measurable_const.sub measurable_subtype_coe)).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y=>by rw [Real.norm_eq_abs];exact hb a ha ha' _
  · exact integrable_const _
  · exact ae_of_all _ fun y=>hc.comp (continuous_id.sub continuous_const)

theorem stop_smooth_wrap_diff (g : Geometry) (a : ℝ) (x y : Pos) :
    smoothGreen g a ((wrap g x).val-(wrap g y).val)=smoothGreen g a (x-y) := by
  cases g with
  | trap w => rfl
  | torus =>
    change smoothGreen .torus a (wrapVec x-wrapVec y)=smoothGreen .torus a (x-y)
    have h := GreenProofs.ge_smooth_periodic a (x-y) (wrapVec x-x-(wrapVec y-y))
      (latticeSub.sub_mem (FlowProofs.fc_wrap_shift x) (FlowProofs.fc_wrap_shift y))
    rw [show x-y+(wrapVec x-x-(wrapVec y-y))=wrapVec x-wrapVec y by abel] at h
    exact h

theorem stop_smooth_row_wrap (g : Geometry) (a : ℝ) (ρ : Position g→ℝ) (x : Pos) :
    smoothRowPotential g a ρ (wrap g x).val=smoothRowPotential g a ρ x := by
  unfold smoothRowPotential
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change smoothGreen g a ((wrap g x).val-y.val)=smoothGreen g a (x-y.val)
    have he : wrap g y.val=y := congrArg Prod.fst (EquilibriumProofs.ed_project_lift g (y,0))
    have hh := stop_smooth_wrap_diff g a x y.val
    rw [he] at hh
    exact hh

theorem stop_Lval_formula (g : Geometry) (a : ℝ) (ρ : Position g→ℝ) {N : ℕ} (X : Fin N→Pos) :
    Lval g a ρ (fun i=>wrap g (X i)) =
      q N*(∑ i,∑ j∈Finset.Ioi i,(smoothGreen g a (X i-X j)-smoothRowPotential g a ρ (X i)-
        smoothRowPotential g a ρ (X j)+∫ y,smoothRowPotential g a ρ y.val ∂mu g ρ)) := by
  unfold Lval Bkernel centered rowMean
  change q N*(∑ i,∑ j∈Finset.Ioi i,(smoothGreen g a ((wrap g (X i)).val-(wrap g (X j)).val)-smoothRowPotential g a ρ (wrap g (X i)).val-
        smoothRowPotential g a ρ (wrap g (X j)).val+∫ y,smoothRowPotential g a ρ y.val ∂mu g ρ))=_
  simp_rw [stop_smooth_wrap_diff,stop_smooth_row_wrap]

theorem stop_Lval_lift_cont (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0<Cρ)
    (ha : 0<a) (ha' : a<1/16) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Continuous (fun X : Fin N→Pos=>Lval g a ρ (fun i=>wrap g (X i))) := by
  have hr := stop_smooth_row_cont g hg Cρ a hCρ ha ha' ρ hρ
  have hg' := (GreenProofs.ge_smooth g hg a ha).continuous
  simp_rw [stop_Lval_formula]
  have hpair (i j : Fin N) : Continuous (fun X : Fin N→Pos=>smoothGreen g a (X i-X j)-smoothRowPotential g a ρ (X i)-
        smoothRowPotential g a ρ (X j)+∫ y,smoothRowPotential g a ρ y.val ∂mu g ρ) :=
    (((hg'.comp ((continuous_apply i).sub (continuous_apply j))).sub (hr.comp (continuous_apply i))).sub
      (hr.comp (continuous_apply j))).add continuous_const
  exact continuous_const.mul (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>hpair i j)

theorem stop_Lval_cont (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0<Cρ)
    (ha : 0<a) (ha' : a<1/16) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Continuous (Lval g a ρ : (Fin N→Position g)→ℝ) := by
  have he (X : Fin N→Position g) : (fun i=>wrap g (X i).val)=X := by
    funext i
    exact congrArg Prod.fst (EquilibriumProofs.ed_project_lift g (X i,0))
  have hc : Continuous (fun X : Fin N→Position g=>fun i=>(X i).val) :=
    continuous_pi fun i=>continuous_subtype_val.comp (continuous_apply i)
  have h := (stop_Lval_lift_cont g hg Cρ a hCρ ha ha' ρ hρ N).comp hc
  change Continuous (fun X : Fin N→Position g=>Lval g a ρ (fun i=>wrap g (X i).val)) at h
  simpa only [he] using h

theorem stop_Lval_tube_cont (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0<Cρ)
    (ha : 0<a) (ha' : a<1/16) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (T : ℝ) :
    Continuous (fun p : (Icc (0:ℝ) T)×survivalDomain g s N T=>Lval g a ρ (configPos (liveFlow g s p.1.val p.2.val))) := by
  have hc : Continuous (fun p : (Icc (0:ℝ) T)×survivalDomain g s N T=>fun i=>(liveLift g s p.1.val p.2.val i).1) :=
    continuous_pi fun i=>continuous_fst.comp ((continuous_apply i).comp (FlowProofs.fe_liveLift_on_tube g hg s N T))
  exact (stop_Lval_lift_cont g hg Cρ a hCρ ha ha' ρ hρ N).comp hc

end ThermalChaos.StopProofs
