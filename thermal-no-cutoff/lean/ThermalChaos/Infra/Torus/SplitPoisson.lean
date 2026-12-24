module
public import ThermalChaos.Infra.Torus.SplitLaplacian
public import ThermalChaos.Infra.Torus.SplitShort

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter
open scoped Topology ENNReal

theorem ge_lap_translate {f : Pos → ℝ} {x y : Pos} (hf : ContDiffAt ℝ 2 f (x-y)) :
    laplacian (fun z => f (z-y)) x = laplacian f (x-y) := by
  have h : ContDiffAt ℝ 2 (fun z => f (z-y)) x := hf.comp x (contDiffAt_id.sub contDiffAt_const)
  rw [gb_laplacian_bridge h,gb_laplacian_bridge hf,
    Torus.laplacian_translate]

theorem ge_lap_reflect_translate {f : Pos → ℝ} (hf : ContDiff ℝ 2 f) (x y : Pos) :
    laplacian (fun z => f (x-z)) y = laplacian f (x-y) := by
  let F := fun z : Pos => f (z-(-x))
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.sub contDiff_const)
  have he : (fun z => f (x-z)) = fun z => F (-z) := by
    funext z
    unfold F
    congr 1
    abel
  rw [he,gb_lap_neg hF]
  unfold F
  rw [ge_lap_translate hf.contDiffAt]
  congr 1
  abel

theorem ge_conv_flip_integral (F φ : Pos → ℝ) (x : Pos) :
    geConv F φ x = ∫ y, φ y*F (x-y) := by
  let H := fun y => F y*φ (x-y)
  have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
    (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
  have hE : MeasurableEmbedding (fun y : Pos => x-y) :=
    (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
  have hh := hmp.integral_comp hE H
  change (∫ y, F (x-y)*φ (x-(x-y))) = ∫ y,F y*φ (x-y) at hh
  simp only [sub_sub_cancel,mul_comm] at hh
  exact hh.symm.trans (by simp [geConv,MeasureTheory.convolution,mul_comm])

theorem ge_nu_test_support (a : ℝ) (ha : 0 < a) (x : Pos) :
    HasCompactSupport (fun y => nu a (x-y)) := by
  have hC := (gd_nu_facts a ha).2.2.2.2.1
  apply IsCompact.of_isClosed_subset (isCompact_closedBall x (2*a)) isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hh : nu a (x-y) ≠ 0 := hy
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  by_contra! h
  exact hh ((gd_nu_facts a ha).2.2.2.1 _ h.le)

theorem ge_trap_smooth_lap (a : ℝ) (ha : 0 < a) (x : Pos) :
    laplacian (smoothGreen (.trap 1) a) x = -(4*Real.pi)*nu a x := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  rw [ge_smooth_eq_conv,ge_conv_lap (ge_green_locallyIntegrable _) hcomp hc]
  let ψ := fun y : Pos => nu a (x-y)
  have hψ : ContDiff ℝ 2 ψ := (hc.of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)
  have hh := gb_inv_radius_distribution hψ (ge_nu_test_support a ha x)
  have he (y : Pos) : laplacian ψ y = laplacian (nu a) (x-y) :=
    ge_lap_reflect_translate (hc.of_le (by norm_num)) x y
  simp only [he,ψ,sub_zero] at hh
  exact hh

theorem ge_lap_zero_of_large {f : Pos → ℝ} {R : ℝ} (hf : ∀ y, R ≤ ‖y‖ → f y=0) (x : Pos)
    (hx : R < ‖x‖) : laplacian f x=0 := by
  have hEq : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf y hy.le
  unfold laplacian
  have hDeriv : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ (fun _ : Pos => (0:ℝ)) :=
    Filter.EventuallyEq.fderiv (𝕜:=ℝ) hEq
  have h (i : Fin 3) : (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hDeriv] with y hy
    rw [hy]
    simp
  simp only [(h _).fderiv_eq]
  simp

theorem ge_perNu_smooth (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    ContDiff ℝ (⊤ : ℕ∞) (periodize (nu a)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact periodize_contDiffAt _ (fun y hy => (gd_nu_facts a ha).2.2.2.1 _ (by linarith)) x
    (fun _ => (gd_nu_facts a ha).1.contDiffAt)

theorem ge_perNu_lap (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x : Pos) :
    laplacian (periodize (nu a)) x = periodize (laplacian (nu a)) x := by
  have hs (y : Pos) (hy : 1/4 < ‖y‖) : nu a y = 0 := (gd_nu_facts a ha).2.2.2.1 _ (by linarith)
  have hs' (y : Pos) (hy : 1/4 < ‖y‖) : laplacian (nu a) y = 0 :=
    ge_lap_zero_of_large (gd_nu_facts a ha).2.2.2.1 _ (by linarith)
  rw [gb_laplacian_bridge ((ge_perNu_smooth a ha ha').of_le (by norm_num)).contDiffAt]
  exact periodize_laplacian _ _ hs hs' x
    (fun m => (gb_laplacian_bridge ((gd_nu_facts a ha).1.of_le (by norm_num)).contDiffAt).symm)

theorem ge_per_unfold_general {f φ : Pos → ℝ} (hf : ∀ y, 1/4 < ‖y‖ → f y = 0)
    (hφ : Periodic φ) :
    ∫ x in cell, periodize f x * φ x = ∫ x, f x * φ x := by
  have hpF : ∀ (n : latticeSub) (x : Pos),
      (fun z => Torus.periodize f z * φ z) (n +ᵥ x) = (fun z => Torus.periodize f z * φ z) x := by
    intro n x
    change periodize f ((n:Pos)+x)*φ ((n:Pos)+x) = _
    rw [add_comm (n:Pos) x,periodize_periodic f x n n.2,hφ x n n.2]
  calc ∫ x in cell, periodize f x * φ x
      = ∫ x in centeredCell, periodize f x * φ x :=
        unitCell_fundamental.setIntegral_eq centeredCell_fundamental hpF
    _ = ∫ x in centeredCell, f x * φ x :=
        setIntegral_congr_fun centeredCell_measurable
          (fun x hx => by rw [periodize_centered f hf hx])
    _ = ∫ x, f x * φ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hf0 : f x = 0 := by
          apply hf
          by_contra! h
          apply hx
          intro i
          have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          exact ⟨by linarith only [(abs_le.mp hi).1, h], by linarith only [(abs_le.mp hi).2, h]⟩
        simp [hf0]

theorem ge_periodic_integral_reflect_translate {f : Pos → ℝ} (hp : Periodic f)
    (x : Pos) : (∫ y in cell, f (x-y)) = ∫ y in cell, f y := by
  let F := fun y => f (x+y)
  have hF : Periodic F := by
    intro y k hk
    change f (x+(y+k))=f (x+y)
    rw [← add_assoc,hp _ _ hk]
  have he := gb_cell_reflect hF
  change (∫ y in cell, F (-y)) = ∫ y in cell,F y at he
  simpa only [F,sub_eq_add_neg] using he.trans (gc_cell_add hp x)

theorem ge_torus_smooth_lap (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x : Pos) :
    laplacian (smoothGreen .torus a) x = 4*Real.pi*(1-periodize (nu a) x) := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  let G := torusGreen
  let K := periodize (nu a)
  let W := periodize (laplacian (nu a))
  let ψ := fun y : Pos => K (x-y)
  have hG : Periodic G := gb_torusGreen_spec.periodic
  have hK : Periodic K := fun y k hk => periodize_periodic _ y k hk
  have hW : Periodic W := fun y k hk => periodize_periodic _ y k hk
  have hKc := ge_perNu_smooth a ha ha'
  have hψc : ContDiff ℝ (⊤ : ℕ∞) ψ := hKc.comp (contDiff_const.sub contDiff_id)
  have hψ : Periodic ψ := by
    intro y k hk
    change K (x-(y+k))=K (x-y)
    rw [show x-(y+k)=x-y+(-k) by abel,hK _ _ (latticeSub.neg_mem hk)]
  have hψΔ (y : Pos) : laplacian ψ y = W (x-y) := by
    rw [ge_lap_reflect_translate (hKc.of_le (by norm_num)) x y]
    exact ge_perNu_lap a ha ha' _
  have hψm : ∫ y in cell, ψ y = 1 := by
    rw [ge_periodic_integral_reflect_translate hK x]
    exact (periodize_integral (nu a) (fun y hy => hz _ (by linarith))).trans hm
  have hd := gb_torusGreen_spec.distribution ψ hψc hψ
  simp only [hψΔ,hψm,ψ,sub_zero] at hd
  have hL : laplacian (smoothGreen .torus a) x = ∫ y in cell, G y*W (x-y) := by
    rw [ge_smooth_eq_conv,ge_conv_lap (ge_green_locallyIntegrable _) hcomp hc,ge_conv_flip_integral]
    have hf (y : Pos) (hy : 1/4 < ‖y‖) : laplacian (nu a) y=0 :=
      ge_lap_zero_of_large hz _ (by linarith)
    have hp : Periodic (fun y => G (x-y)) := by
      intro y k hk
      change G (x-(y+k)) = G (x-y)
      rw [show x-(y+k)=x-y+(-k) by abel,hG _ _ (latticeSub.neg_mem hk)]
    change (∫ y, laplacian (nu a) y*G (x-y)) = _
    rw [← ge_per_unfold_general hf hp]
    let F := fun y => G y*W (x-y)
    have hF : Periodic F := by
      intro y k hk
      change G (y+k)*W (x-(y+k))=_
      rw [hG _ _ hk,show x-(y+k)=x-y+(-k) by abel,hW _ _ (latticeSub.neg_mem hk)]
    have he := ge_periodic_integral_reflect_translate hF x
    simpa [F,G,W,sub_sub_cancel,mul_comm] using he
  rw [hL]
  have he : (∫ y in cell,torusGreen y*(-W (x-y))) = -(∫ y in cell,G y*W (x-y)) := by
    rw [← integral_neg]
    congr 1
    funext y
    ring
  rw [he] at hd
  linarith

end ThermalChaos.GreenProofs
