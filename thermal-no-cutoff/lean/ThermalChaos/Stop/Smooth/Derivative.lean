module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Torus.SplitIdentity
public import ThermalChaos.Infra.Flow.Energy
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos ThermalChaos.GreenProofs ThermalChaos.FlowProofs MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Topology RealInnerProductSpace

theorem smooth_grad_cont {f : Pos → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (gradient f) := by
  unfold gradient
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  exact (toDual ℝ Pos).symm.continuous.comp (h1.continuous_fderiv (by norm_num))

theorem smooth_grad_norm (f : Pos → ℝ) (x : Pos) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (toDual ℝ Pos).symm.norm_map _

theorem smooth_trap_far (ω a : ℝ) (ha : 0 < a) {x : Pos} (hx : 2*a < ‖x‖) :
    smoothGreen (.trap ω) a x=invRadius x := by
  have hx' : x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < 2*a).trans hx)
  have h := (gd_euclidH_facts a ha x).2.2 hx.le
  rw [euclidH,if_neg hx',sub_eq_zero] at h
  exact h.symm

theorem smooth_global_bounds (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Pos, |smoothGreen g a x| ≤ B ∧ ‖gradient (smoothGreen g a) x‖ ≤ B := by
  have hc := (ge_smooth g hg a ha).continuous
  have hd := smooth_grad_cont (ge_smooth g hg a ha)
  let R := max 1 (2*a+1)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Pos) R).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Pos) R).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 1 (max B D),lt_of_lt_of_le one_pos (le_max_left _ _),fun x=>?_⟩
  have hb : B ≤ max 1 (max B D) := (le_max_left _ _).trans (le_max_right _ _)
  have hdb : D ≤ max 1 (max B D) := (le_max_right _ _).trans (le_max_right _ _)
  cases g with
  | torus =>
    obtain ⟨hk,hz⟩ := gc_nearRep x
    have hmem : nearRepresentative x ∈ Metric.closedBall (0:Pos) R := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hz.trans ((by norm_num : (9:ℝ)/10 ≤ 1).trans (le_max_left _ _))
    have hp := ge_smooth_periodic a (nearRepresentative x) (x-nearRepresentative x) hk
    have hg' := gc_gradient_periodic (ge_smooth_periodic a) (nearRepresentative x) (x-nearRepresentative x) hk
    rw [show nearRepresentative x+(x-nearRepresentative x)=x by abel] at hp hg'
    rw [hp,hg']
    exact ⟨(show |smoothGreen _ _ _| ≤ B by simpa only [Real.norm_eq_abs] using hB _ hmem).trans hb,(hD _ hmem).trans hdb⟩
  | trap ω =>
    by_cases hx : ‖x‖ ≤ R
    · have hmem : x ∈ Metric.closedBall (0:Pos) R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
      exact ⟨(show |smoothGreen _ _ _| ≤ B by simpa only [Real.norm_eq_abs] using hB _ hmem).trans hb,(hD _ hmem).trans hdb⟩
    · have h1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans (le_of_not_ge hx)
      have h2 : 2*a < ‖x‖ := by linarith [le_max_right 1 (2*a+1),lt_of_not_ge hx]
      have hEq : smoothGreen (.trap ω) a =ᶠ[𝓝 x] invRadius := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with y hy
        exact smooth_trap_far ω a ha hy
      rw [hEq.eq_of_nhds,hEq.gradient_eq,gc_invRadius_gradient (norm_pos_iff.mp (by linarith))]
      have hi : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hn : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      have he : ‖(-(‖x‖⁻¹ ^ 3)) • x‖ = ‖x‖⁻¹ ^ 2 := by
        rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (pow_nonneg hn _)]
        field_simp
      rw [invRadius,abs_of_nonneg hn,he]
      exact ⟨hi.trans (le_max_left _ _),(by nlinarith [mul_nonneg hn (sub_nonneg.mpr hi)] : ‖x‖⁻¹ ^ 2 ≤ 1).trans (le_max_left _ _)⟩

set_option backward.isDefEq.respectTransparency false in
theorem smoothRowPotential_gradient (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (x : Pos) :
    HasGradientAt (smoothRowPotential g a ρ)
      (∫ y, gradient (smoothGreen g a) (x - y.val) ∂mu g ρ) x := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨B,hB,hbound⟩ := smooth_global_bounds g hg a ha
  let F := fun x : Pos => fun y : Position g => smoothGreen g a (x-y.val)
  let F' := fun x : Pos => fun y : Position g => fderiv ℝ (smoothGreen g a) (x-y.val)
  have hc : ContDiff ℝ 1 (smoothGreen g a) := (ge_smooth g hg a ha).of_le (by norm_num)
  have hfm (x : Pos) : AEStronglyMeasurable (F x) (mu g ρ) :=
    (hc.continuous.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
  have hdm (x : Pos) : AEStronglyMeasurable (F' x) (mu g ρ) :=
    ((hc.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable
  have hfi : Integrable (F x) (mu g ρ) := (integrable_const B).mono' (hfm x) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs];exact (hbound _).1)
  have hder : ∀ x y, ‖F' x y‖ ≤ B := fun x y => by rw [← smooth_grad_norm]; exact (hbound _).2
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := mu g ρ) (F := F) (F' := F')
    (bound := fun _ => B) (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall hfm) hfi (hdm x)
    (Eventually.of_forall fun y x' _ => hder x' y) (integrable_const B)
    (Eventually.of_forall fun y x' _ => by
      have hh := (hc.differentiable (by norm_num) (x'-y.val)).hasFDerivAt.comp x' ((hasFDerivAt_id x').sub_const y.val)
      change HasFDerivAt (fun z : Pos => smoothGreen g a (z-y.val)) (fderiv ℝ (smoothGreen g a) (x'-y.val)) x'
      convert hh using 1 <;> simp [Function.comp_def]
      )
  have hEq : (toDual ℝ Pos) (∫ y, gradient (smoothGreen g a) (x-y.val) ∂mu g ρ) =
      ∫ y, F' x y ∂mu g ρ := by
    change (toDual ℝ Pos).toLinearIsometry (∫ y, gradient (smoothGreen g a) (x-y.val) ∂mu g ρ) = _
    rw [← (toDual ℝ Pos).toLinearIsometry.integral_comp_comm]
    congr 1
    funext y
    change (toDual ℝ Pos) ((toDual ℝ Pos).symm (fderiv ℝ (smoothGreen g a) (x-y.val))) = _
    exact (toDual ℝ Pos).apply_symm_apply _
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [hEq]
  exact hD

theorem smooth_wrap_pair (g : Geometry) (a : ℝ) (x y : Pos) :
    smoothGreen g a ((wrap g x).val-(wrap g y).val)=smoothGreen g a (x-y) := by
  cases g with
  | trap ω => rfl
  | torus =>
    change smoothGreen .torus a (wrapVec x-wrapVec y)=_
    rw [show wrapVec x-wrapVec y=(x-y)+(wrapVec x-x-(wrapVec y-y)) by abel]
    exact ge_smooth_periodic a _ _ (latticeSub.sub_mem (fc_wrap_shift x) (fc_wrap_shift y))

theorem smooth_row_periodic (a : ℝ) (ρ : Position .torus → ℝ) :
    Periodic (smoothRowPotential .torus a ρ) := by
  intro x k hk
  unfold smoothRowPotential
  congr 1
  funext y
  rw [show x+k-y.val=x-y.val+k by abel,ge_smooth_periodic a _ _ hk]

theorem smooth_row_wrap (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (x : Pos) :
    smoothRowPotential g a ρ (wrap g x).val = smoothRowPotential g a ρ x := by
  cases g with
  | trap ω => rfl
  | torus =>
    change smoothRowPotential .torus a ρ (wrapVec x)=_
    have h := smooth_row_periodic a ρ x (wrapVec x-x) (fc_wrap_shift x)
    rw [show x+(wrapVec x-x)=wrapVec x by abel] at h
    exact h

theorem smooth_grad_wrap_pair (g : Geometry) (a : ℝ) (x y : Pos) :
    gradient (smoothGreen g a) ((wrap g x).val-(wrap g y).val)=gradient (smoothGreen g a) (x-y) := by
  cases g with
  | trap ω => rfl
  | torus =>
    change gradient (smoothGreen .torus a) (wrapVec x-wrapVec y)=_
    rw [show wrapVec x-wrapVec y=(x-y)+(wrapVec x-x-(wrapVec y-y)) by abel]
    exact gc_gradient_periodic (ge_smooth_periodic a) _ _ (latticeSub.sub_mem (fc_wrap_shift x) (fc_wrap_shift y))

theorem smooth_grad_row_wrap (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) (x : Pos) :
    gradient (smoothRowPotential g a ρ) (wrap g x).val = gradient (smoothRowPotential g a ρ) x := by
  cases g with
  | trap ω => rfl
  | torus =>
    change gradient (smoothRowPotential .torus a ρ) (wrapVec x)=_
    have h := gc_gradient_periodic (smooth_row_periodic a ρ) x (wrapVec x-x) (fc_wrap_shift x)
    rw [show x+(wrapVec x-x)=wrapVec x by abel] at h
    exact h

theorem lvalLift_liveFlow (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Z : Config g N) (t : ℝ) :
    LvalLift g a ρ (liveLift g s t Z) = Lval g a ρ (configPos (liveFlow g s t Z)) := rfl



theorem lvalLift_unwrapped (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (Y : LiftConfig N) :
    LvalLift g a ρ Y =
      q N * ∑ i, ∑ j ∈ Finset.Ioi i,
        (smoothGreen g a ((Y i).1-(Y j).1) - smoothRowPotential g a ρ (Y i).1 -
          smoothRowPotential g a ρ (Y j).1 + ∫ z, smoothRowPotential g a ρ z.val ∂mu g ρ) := by
  unfold LvalLift Lval Bkernel centered
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change smoothGreen g a ((wrap g (Y i).1).val-(wrap g (Y j).1).val) -
    smoothRowPotential g a ρ (wrap g (Y i).1).val -
    smoothRowPotential g a ρ (wrap g (Y j).1).val + _ = _
  rw [smooth_wrap_pair g a,smooth_row_wrap g a ρ,smooth_row_wrap g a ρ]
  rfl

theorem ldotLift_unwrapped (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (Y : LiftConfig N) :
    Ldot g a ρ (projectConfig g Y) =
      q N*∑ i,∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        inner ℝ (gradient (smoothGreen g a) ((Y i).1-(Y j).1) -
          gradient (smoothRowPotential g a ρ) (Y i).1) (Y i).2 := by
  unfold Ldot dLvec
  simp only [real_inner_smul_left,sum_inner,←Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change inner ℝ (gradient (smoothGreen g a) ((wrap g (Y i).1).val-(wrap g (Y j).1).val) -
    gradient (smoothRowPotential g a ρ) (wrap g (Y i).1).val) (Y i).2 = _
  rw [smooth_grad_wrap_pair,smooth_grad_row_wrap]

theorem ldot_pair_algebra (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a)
    (ρ : Position g → ℝ) {N : ℕ} (Y : LiftConfig N) :
    q N*∑ i,∑ j ∈ Finset.Ioi i,
      (inner ℝ (gradient (smoothGreen g a) ((Y i).1-(Y j).1)) ((Y i).2-(Y j).2) -
        inner ℝ (gradient (smoothRowPotential g a ρ) (Y i).1) (Y i).2 -
        inner ℝ (gradient (smoothRowPotential g a ρ) (Y j).1) (Y j).2) =
      Ldot g a ρ (projectConfig g Y) := by
  rw [ldotLift_unwrapped,fc_ordered_pairs]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hev (x : Pos) : smoothGreen g a (-x)=smoothGreen g a x := ge_smooth_even g hg a ha x
  have ho := fc_gradient_odd_of_even hev ((Y i).1-(Y j).1)
      ((ge_smooth g hg a ha).differentiable (by norm_num) _)
  rw [neg_sub] at ho
  rw [ho,inner_sub_right,inner_sub_left,inner_sub_left,inner_neg_left]
  ring

theorem L_derivative_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) (t : ℝ) (ht : 0 ≤ t) (hs : survives g s t Z) :
    HasDerivWithinAt (fun u => LvalLift g a ρ (liveLift g s u Z))
      (Ldot g a ρ (liveFlow g s t Z)) (Ici t) t := by
  obtain ⟨_,S,htS,γ,hγ⟩ := hs
  let T := (t+S)/2
  have htT : t<T := by dsimp [T]; linarith
  have hTS : T<S := by dsimp [T]; linarith
  have htr := fb_trajectory_restrict g hg s N Z T (ht.trans_lt htT) ⟨ht.trans htT.le,S,hTS,γ,hγ⟩
  let Y := liveLift g s t Z
  have hpos (i : Fin N) : HasDerivWithinAt (fun u => (liveLift g s u Z i).1) (Y i).2 (Icc 0 T) t :=
    (hasDerivWithinAt_pi.mp (htr.2.2.2 t ⟨ht,htT.le⟩).2 i).fst
  have hpair (i j : Fin N) :
      HasDerivWithinAt (fun u=>smoothGreen g a ((liveLift g s u Z i).1-(liveLift g s u Z j).1))
        (inner ℝ (gradient (smoothGreen g a) ((Y i).1-(Y j).1)) ((Y i).2-(Y j).2)) (Icc 0 T) t := by
    have h := ((ge_smooth g hg a ha).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivWithinAt t ((hpos i).sub (hpos j))
    rw [← inner_gradient_left] at h
    exact h
  have hrow (i : Fin N) :
      HasDerivWithinAt (fun u=>smoothRowPotential g a ρ (liveLift g s u Z i).1)
        (inner ℝ (gradient (smoothRowPotential g a ρ) (Y i).1) (Y i).2) (Icc 0 T) t := by
    have h := (smoothRowPotential_gradient g hg Cρ a hCρ ha ρ hρ (Y i).1)
    have hd := h.hasFDerivAt.comp_hasDerivWithinAt t (hpos i)
    rw [h.gradient]
    exact hd
  have hd := (HasDerivWithinAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u:=Finset.Ioi i) fun j _ => (((hpair i j).sub (hrow i)).sub (hrow j)).add_const
      (∫ z, smoothRowPotential g a ρ z.val ∂mu g ρ)).const_mul (q N)
  rw [ldot_pair_algebra g hg a ha ρ Y] at hd
  have he : (fun u=>LvalLift g a ρ (liveLift g s u Z)) = _ := funext fun u=>lvalLift_unwrapped g a ρ _
  have hd' : HasDerivWithinAt (fun u=>LvalLift g a ρ (liveLift g s u Z))
      (Ldot g a ρ (projectConfig g Y)) (Icc 0 T) t := by
    rw [he]
    convert hd using 1
  clear hd
  have h' := hd'.mono (Icc_subset_Icc ht le_rfl : Icc t T ⊆ Icc 0 T)
  have hset : Icc t T =ᶠ[𝓝 t] Ici t := by
    filter_upwards [Iio_mem_nhds htT] with u hu
    exact ⟨fun h=>h.1,fun h=>⟨h,hu.le⟩⟩
  exact (hasDerivWithinAt_congr_set hset).mp h'

theorem row_gradient_continuous (g : Geometry) (hg : ValidGeometry g) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Continuous (gradient (smoothRowPotential g a ρ)) := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨B,hB,hbound⟩ := smooth_global_bounds g hg a ha
  have hc := smooth_grad_cont (ge_smooth g hg a ha)
  rw [gradient_eq (smoothRowPotential_gradient g hg Cρ a hCρ ha ρ hρ)]
  exact continuous_of_dominated (bound := fun _ => B)
    (fun x => (hc.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => (hbound _).2) (integrable_const B)
    (Eventually.of_forall fun y => hc.comp (continuous_id.sub continuous_const))

end ThermalChaos.StopSmoothProofs
