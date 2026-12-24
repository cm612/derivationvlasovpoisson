module
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Setting.EquilibriumDefs
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.MeasureTheory.Function.Floor

/-! Pointwise Coulomb force bounds and integrability of the singular powers. -/
@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal

-- The radial derivative is copied from Part C, RegKernel.lean.
theorem gc_rpow_norm_sq_neg_half (y : Pos) : (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖y‖⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
  norm_num
  exact Real.rpow_neg_one _

theorem gc_hasFDerivAt_invRadius {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt invRadius (InnerProductSpace.toDual ℝ Pos (-(‖x‖⁻¹ ^ 3) • x)) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := ((hasStrictFDerivAt_norm_sq x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hsq)).hasFDerivAt
  have hP : (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ‖x‖⁻¹ ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp [zpow_neg, inv_pow]
  convert h using 1
  · funext y
    exact (gc_rpow_norm_sq_neg_half y).symm
  · ext v
    rw [hP]
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    ring

theorem gc_invRadius_gradient {x : Pos} (hx : x ≠ 0) :
    gradient invRadius x = (-(‖x‖⁻¹ ^ 3)) • x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (gc_hasFDerivAt_invRadius hx)).gradient

theorem gc_trap_bounds (x : Pos) (hx : x ≠ 0) :
    gradient invRadius x = (-(‖x‖⁻¹ ^ 3)) • x ∧
      ‖fderiv ℝ (gradient invRadius) x‖ ≤ 4 * ‖x‖⁻¹ ^ 3 := by
  refine ⟨gc_invRadius_gradient hx,?_⟩
  have hev : gradient invRadius =ᶠ[𝓝 x] fun y => (-(‖y‖⁻¹ ^ 3)) • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact gc_invRadius_gradient hy
  have hF := (((gc_hasFDerivAt_invRadius hx).pow 3).neg).smul (hasFDerivAt_id x)
  change HasFDerivAt (fun y => (-(‖y‖⁻¹^3)) • y) _ x at hF
  rw [hev.fderiv_eq,hF.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  simp [InnerProductSpace.toDual_apply_apply,smul_eq_mul,nsmul_eq_mul]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hI : |inner ℝ x v| ≤ ‖x‖*‖v‖ := abs_real_inner_le_norm x v
  have hpos : 0 ≤ 3*(‖x‖^2)⁻¹*(‖x‖^3)⁻¹*‖x‖ := by positivity
  have h3 := mul_le_mul_of_nonneg_left hI hpos
  have h5 : 3*(‖x‖^2)⁻¹*(‖x‖^3)⁻¹*‖x‖*(‖x‖*‖v‖) =
      3*(‖x‖^3)⁻¹*‖v‖ := by field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_smul,norm_smul]
  simp only [Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,abs_norm,
    abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  simp only [invRadius,abs_inv,abs_norm,inv_pow]
  nlinarith [h3,h5]


private def gcShiftCell (a : Pos) : Set Pos := {x | ∀ i, x i ∈ Ico (a i) (a i+1)}

private theorem gcShiftCell_fundamental (a : Pos) : IsAddFundamentalDomain latticeSub (gcShiftCell a) volume :=
  box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
    (fun i t => exists_unique_shift_Ico (a i) (a i+1) t rfl)

private theorem gc_shift_preimage (a : Pos) : (fun x : Pos => a+x) ⁻¹' gcShiftCell a = cell := by
  ext x
  simp only [gcShiftCell,cell,mem_preimage,mem_setOf_eq,PiLp.add_apply,mem_Ico]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem gc_cell_add {F : Pos → ℝ} (hF : Periodic F) (a : Pos) :
    ∫ x in cell,F (a+x) = ∫ x in cell,F x := by
  have h := (measurePreserving_add_left (volume : Measure Pos) a).setIntegral_preimage_emb
    (Homeomorph.addLeft a).measurableEmbedding F (gcShiftCell a)
  change (∫ x in (fun x : Pos => a+x) ⁻¹' gcShiftCell a,F (a+x)) = ∫ x in gcShiftCell a,F x at h
  rw [gc_shift_preimage] at h
  exact h.trans ((gcShiftCell_fundamental a).setIntegral_eq unitCell_fundamental
    (fun k x => by change F ((k:Pos)+x) = F x; rw [add_comm]; exact hF x k k.2))

theorem gc_cell_add_integrable {F : Pos → ℝ} (hp : Periodic F) (hi : IntegrableOn F cell) (a : Pos) :
    IntegrableOn (fun x => F (a+x)) cell := by
  have h := (unitCell_fundamental.integrableOn_iff (gcShiftCell_fundamental a)
    (fun k x => by change F ((k:Pos)+x) = F x; rw [add_comm]; exact hp x k k.2)).mp hi
  have hh := ((measurePreserving_add_left (volume : Measure Pos) a).integrableOn_comp_preimage
    (Homeomorph.addLeft a).measurableEmbedding).mpr h
  change IntegrableOn (fun x => F (a+x)) ((fun x : Pos => a+x) ⁻¹' gcShiftCell a) at hh
  rw [gc_shift_preimage] at hh
  exact hh

theorem gc_cell_translate {F : Pos → ℝ} (hF : Periodic F) (hi : IntegrableOn F cell) (x : Pos) :
    ∫ y, F (x - y.val) ∂(positionMeasure .torus) = ∫ y in cell, F y := by
  let G : Pos → ℝ := fun y => F (x+y)
  have hG : Periodic G := by
    intro y k hk
    change F (x+(y+k)) = F (x+y)
    rw [← add_assoc,hF _ _ hk]
  change (∫ y : ↥cell, F (x-y.val) ∂volume.comap Subtype.val) = _
  have hmap := (MeasurableEmbedding.subtypeVal unitCell_measurable).integral_map
    (μ := (volume : Measure Pos).comap (Subtype.val : ↥cell → Pos)) (fun y : Pos => F (x-y))
  rw [map_comap_subtypeVal unitCell_measurable] at hmap
  rw [← hmap]
  change (∫ y in cell, F (x-y)) = _
  simp_rw [sub_eq_add_neg]
  exact (gb_cell_reflect hG).trans (gc_cell_add hF x)


theorem gc_fderiv_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Pos → E} (hF : ∀ x k, k ∈ lattice → F (x+k) = F x) (x k : Pos) (hk : k ∈ lattice) :
    fderiv ℝ F (x+k) = fderiv ℝ F x := by
  rw [← fderiv_comp_add_right k]
  exact congrArg (fun f : Pos → E => fderiv ℝ f x) (funext fun z => hF z k hk)

theorem gc_gradient_periodic {F : Pos → ℝ} (hF : Periodic F) (x k : Pos) (hk : k ∈ lattice) :
    gradient F (x+k) = gradient F x := by
  unfold gradient
  rw [gc_fderiv_periodic hF x k hk]

theorem gc_gradient_smooth {F : Pos → ℝ} {s : Set Pos} (hs : IsOpen s)
    (hF : ContDiffOn ℝ 2 F s) : ContDiffOn ℝ 1 (gradient F) s := by
  exact ((InnerProductSpace.toDual ℝ Pos).symm.contDiff.contDiffOn).comp
    (hF.fderiv_of_isOpen hs (by norm_num)) (mapsTo_univ _ _)

theorem gc_invRadius_smooth : ContDiffOn ℝ 2 invRadius ({0} : Set Pos)ᶜ := by
  intro x hx
  exact ((contDiffAt_id.norm ℝ (show x ≠ 0 from hx)).inv
    (norm_ne_zero_iff.mpr (show x ≠ 0 from hx))).contDiffWithinAt

theorem gc_nearRep (x : Pos) :
    x-nearRepresentative x ∈ lattice ∧ ‖nearRepresentative x‖ ≤ 9/10 := by
  let z := nearRepresentative x
  have hz (i : Fin 3) : z i = x i - ⌊x i+1/2⌋ := rfl
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨⌊x i+1/2⌋,?_⟩
    change x i-z i = _
    rw [hz]
    ring
  · change ‖z‖ ≤ _
    rw [EuclideanSpace.norm_eq,Real.sqrt_le_left (by norm_num)]
    have hc (i : Fin 3) : ‖z i‖^2 ≤ 1/4 := by
      rw [hz,Real.norm_eq_abs]
      have hh : |x i - (⌊x i+1/2⌋:ℝ)| ≤ 1/2 := by
        apply abs_le.mpr
        constructor <;> linarith [Int.floor_le (x i+1/2),Int.lt_floor_add_one (x i+1/2)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (by norm_num)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    linarith

theorem gc_rpow_inv_two (r : ℝ) (hr : 0 ≤ r) : r⁻¹^2 = r^(-2:ℝ) := by
  rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hr,Real.rpow_two,inv_pow]

theorem gc_rpow_inv_three (r : ℝ) (hr : 0 ≤ r) : r⁻¹^3 = r^(-3:ℝ) := by
  rw [show (-3:ℝ) = -(3:ℝ) by norm_num,Real.rpow_neg hr]
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow]

theorem gc_torus_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∉ lattice,
      -C ≤ torusGreen x ∧ |torusGreen x| ≤ C * (1 + (distance .torus x 0)⁻¹) ∧
      ‖gradient torusGreen x‖ ≤ C * (1 + (distance .torus x 0) ^ (-2 : ℝ)) ∧
      ‖fderiv ℝ (gradient torusGreen) x‖ ≤ C * (1 + (distance .torus x 0) ^ (-3 : ℝ)) := by
  have hG := gb_torusGreen_spec
  have hGs : ContDiffOn ℝ 2 torusGreen latticeᶜ := hG.smooth.of_le (by norm_num)
  have hGg := gc_gradient_smooth gb_lattice_closed.isOpen_compl hGs
  have hGh := hGg.fderiv_of_isOpen gb_lattice_closed.isOpen_compl (m := 0) (by norm_num)
  obtain ⟨r,hr,hr',h,hh,hnear⟩ := hG.singular
  have hh2 : ContDiff ℝ 2 h := hh.of_le (by norm_num)
  have hhg := gc_gradient_smooth isOpen_univ hh2.contDiffOn
  have hhh := hhg.fderiv_of_isOpen isOpen_univ (m := 0) (by norm_num)
  let K := Metric.closedBall (0:Pos) (9/10)
  have hK : IsCompact K := isCompact_closedBall _ _
  let Kfar := K ∩ {x : Pos | r/2 ≤ ‖x‖}
  have hKf : IsCompact Kfar := hK.inter_right (isClosed_le continuous_const continuous_norm)
  have hKfsub : Kfar ⊆ latticeᶜ := by
    intro x hx hl
    have hn : ‖x‖ ≤ 9/10 := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hx.1
    have hx0 : x ≠ 0 := by intro he; subst x; have := hx.2; simp at this; linarith
    linarith [lattice_norm_ge x hl hx0]
  let A (x : Pos) := ‖h x‖+‖gradient h x‖+‖fderiv ℝ (gradient h) x‖
  let B (x : Pos) := ‖torusGreen x‖+‖gradient torusGreen x‖+‖fderiv ℝ (gradient torusGreen) x‖
  have hAc : Continuous A :=
    (hh2.continuous.norm.add ((continuousOn_univ.mp hhg.continuousOn).norm)).add
      ((continuousOn_univ.mp hhh.continuousOn).norm)
  have hBc : ContinuousOn B Kfar :=
    ((hGs.continuousOn.norm.add hGg.continuousOn.norm).add hGh.continuousOn.norm).mono hKfsub
  obtain ⟨Ca,hCa⟩ := hK.exists_bound_of_continuousOn hAc.continuousOn
  obtain ⟨Cb,hCb⟩ := hKf.exists_bound_of_continuousOn hBc
  let C := 5+max Ca 0+max Cb 0
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 4 ≤ C := by dsimp [C]; linarith [le_max_right Ca 0,le_max_right Cb 0]
  refine ⟨C,hC,fun x hx => ?_⟩
  let z := nearRepresentative x
  obtain ⟨hk,hzn⟩ := gc_nearRep x
  have hzk : z+(x-z) = x := by abel
  have hz0 : z ≠ 0 := fun h0 => hx (by simpa [z,h0] using hk)
  have hzpos := norm_pos_iff.mpr hz0
  have hzK : z ∈ K := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hzn
  have hdist : distance .torus x 0 = ‖z‖ := by simp [distance,z]
  have he1 : torusGreen x = torusGreen z := by rw [← hzk,hG.periodic _ _ hk]
  have he2 : gradient torusGreen x = gradient torusGreen z := by
    rw [← hzk,gc_gradient_periodic hG.periodic _ _ hk]
  have he3 : fderiv ℝ (gradient torusGreen) x = fderiv ℝ (gradient torusGreen) z := by
    rw [← hzk,gc_fderiv_periodic (gc_gradient_periodic hG.periodic) _ _ hk]
  rw [he1,he2,he3,hdist,← gc_rpow_inv_two _ (norm_nonneg z),← gc_rpow_inv_three _ (norm_nonneg z)]
  have hR0 : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  by_cases hsmall : ‖z‖ < r/2
  · have hsmall' : ‖z‖ < r := by linarith
    have hn : torusGreen z = invRadius z+h z := hnear z hzpos hsmall'
    have hGnear : torusGreen =ᶠ[𝓝 z] (fun y => invRadius y+h y) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsmall',
        (isOpen_lt continuous_const continuous_norm).mem_nhds hzpos] with y hy hy'
      exact hnear y hy' hy
    have hgradNear : ∀ y, 0 < ‖y‖ → ‖y‖ < r → gradient torusGreen y = gradient invRadius y+gradient h y := by
      intro y hy hy'
      have he : torusGreen =ᶠ[𝓝 y] (fun q => invRadius q+h q) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy',
          (isOpen_lt continuous_const continuous_norm).mem_nhds hy] with q hq hq'
        exact hnear q hq' hq
      rw [he.gradient_eq]
      unfold gradient
      change (toDual ℝ Pos).symm (fderiv ℝ (invRadius+h) y) = _
      rw [fderiv_add (gc_hasFDerivAt_invRadius (norm_pos_iff.mp hy)).differentiableAt (hh2.differentiable (by norm_num) y),map_add]
    have heG := hgradNear z hzpos hsmall'
    have heGnear : gradient torusGreen =ᶠ[𝓝 z] fun y => gradient invRadius y+gradient h y := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsmall',
        (isOpen_lt continuous_const continuous_norm).mem_nhds hzpos] with y hy hy'
      exact hgradNear y hy' hy
    have hdi : DifferentiableAt ℝ (gradient invRadius) z :=
      ((gc_gradient_smooth isOpen_compl_singleton gc_invRadius_smooth).differentiableOn (by norm_num) z hz0).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz0)
    have hdh : DifferentiableAt ℝ (gradient h) z :=
      ((contDiffOn_univ.mp hhg).differentiable (by norm_num) z)
    have heH : fderiv ℝ (gradient torusGreen) z =
        fderiv ℝ (gradient invRadius) z+fderiv ℝ (gradient h) z := heGnear.fderiv_eq.trans (fderiv_add hdi hdh)
    have hA := hCa z hzK
    have hAa : 0 ≤ A z := by unfold A; positivity
    rw [Real.norm_of_nonneg hAa] at hA
    have h₀ : ‖h z‖ ≤ C := by dsimp [A,C] at *; linarith [norm_nonneg (gradient h z),norm_nonneg (fderiv ℝ (gradient h) z),le_max_left Ca 0,le_max_right Cb 0]
    have h₁ : ‖gradient h z‖ ≤ C := by dsimp [A,C] at *; linarith [abs_nonneg (h z),norm_nonneg (fderiv ℝ (gradient h) z),le_max_left Ca 0,le_max_right Cb 0]
    have h₂ : ‖fderiv ℝ (gradient h) z‖ ≤ C := by dsimp [A,C] at *; linarith [abs_nonneg (h z),norm_nonneg (gradient h z),le_max_left Ca 0,le_max_right Cb 0]
    have hGi : ‖gradient invRadius z‖ = ‖z‖⁻¹^2 := by
      rw [gc_invRadius_gradient hz0,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
      field_simp
    refine ⟨?_,?_,?_,?_⟩
    · rw [hn]
      have h0' : -C ≤ h z := (abs_le.mp (by simpa only [Real.norm_eq_abs] using h₀)).1
      unfold invRadius
      linarith
    · rw [hn]
      have hN : ‖invRadius z‖ = ‖z‖⁻¹ := Real.norm_of_nonneg hR0
      have hh' := norm_add_le (invRadius z) (h z)
      rw [hN] at hh'
      rw [← Real.norm_eq_abs]
      nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) hR0]
    · rw [heG]
      have h := norm_add_le (gradient invRadius z) (gradient h z)
      rw [hGi] at h
      nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (sq_nonneg (‖z‖⁻¹))]
    · rw [heH]
      have h := (norm_add_le _ _).trans (add_le_add (gc_trap_bounds z hz0).2 h₂)
      nlinarith [mul_nonneg (show 0 ≤ C-4 by linarith) (pow_nonneg hR0 3)]
  · have hzfar : z ∈ Kfar := ⟨hzK,le_of_not_gt hsmall⟩
    have hB := hCb z hzfar
    have hB0 : 0 ≤ B z := by unfold B; positivity
    rw [Real.norm_of_nonneg hB0] at hB
    have h₀ : ‖torusGreen z‖ ≤ C := by dsimp [B,C] at *; linarith [norm_nonneg (gradient torusGreen z),norm_nonneg (fderiv ℝ (gradient torusGreen) z),le_max_right Ca 0,le_max_left Cb 0]
    have h₁ : ‖gradient torusGreen z‖ ≤ C := by dsimp [B,C] at *; linarith [abs_nonneg (torusGreen z),norm_nonneg (fderiv ℝ (gradient torusGreen) z),le_max_right Ca 0,le_max_left Cb 0]
    have h₂ : ‖fderiv ℝ (gradient torusGreen) z‖ ≤ C := by dsimp [B,C] at *; linarith [abs_nonneg (torusGreen z),norm_nonneg (gradient torusGreen z),le_max_right Ca 0,le_max_left Cb 0]
    have h0' := abs_le.mp (show |torusGreen z| ≤ C from h₀)
    have h1 : 1 ≤ 1+‖z‖⁻¹ := by linarith
    have h2 : 1 ≤ 1+‖z‖⁻¹^2 := by linarith [sq_nonneg (‖z‖⁻¹)]
    have h3 : 1 ≤ 1+‖z‖⁻¹^3 := by linarith [pow_nonneg hR0 3]
    exact ⟨h0'.1,(by simpa only [Real.norm_eq_abs] using h₀ : |torusGreen z| ≤ C).trans (le_mul_of_one_le_right hC.le h1),
      h₁.trans (le_mul_of_one_le_right hC.le h2),h₂.trans (le_mul_of_one_le_right hC.le h3)⟩



theorem gc_nearRep_periodic (x k : Pos) (hk : k ∈ lattice) :
    nearRepresentative (x+k) = nearRepresentative x := by
  ext i
  obtain ⟨n,hn⟩ := hk i
  change x i+k i-(⌊x i+k i+1/2⌋:ℝ) = x i-(⌊x i+1/2⌋:ℝ)
  rw [hn,show x i+(n:ℝ)+1/2 = x i+1/2+n by ring,Int.floor_add_intCast,Int.cast_add]
  ring

theorem gc_nearRep_centered (x : Pos) (hx : x ∈ centeredCell) :
    nearRepresentative x = x := by
  ext i
  have hi := hx i
  have hfloor : ⌊x i+1/2⌋ = 0 := Int.floor_eq_iff.mpr (by constructor <;> linarith [hi.1,hi.2])
  change x i-(⌊x i+1/2⌋:ℝ) = x i
  rw [hfloor,Int.cast_zero,sub_zero]

theorem gc_nearRep_measurable : Measurable nearRepresentative := by
  unfold nearRepresentative
  apply (@PiLp.continuous_toLp 2 (Fin 3) (fun _ => ℝ) _).measurable.comp
  apply measurable_pi_lambda
  intro i
  have hi : Measurable (fun x : Pos => x i) := by fun_prop
  have hf : Measurable (fun x : Pos => ⌊x i+1/2⌋) := Int.measurable_floor.comp (hi.add measurable_const)
  exact hi.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp hf)

noncomputable def gcPositionPower (g : Geometry) (s : ℝ) (z : Pos) : ℝ := (distance g z 0)^(-s)

theorem gc_positionPower_meas (g : Geometry) (s : ℝ) (hs : s = 1 ∨ s = 2) : Measurable (gcPositionPower g s) := by
  have h : Measurable (fun z => distance g z 0) := by
    cases g with
    | torus =>
      change Measurable (fun z : Pos => ‖nearRepresentative (z-0)‖)
      simp only [sub_zero]
      exact gc_nearRep_measurable.norm
    | trap ω =>
      change Measurable (fun z : Pos => ‖z-0‖)
      simp only [sub_zero]
      exact continuous_norm.measurable
  have h0 (x : Pos) : 0 ≤ distance g x 0 := by cases g <;> unfold distance <;> positivity
  rcases hs with rfl|rfl
  · have he : gcPositionPower g 1 = fun z => (distance g z 0)⁻¹ := by
      funext z
      unfold gcPositionPower
      rw [Real.rpow_neg_one]
    rw [he]
    exact h.inv
  · have he : (fun z => (distance g z 0)⁻¹^2) = gcPositionPower g 2 := funext fun z =>
      gc_rpow_inv_two _ (h0 z)
    rw [← he]
    exact h.inv.pow_const 2

theorem gc_positionPower_periodic (s : ℝ) : Periodic (gcPositionPower .torus s) := by
  intro z k hk
  simp only [gcPositionPower,distance,sub_zero,gc_nearRep_periodic z k hk]

theorem gc_power_torus_cell (s : ℝ) (hs : s < 3) : IntegrableOn (gcPositionPower .torus s) cell := by
  have hp := gc_positionPower_periodic s
  apply (unitCell_fundamental.integrableOn_iff centeredCell_fundamental
    (fun k x => by change gcPositionPower .torus s ((k:Pos)+x) = gcPositionPower .torus s x; rw [add_comm]; exact hp x k k.2)).mpr
  have hi : IntegrableOn (fun z : Pos => ‖z‖^(-s)) (Metric.ball 0 1) :=
    CoulombCutoff.integrableOn_rpow_norm_ball hs one_pos
  have hsub : centeredCell ⊆ Metric.ball (0:Pos) 1 := by
    intro y hy
    rw [Metric.mem_ball,dist_zero_right]
    have hn := (gc_nearRep y).2
    rw [gc_nearRep_centered y hy] at hn
    linarith
  exact (hi.mono_set hsub).congr_fun (fun x hx => by simp [gcPositionPower,distance,gc_nearRep_centered x hx]) centeredCell_measurable

private theorem gc_torus_row_integrable (s : ℝ) (hs : s < 3) (x : Pos) :
    Integrable (fun y : Position .torus => gcPositionPower .torus s (x-y.val)) (positionMeasure .torus) := by
  let F := gcPositionPower .torus s
  let G := fun y => F (x+y)
  have hF := gc_positionPower_periodic s
  have hG : Periodic G := by
    intro y k hk
    change F (x+(y+k)) = F (x+y)
    rw [← add_assoc]
    exact hF _ _ hk
  have hi := gb_cell_reflect_integrable hG (gc_cell_add_integrable hF (gc_power_torus_cell s hs) x)
  have hmap : Integrable (fun y : Pos => F (x-y)) ((volume : Measure Pos).restrict cell) := by
    change Integrable (fun y => G (-y)) (volume.restrict cell) at hi
    simpa only [G,sub_eq_add_neg] using hi
  rw [← map_comap_subtypeVal unitCell_measurable,(MeasurableEmbedding.subtypeVal unitCell_measurable).integrable_map_iff] at hmap
  exact hmap

private noncomputable def gcTrapNear (s : ℝ) : Pos → ℝ :=
  (Metric.ball (0:Pos) 1).indicator (fun z => ‖z‖^(-s))

private theorem gc_trapNear_integrable (s : ℝ) (hs : s < 3) : Integrable (gcTrapNear s) :=
  (integrable_indicator_iff measurableSet_ball).mpr (CoulombCutoff.integrableOn_rpow_norm_ball hs one_pos)


private theorem gc_trapNear_row (s : ℝ) (hs : s < 3) (ω : ℝ) (x : Pos) :
    Integrable (fun y : Position (.trap ω) => gcTrapNear s (x-y.val)) (positionMeasure (.trap ω)) ∧
      (∫ y : Position (.trap ω), gcTrapNear s (x-y.val) ∂positionMeasure (.trap ω)) = ∫ z, gcTrapNear s z := by
  have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
    (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
  have hE : MeasurableEmbedding (fun y : Pos => x-y) :=
    (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
  have hI := hmp.integrable_comp_of_integrable (gc_trapNear_integrable s hs)
  have hJ := hmp.integral_comp hE (gcTrapNear s)
  have hmap := (map_comap_subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))) (μ := volume)
  rw [Measure.restrict_univ] at hmap
  change Integrable (fun y : ↥(univ : Set Pos) => gcTrapNear s (x-y.val)) (volume.comap Subtype.val) ∧
      (∫ y : ↥(univ : Set Pos), gcTrapNear s (x-y.val) ∂volume.comap Subtype.val) = _
  have hm := MeasurableEmbedding.subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))
  refine ⟨?_,?_⟩
  · rw [← hmap,hm.integrable_map_iff] at hI
    exact hI
  · have he := hm.integral_map (μ := (volume : Measure Pos).comap (Subtype.val : ↥(univ : Set Pos) → Pos)) (fun y => gcTrapNear s (x-y))
    rw [hmap] at he
    exact he.symm.trans hJ

/-- Reweighting by a bounded probability density; the near part is integrated
against the position measure and the far part against the probability mass. -/
private theorem gc_weighted_row (g : Geometry) (M : ℝ) (hM : 0 < M) {ρ : Position g → ℝ}
    (hρ : probabilityDensity g M ρ) {F P : Position g → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    (hP : Integrable P (positionMeasure g)) (hP0 : ∀ y, 0 ≤ P y) (hFP : ∀ y, F y ≤ P y+1) :
    Integrable F (mu g ρ) ∧ (∫ y,F y ∂mu g ρ) ≤ M*(∫ y,P y ∂positionMeasure g)+1 := by
  have hm := hρ.1.ennreal_ofReal
  have hlt : ∀ᵐ y ∂positionMeasure g, ENNReal.ofReal (ρ y) < ∞ := by
    filter_upwards with y
    exact ENNReal.ofReal_lt_top
  have hdom : Integrable (fun y => M*P y+ρ y) (positionMeasure g) := (hP.const_mul M).add hρ.2.2.1
  have hI : Integrable (fun y => ρ y*F y) (positionMeasure g) := by
    apply hdom.mono' 
      (hρ.1.mul hF).aestronglyMeasurable
    filter_upwards [hρ.2.1] with y hy
    change ‖ρ y*F y‖ ≤ M*P y+ρ y
    rw [Real.norm_of_nonneg (mul_nonneg hy.1 (hF0 y))]
    calc
      _ ≤ ρ y*(P y+1) := mul_le_mul_of_nonneg_left (hFP y) hy.1
      _ ≤ M*P y+ρ y := by nlinarith [mul_le_mul_of_nonneg_right hy.2 (hP0 y)]
  have hEq : (fun y => (ENNReal.ofReal (ρ y)).toReal • F y) =ᵐ[positionMeasure g] fun y => ρ y*F y := by
    filter_upwards [hρ.2.1] with y hy
    rw [ENNReal.toReal_ofReal hy.1,smul_eq_mul]
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hlt).2 (hI.congr hEq.symm),?_⟩
  rw [mu,integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable hlt,integral_congr_ae hEq]
  have hle : (fun y => ρ y*F y) ≤ᵐ[positionMeasure g] fun y => M*P y+ρ y := by
    filter_upwards [hρ.2.1] with y hy
    exact (mul_le_mul_of_nonneg_left (hFP y) hy.1).trans (by nlinarith [mul_le_mul_of_nonneg_right hy.2 (hP0 y)])
  exact (integral_mono_ae hI hdom hle).trans_eq
    (by rw [integral_add (hP.const_mul M) hρ.2.2.1,integral_const_mul,hρ.2.2.2])

theorem gc_row_power (g : Geometry) (hg : ValidGeometry g) (s : ℝ) (hs : s = 1 ∨ s = 2)
    (M : ℝ) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g M ρ → ∀ x : Position g,
      Integrable (fun y : Position g => (distance g (x.val - y.val) 0) ^ (-s)) (mu g ρ) ∧
      (∫ y, (distance g (x.val - y.val) 0) ^ (-s) ∂mu g ρ) ≤ B := by
  have hs3 : s < 3 := by rcases hs with rfl|rfl <;> norm_num
  have hs0 : 0 ≤ s := by rcases hs with rfl|rfl <;> norm_num
  have hn (g : Geometry) (z : Pos) : 0 ≤ gcPositionPower g s z := by cases g <;> unfold gcPositionPower distance <;> positivity
  cases g with
  | torus =>
    let J := ∫ y in cell, gcPositionPower .torus s y
    refine ⟨M*|J|+1,by positivity,fun ρ hρ x => ?_⟩
    let F := fun y : Position .torus => gcPositionPower .torus s (x.val-y.val)
    have hF : Measurable F := (gc_positionPower_meas .torus s hs).comp (measurable_const.sub measurable_subtype_coe)
    obtain ⟨hi,hb⟩ := gc_weighted_row .torus M hM hρ hF (fun y => hn _ _) (gc_torus_row_integrable s hs3 x.val) (fun y => hn _ _) (show ∀ y, F y ≤ F y+1 from fun y => by linarith)
    have hj : (∫ y,F y ∂positionMeasure .torus) = J :=
      gc_cell_translate (gc_positionPower_periodic s) (gc_power_torus_cell s hs3) x.val
    exact ⟨hi,hb.trans (by rw [hj]; exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le) le_rfl)⟩
  | trap ω =>
    let J := ∫ z, gcTrapNear s z
    refine ⟨M*|J|+1,by positivity,fun ρ hρ x => ?_⟩
    let F := fun y : Position (.trap ω) => gcPositionPower (.trap ω) s (x.val-y.val)
    let P := fun y : Position (.trap ω) => gcTrapNear s (x.val-y.val)
    have hF : Measurable F := (gc_positionPower_meas (.trap ω) s hs).comp (measurable_const.sub measurable_subtype_coe)
    have hP0 (y : Position (.trap ω)) : 0 ≤ P y :=
      indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) _
    have hFP (y : Position (.trap ω)) : F y ≤ P y+1 := by
      change ‖x.val-y.val-0‖^(-s) ≤ gcTrapNear s (x.val-y.val)+1
      rw [sub_zero]
      by_cases h : x.val-y.val ∈ Metric.ball (0:Pos) 1
      · rw [gcTrapNear,indicator_of_mem h]
        linarith
      · rw [gcTrapNear,indicator_of_notMem h,zero_add]
        have h' : 1 ≤ ‖x.val-y.val‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using h
        exact Real.rpow_le_one_of_one_le_of_nonpos h' (neg_nonpos.mpr hs0)
    obtain ⟨hI,hJ⟩ := gc_trapNear_row s hs3 ω x.val
    obtain ⟨hi,hb⟩ := gc_weighted_row (.trap ω) M hM hρ hF (fun y => hn _ _) hI hP0 hFP
    exact ⟨hi,hb.trans (by rw [hJ]; exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) hM.le) le_rfl)⟩


end ThermalChaos.GreenProofs
