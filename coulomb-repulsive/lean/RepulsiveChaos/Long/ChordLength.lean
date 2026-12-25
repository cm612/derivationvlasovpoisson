module
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.AffineGreenProof
public import RepulsiveChaos.Long.GreenNeumannProof
public import RepulsiveChaos.Long.ConvexShellProof
public import RepulsiveChaos.Long.RadialProof
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

noncomputable def dirichletGreen (x y : ℝ) : ℝ :=
  (1+min x y)*(1-max x y)/2

/-- G5a: interpolation on subinterval of [-1,1] with weighted acceleration.
The triangle bound is the elementary Dirichlet kernel comparison. -/
theorem affine_green_error (X : ℝ → Pos) (hX : ContDiff ℝ 2 X)
    (b d δ : ℝ) (hb : -1 ≤ b) (hbd : b < d) (hd : d ≤ 1) (hδ : 0 ≤ δ)
    (hint : (∫ y in Icc b d, (1-|y|)*‖deriv (deriv X) y‖) ≤ δ) :
    ∀ t ∈ Icc b d,
      ‖X t-chord ((t-b)/(d-b)) (X d) (X b)‖ ≤ δ := by
  intro t ht
  exact affine_green_bound X hX b d δ hb hbd hd hint t ht

/-! ### G5b helpers: contraction on `C([-1,1])` and the final extension -/

/-- Clamp of `z` into `[-1,1]`. -/
noncomputable def gnProj (z : ℝ) : Icc (-1:ℝ) 1 := Set.projIcc (-1) 1 (by norm_num) z

theorem gnProj_continuous : Continuous gnProj := continuous_projIcc (h := (by norm_num : (-1:ℝ) ≤ 1))

theorem gnProj_eq_of_mem {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : gnProj z = ⟨z, hz⟩ :=
  Set.projIcc_of_mem _ hz

/-- `f` read on `ℝ` through the clamp. -/
noncomputable def gnF (f : ℝ → ℝ) (z : ℝ) : ℝ := f (gnProj z)

/-- `u` read on `ℝ` through the clamp. -/
noncomputable def gnU (u : C(Icc (-1:ℝ) 1, ℝ)) (z : ℝ) : ℝ := u (gnProj z)

theorem gnF_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1)) :
    Continuous (gnF f) :=
  hf.comp_continuous (continuous_subtypeVal.comp gnProj_continuous) fun z => (gnProj z).2

theorem gnU_continuous (u : C(Icc (-1:ℝ) 1, ℝ)) : Continuous (gnU u) :=
  u.continuous.comp gnProj_continuous

theorem gnF_of_mem {f : ℝ → ℝ} {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : gnF f z = f z := by
  unfold gnF; rw [gnProj_eq_of_mem hz]

theorem gnU_of_mem (u : C(Icc (-1:ℝ) 1, ℝ)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    gnU u z = u ⟨z, hz⟩ := by
  unfold gnU; rw [gnProj_eq_of_mem hz]

theorem gnI_eq (F : ℝ → ℝ) : ∫ z in Icc (-1:ℝ) 1, F z = ∫ z in (-1:ℝ)..1, F z := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

theorem dirichletGreen_nonneg {y z : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1) :
    0 ≤ dirichletGreen y z := by
  unfold dirichletGreen
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg
  · linarith [le_min hy.1 hz.1]
  · linarith [max_le hy.2 hz.2]

theorem dirichletGreen_le_oneSub {y z : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) (hz : z ∈ Icc (-1:ℝ) 1) :
    dirichletGreen y z ≤ 1 - |z| := by
  unfold dirichletGreen
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  rcases le_total y z with h | h
  · rw [min_eq_left h, max_eq_right h]
    nlinarith [sq_nonneg (1 - |z|), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hz2)]
  · rw [min_eq_right h, max_eq_left h]
    nlinarith [sq_nonneg (1 - |z|), mul_nonneg (by linarith : (0:ℝ) ≤ 1 + z) (sub_nonneg.2 h)]

/-- The weighted smallness hypothesis transported to the clamped `f`. -/
theorem gn_small {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) :
    (∫ z in (-1:ℝ)..1, (1-|z|) * gnF f z) ≤ 1/2 := by
  refine le_trans (le_of_eq ?_) hsmall
  rw [gnI_eq]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
  show (1-|z|) * gnF f z = (1-|z|) * f z
  rw [gnF_of_mem hz]

/-- Interval-integral bound used for both the operator and its contraction estimate. -/
theorem gn_integral_diff_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2)
    {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {D : ℝ} (hD : 0 ≤ D) (hab : ∀ z ∈ Icc (-1:ℝ) 1, |a z - b z| ≤ D) :
    |(∫ z in (-1:ℝ)..1, dirichletGreen y z * gnF f z * a z)
      - ∫ z in (-1:ℝ)..1, dirichletGreen y z * gnF f z * b z| ≤ D/2 := by
  have hKy : Continuous fun z => dirichletGreen y z := by
    unfold dirichletGreen; fun_prop
  have hFc := gnF_continuous hf
  have hI1 : IntervalIntegrable (fun z => dirichletGreen y z * gnF f z * a z) volume (-1) 1 :=
    ((hKy.mul hFc).mul ha).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun z => dirichletGreen y z * gnF f z * b z) volume (-1) 1 :=
    ((hKy.mul hFc).mul hb).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hI1 hI2, ← Real.norm_eq_abs]
  have hpt : ∀ z ∈ Ioc (-1:ℝ) 1,
      ‖dirichletGreen y z * gnF f z * a z - dirichletGreen y z * gnF f z * b z‖
        ≤ (1 - |z|) * gnF f z * D := by
    intro z hz
    have hzI : z ∈ Icc (-1:ℝ) 1 := Ioc_subset_Icc_self hz
    have hK0 := dirichletGreen_nonneg hy hzI
    have hKle := dirichletGreen_le_oneSub hy hzI
    have hfz : 0 ≤ gnF f z := by rw [gnF_of_mem hzI]; exact hpos z hzI
    have habs : |z| ≤ 1 := abs_le.2 ⟨hzI.1, hzI.2⟩
    rw [show dirichletGreen y z * gnF f z * a z - dirichletGreen y z * gnF f z * b z
        = (dirichletGreen y z * gnF f z) * (a z - b z) by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg hK0 hfz)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKle hfz) (hab z hzI) (abs_nonneg _)
      (mul_nonneg (sub_nonneg.2 habs) hfz)
  have hG := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun z => dirichletGreen y z * gnF f z * a z - dirichletGreen y z * gnF f z * b z)
    (g := fun z => (1 - |z|) * gnF f z * D) (by norm_num : (-1:ℝ) ≤ 1)
    (Filter.Eventually.of_forall fun z hz => hpt z hz)
    (by
      apply Continuous.intervalIntegrable
      exact (((continuous_const.sub continuous_abs).mul hFc).mul continuous_const))
  refine le_trans hG ?_
  rw [intervalIntegral.integral_mul_const]
  have := gn_small hf hsmall
  nlinarith [hD]

/-- The clamped Green operator on `C([-1,1])`. -/
noncomputable def gnOp (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (u : C(Icc (-1:ℝ) 1, ℝ)) : C(Icc (-1:ℝ) 1, ℝ) where
  toFun y := 1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y : ℝ) z * gnF f z * gnU u z
  continuous_toFun := by
    have hK : Continuous fun p : ℝ × ℝ => dirichletGreen p.1 p.2 := by
      unfold dirichletGreen
      exact (((continuous_const.add (continuous_fst.min continuous_snd)).mul
        (continuous_const.sub (continuous_fst.max continuous_snd))).div_const 2)
    have hJ : Continuous fun p : ℝ × ℝ => dirichletGreen p.1 p.2 * gnF f p.2 * gnU u p.2 :=
      (hK.mul ((gnF_continuous hf).comp continuous_snd)).mul
        ((gnU_continuous u).comp continuous_snd)
    have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := -1)
      (f := fun x z => dirichletGreen x z * gnF f z * gnU u z) hJ (s := fun _ : ℝ => (1:ℝ))
      continuous_const
    exact (continuous_const.add hI).comp continuous_subtypeVal

theorem gnOp_dist_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) (u v : C(Icc (-1:ℝ) 1, ℝ)) :
    dist (gnOp f hf u) (gnOp f hf v) ≤ 1/2 * dist u v := by
  have hD : 0 ≤ dist u v := dist_nonneg
  rw [ContinuousMap.dist_le (by positivity)]
  intro y
  show dist (1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u z)
    (1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU v z) ≤ _
  rw [dist_add_left, Real.dist_eq]
  refine le_trans (gn_integral_diff_le hf hpos hsmall y.2 (gnU_continuous u)
    (gnU_continuous v) hD ?_) (by linarith)
  intro z _
  have := ContinuousMap.dist_apply_le_dist (f := u) (g := v) (gnProj z)
  rw [Real.dist_eq] at this
  exact this

theorem gnOp_maps {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) {u : C(Icc (-1:ℝ) 1, ℝ)}
    (hu : ∀ y, 1 ≤ u y ∧ u y ≤ 2) (y : Icc (-1:ℝ) 1) :
    1 ≤ gnOp f hf u y ∧ gnOp f hf u y ≤ 2 := by
  change 1 ≤ 1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u z ∧
    1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u z ≤ 2
  have hy : (y:ℝ) ∈ Icc (-1:ℝ) 1 := y.2
  have hKy : Continuous fun z => dirichletGreen (y:ℝ) z := by
    unfold dirichletGreen; fun_prop
  have hFc := gnF_continuous hf
  have hUc := gnU_continuous u
  have hint : IntervalIntegrable (fun z => dirichletGreen (y:ℝ) z * gnF f z * gnU u z)
      volume (-1) 1 :=
    ((hKy.mul hFc).mul hUc).intervalIntegrable _ _
  have hnn : 0 ≤ ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u z := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro z hz
    have hfz : 0 ≤ gnF f z := by rw [gnF_of_mem hz]; exact hpos z hz
    have hu1 : 1 ≤ gnU u z := (hu (gnProj z)).1
    exact mul_nonneg (mul_nonneg (dirichletGreen_nonneg hy hz) hfz) (by linarith)
  have hup : ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u z ≤ 1 := by
    have hg : IntervalIntegrable (fun z => (1 - |z|) * gnF f z * 2) volume (-1) 1 :=
      (((continuous_const.sub continuous_abs).mul hFc).mul continuous_const).intervalIntegrable
        _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1) hint hg
      (fun z hz => by
        have hfz : 0 ≤ gnF f z := by rw [gnF_of_mem hz]; exact hpos z hz
        have hu2 : gnU u z ≤ 2 := (hu (gnProj z)).2
        have hu1 : 1 ≤ gnU u z := (hu (gnProj z)).1
        have hu0 : 0 ≤ gnU u z := by linarith
        have habs : |z| ≤ 1 := abs_le.2 ⟨hz.1, hz.2⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_right (dirichletGreen_le_oneSub hy hz) hfz)
          hu2 hu0 (mul_nonneg (sub_nonneg.2 habs) hfz))
    rw [intervalIntegral.integral_mul_const] at hmono
    have := gn_small hf hsmall
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Fixed point of the clamped Green operator in `{1 ≤ u ≤ 2}`. -/
theorem gn_fixed {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) :
    ∃ u : C(Icc (-1:ℝ) 1, ℝ), (∀ y, 1 ≤ u y ∧ u y ≤ 2) ∧ gnOp f hf u = u := by
  set S : Set C(Icc (-1:ℝ) 1, ℝ) := {u | ∀ y, 1 ≤ u y ∧ u y ≤ 2} with hSdef
  have hSc : IsClosed S := by
    have hS' : S = ⋂ y : Icc (-1:ℝ) 1, ({u | 1 ≤ u y} ∩ {u | u y ≤ 2}) := by
      ext u
      simp [hSdef]
    rw [hS']
    exact isClosed_iInter fun y =>
      (isClosed_le continuous_const (continuous_eval_const y)).inter
        (isClosed_le (continuous_eval_const y) continuous_const)
  have hmaps : Set.MapsTo (gnOp f hf) S S := fun u hu y => gnOp_maps hf hpos hsmall hu y
  have hlip : LipschitzWith (1/2 : NNReal) (hmaps.restrict (gnOp f hf) S S) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := gnOp_dist_le hf hpos hsmall x.1 y.1
    rw [show ((1/2 : NNReal) : ℝ) = 1/2 by norm_num]
    simp only [Subtype.dist_eq]
    exact h
  have hcontr : ContractingWith (1/2 : NNReal) (hmaps.restrict (gnOp f hf) S S) :=
    ⟨by norm_num, hlip⟩
  obtain ⟨u, huS, hfix, -, -⟩ := hcontr.exists_fixedPoint' hSc.isComplete hmaps
    (x := ContinuousMap.const _ (1:ℝ))
    (by simp only [hSdef, Set.mem_setOf_eq]; intro y; norm_num) (edist_ne_top _ _)
  exact ⟨u, huS, hfix⟩

/-- G5b: inverse second derivative with positive potential of small weighted
mass. Neumann series uses the explicit Green kernel, not an assumed solution. -/
theorem green_neumann (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g (-1)=1 ∧ g 1=1 ∧
      (∀ y ∈ Icc (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2 ∧
        g y=1+(∫ z in Icc (-1:ℝ) 1, dirichletGreen y z*f z*g z)) ∧
      ∀ y ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) y=f y*g y := by
  obtain ⟨u0, hS, hfix⟩ := gn_fixed hf hpos hsmall
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ → ℝ, h = fun z => gnF f z * gnU u0 z := ⟨_, rfl⟩
  have hh : Continuous h := by
    rw [hh_def]; exact (gnF_continuous hf).mul (gnU_continuous u0)
  have hfixI : ∀ y : Icc (-1:ℝ) 1,
      1 + ∫ z in (-1:ℝ)..1, dirichletGreen (y:ℝ) z * gnF f z * gnU u0 z = u0 y :=
    fun y => congrArg (fun v : C(Icc (-1:ℝ) 1, ℝ) => v y) hfix
  have hgreen : ∀ y ∈ Icc (-1:ℝ) 1,
      greenF h y = ∫ z in (-1:ℝ)..1, dirichletGreen y z * gnF f z * gnU u0 z := by
    intro y hy
    rw [← greenF_eq_integral hh hy, gnI_eq]
    apply intervalIntegral.integral_congr
    intro z _
    show (1 + min y z) * (1 - max y z) / 2 * h z = dirichletGreen y z * gnF f z * gnU u0 z
    rw [hh_def]
    unfold dirichletGreen
    ring
  have hgU : ∀ y : Icc (-1:ℝ) 1, 1 + greenF h y = u0 y := by
    intro y
    rw [hgreen (y:ℝ) y.2]
    exact hfixI y
  have hgz : ∀ z ∈ Icc (-1:ℝ) 1, 1 + greenF h z = gnU u0 z := by
    intro z hz
    rw [gnU_of_mem u0 hz]
    exact hgU ⟨z, hz⟩
  have hhy : ∀ y ∈ Icc (-1:ℝ) 1, h y = f y * gnU u0 y := by
    intro y hy
    rw [hh_def]
    show gnF f y * gnU u0 y = f y * gnU u0 y
    rw [gnF_of_mem hy]
  have hdiff : ContDiff ℝ 2 (fun y => 1 + greenF h y) :=
    contDiff_const.add (contDiff_two_greenF hh)
  refine ⟨fun y => 1 + greenF h y, hdiff, ?_, ?_, ?_, ?_⟩
  · show 1 + greenF h (-1) = 1
    rw [greenF_neg_one]
    ring
  · show 1 + greenF h 1 = 1
    rw [greenF_one]
    ring
  · intro y hy
    have hval : 1 + greenF h y = u0 ⟨y, hy⟩ := hgU ⟨y, hy⟩
    have hb := hS ⟨y, hy⟩
    have heq : (∫ z in Icc (-1:ℝ) 1, dirichletGreen y z * f z * (1 + greenF h z))
        = ∫ z in (-1:ℝ)..1, dirichletGreen y z * gnF f z * gnU u0 z := by
      rw [gnI_eq]
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
      show dirichletGreen y z * f z * (1 + greenF h z)
        = dirichletGreen y z * gnF f z * gnU u0 z
      rw [gnF_of_mem hz, hgz z hz]
    show 1 ≤ 1 + greenF h y ∧ 1 + greenF h y ≤ 2 ∧
      1 + greenF h y = 1 + ∫ z in Icc (-1:ℝ) 1, dirichletGreen y z * f z * (1 + greenF h z)
    refine ⟨by rw [hval]; exact hb.1, by rw [hval]; exact hb.2, ?_⟩
    rw [heq, hval]
    exact (hfixI ⟨y, hy⟩).symm
  · intro y hy
    have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
    have hd1 : deriv (fun y => 1 + greenF h y) = deriv (greenF h) := by
      simp [deriv_const_add']
    show -deriv (deriv (fun y => 1 + greenF h y)) y = f y * (1 + greenF h y)
    rw [hd1, deriv_deriv_greenF hh]
    show -(-h y) = f y * (1 + greenF h y)
    rw [neg_neg, hhy y hyI, hgz y hyI]

noncomputable def nearRanks {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i l : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card

/-- G5c: exact radial lower bound from all-label forces and rank of closer
selected neighbors (the anchor's own force is included). The derivative exists
on the interior because the full dynamics has continuous force. -/
theorem radial_repulsion_lower (sigma : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Ioo 0 (H*s) →
    ∀ i l, i ≠ l → scaledR a H τ i l ≤ 1/4 →
      deriv (deriv (fun u => scaledR a H u i l)) τ ≥
        c*ell p H*(nearRanks a H τ i l:ℝ)*(scaledR a H τ i l)^(1-p.sigma) -
        C*ell p H*prefixFullM p a full H s τ i*scaledR a H τ i l := by
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  refine ⟨(1 - sigma) * (2:ℝ) ^ (-sigma), 600000 * ProfileFamily.Cg,
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _), by positivity, ?_⟩
  intro n p a hpσ ha full hfull H s τ hH hs hτ i l hil hr
  have h := radial_core p a ha full hfull H s τ hH hs hτ i l hil hr
  rw [← hpσ]
  unfold nearRanks
  simpa [mul_assoc] using h

/-- G5d: convex shell traversal. High-curvature set is arbitrary measurable;
monotone derivative gives the bound for both large and small derivative parts. -/
theorem convex_shell_time (sigma c : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ → ℝ) (b d R a : ℝ),
      b < d → 0 < R → 0 < a → ContDiff ℝ 2 u → ConvexOn ℝ (Icc b d) u →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo b d →
      (∀ z ∈ S, R/2 < u z ∧ u z ≤ R ∧ c*a*R^(1-sigma) ≤ deriv (deriv u) z) →
      volume S ≤ ENNReal.ofReal (C*R^(sigma/2)/Real.sqrt a) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨2 / Real.sqrt c, div_pos two_pos hsc, ?_⟩
  intro u b d R a hbd hR ha hu hconv S hS hSsub hvals
  have hdiffu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hC1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2
  have hmono : MonotoneOn (deriv u) (Icc b d) :=
    ConvexOn.monotoneOn_deriv hconv (fun x _ => hdiffu x)
  have hpos_int : ∀ z ∈ Ioo b d, 0 ≤ deriv (deriv u) z := by
    intro z hz
    have h0 := hmono.derivWithin_nonneg (x := z)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] at h0
  have hpos2 : ∀ z ∈ Icc b d, 0 ≤ deriv (deriv u) z := by
    have hcl : closure (Ioo b d) ⊆ {x | 0 ≤ deriv (deriv u) x} :=
      closure_minimal (fun z hz => hpos_int z hz)
        (isClosed_le continuous_const (hC1.continuous_deriv le_rfl))
    rw [closure_Ioo hbd.ne] at hcl
    exact fun z hz => hcl hz
  obtain ⟨t, ht, htmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbd.le) hu.continuous.continuousOn
  have hκ : 0 < c * a * R ^ (1 - sigma) :=
    mul_pos (mul_pos hc ha) (Real.rpow_pos_of_pos hR _)
  have hright := right_half hu hbd hpos2 htmin ht hκ hR hS hSsub
    (fun z hz => ⟨(hvals z hz).1, (hvals z hz).2.1⟩) (fun z hz => (hvals z hz).2.2)
  -- left half via reflection x ↦ -x
  have hv : ContDiff ℝ 2 (fun x => u (-x)) := hu.comp contDiff_neg
  have hdv_fun : deriv (fun x => u (-x)) = fun x => deriv u (-x) * -1 := by
    funext x
    have h1 : HasDerivAt (fun x => u (-x)) (deriv u (-x) * -1) x :=
      (hdiffu (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    exact h1.deriv
  have hdv2 : ∀ x, deriv (deriv (fun x => u (-x))) x = deriv (deriv u) (-x) := by
    intro x
    rw [hdv_fun]
    have h2 : HasDerivAt (fun x => deriv u (-x)) (deriv (deriv u) (-x) * -1) x :=
      (hC1.differentiable (by norm_num) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    rw [(h2.mul_const (-1)).deriv]
    ring
  have hpos2v : ∀ z ∈ Icc (-d) (-b), 0 ≤ deriv (deriv (fun x => u (-x))) z := by
    intro z hz
    rw [hdv2]
    exact hpos2 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hminv : IsMinOn (fun x => u (-x)) (Icc (-d) (-b)) (-t) := by
    refine isMinOn_iff.2 (fun x hx => ?_)
    show u (-(-t)) ≤ u (-x)
    rw [neg_neg]
    exact isMinOn_iff.1 htmin (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have ht' : -t ∈ Icc (-d) (-b) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hSm : MeasurableSet ((fun x : ℝ => -x) ⁻¹' S) := hS.preimage measurable_neg
  have hSm_sub : (fun x : ℝ => -x) ⁻¹' S ⊆ Ioo (-d) (-b) :=
    fun x hx => ⟨by linarith [(hSsub hx).2], by linarith [(hSsub hx).1]⟩
  have hleft := right_half hv (by linarith : -d < -b) hpos2v hminv ht' hκ hR hSm hSm_sub
    (fun z hz => ⟨(hvals (-z) hz).1, (hvals (-z) hz).2.1⟩)
    (fun z hz => by rw [hdv2]; exact (hvals (-z) hz).2.2)
  have vneg : ∀ A : Set ℝ, volume ((fun x : ℝ => -x) ⁻¹' A) = volume A :=
    fun A => Measure.measure_preimage_neg volume A
  have hset : (fun x : ℝ => -x) ⁻¹' S ∩ Ici (-t) = (fun x : ℝ => -x) ⁻¹' (S ∩ Iic t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
  rw [hset, vneg] at hleft
  -- assemble the two halves
  have hfinP : volume (S ∩ Ici t) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun z hz => hSsub hz.1))
  have hfinM : volume (S ∩ Iic t) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun z hz => hSsub hz.1))
  have hcover : S ⊆ (S ∩ Ici t) ∪ (S ∩ Iic t) := fun x hx => by
    by_cases h : t ≤ x
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, (not_le.1 h).le⟩
  have hvolS : volume S ≤ volume (S ∩ Ici t) + volume (S ∩ Iic t) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  rw [← ENNReal.ofReal_toReal hfinP, ← ENNReal.ofReal_toReal hfinM,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at hvolS
  -- square-root algebra: m² c a R^(1-σ) ≤ R gives m √c √a ≤ R^(σ/2)
  have hrsq : (R ^ (sigma/2)) ^ 2 = R ^ sigma := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have hRsplit : R ^ (1 - sigma) * R ^ sigma = R := by
    rw [← Real.rpow_add hR]
    norm_num
  have hpowpos : 0 < R ^ (1 - sigma) := Real.rpow_pos_of_pos hR _
  have key : ∀ m : ℝ, 0 ≤ m → m ^ 2 * (c * a * R ^ (1 - sigma)) ≤ R →
      m * (Real.sqrt c * Real.sqrt a) ≤ R ^ (sigma/2) := by
    intro m hm hmR
    have h1 : (m * (Real.sqrt c * Real.sqrt a)) ^ 2 * R ^ (1 - sigma)
        ≤ (R ^ (sigma/2)) ^ 2 * R ^ (1 - sigma) := by
      have e1 : (m * (Real.sqrt c * Real.sqrt a)) ^ 2 * R ^ (1 - sigma)
          = m ^ 2 * (c * a * R ^ (1 - sigma)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt ha.le]
        ring
      have e2 : (R ^ (sigma/2)) ^ 2 * R ^ (1 - sigma) = R := by
        rw [hrsq, mul_comm, hRsplit]
      rw [e1, e2]
      exact hmR
    have h2 := le_of_mul_le_mul_right h1 hpowpos
    have hy : 0 ≤ R ^ (sigma/2) := Real.rpow_nonneg hR.le _
    have hx : 0 ≤ m * (Real.sqrt c * Real.sqrt a) :=
      mul_nonneg hm (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith [h2, hx, hy]
  have hkp := key _ ENNReal.toReal_nonneg hright
  have hkm := key _ ENNReal.toReal_nonneg hleft
  have hP : 0 < Real.sqrt c * Real.sqrt a := mul_pos hsc (Real.sqrt_pos.2 ha)
  have hEq : 2 / Real.sqrt c * R ^ (sigma/2) / Real.sqrt a
      = 2 * R ^ (sigma/2) / (Real.sqrt c * Real.sqrt a) := by
    field_simp
  have hsum : (volume (S ∩ Ici t)).toReal + (volume (S ∩ Iic t)).toReal
      ≤ 2 / Real.sqrt c * R ^ (sigma/2) / Real.sqrt a := by
    rw [hEq, le_div_iff₀ hP, add_mul]
    linarith [hkp, hkm]
  exact hvolS.trans (ENNReal.ofReal_le_ofReal hsum)

/-- G5e: exact change of variable removing the negative zeroth-order term.
The derivative of z is g^(-2) and u(z(y))=r(y)/g(y). Actual C² functions
on the open intervals; no differentiation defaults. -/
theorem radial_groundstate_transform (g r z u f : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hu : ContDiff ℝ 2 u)
    (hpos : ∀ t ∈ Ioo (-1:ℝ) 1, 0 < g t)
    (hode : ∀ t ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) t=f t*g t)
    (hz' : ∀ t ∈ Ioo (-1:ℝ) 1, deriv z t=(g t)^(-2:ℝ))
    (hu' : ∀ t ∈ Ioo (-1:ℝ) 1, u (z t)=r t/g t) :
    ∀ t ∈ Ioo (-1:ℝ) 1,
      deriv (deriv u) (z t)=(g t)^3*(deriv (deriv r) t+f t*r t) := by
  intro t ht
  have hgD : Differentiable ℝ g := ((contDiff_succ_iff_deriv (n := 1)).mp hg).1
  have hrD : Differentiable ℝ r := ((contDiff_succ_iff_deriv (n := 1)).mp hr).1
  have hzD : Differentiable ℝ z := ((contDiff_succ_iff_deriv (n := 1)).mp hz).1
  have huD : Differentiable ℝ u := ((contDiff_succ_iff_deriv (n := 1)).mp hu).1
  have hdgD : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by norm_num)
  have hdrD : Differentiable ℝ (deriv r) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hr).2.2.differentiable (by norm_num)
  have hduD : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2.differentiable (by norm_num)
  have hp : ∀ s, 0 < g s → g s ^ (-2:ℝ) = ((g s)^2)⁻¹ :=
    fun s hs => by rw [Real.rpow_neg hs.le, Real.rpow_two]
  set W : ℝ → ℝ := fun s => deriv r s * g s - r s * deriv g s with hW
  have hA : ∀ s ∈ Ioo (-1:ℝ) 1, deriv u (z s) = W s := by
    intro s hs
    have hgs : 0 < g s := hpos s hs
    have hUs : Ioo (-1:ℝ) 1 ∈ nhds s := Ioo_mem_nhds hs.1 hs.2
    have h1 : HasDerivAt (fun x => u (z x)) (deriv u (z s) * deriv z s) s :=
      HasDerivAt.comp s (huD (z s)).hasDerivAt (hzD s).hasDerivAt
    have h2 : HasDerivAt (fun x => r x / g x)
        ((deriv r s * g s - r s * deriv g s) / (g s)^2) s :=
      ((hrD s).hasDerivAt).div ((hgD s).hasDerivAt) hgs.ne'
    have heq : (fun x => u (z x)) =ᶠ[nhds s] (fun x => r x / g x) :=
      Filter.eventually_of_mem hUs (fun x hx => hu' x hx)
    have h4 := h1.unique (h2.congr_of_eventuallyEq heq)
    rw [hz' s hs, hp s hgs] at h4
    show deriv u (z s) = deriv r s * g s - r s * deriv g s
    calc deriv u (z s) = (deriv u (z s) * ((g s)^2)⁻¹) * (g s)^2 := by field_simp
      _ = ((deriv r s * g s - r s * deriv g s) / (g s)^2) * (g s)^2 := by rw [h4]
      _ = deriv r s * g s - r s * deriv g s := by field_simp
  have hWd : HasDerivAt W (deriv (deriv r) t * g t - r t * deriv (deriv g) t) t := by
    have a1 := ((hdrD t).hasDerivAt).mul (hgD t).hasDerivAt
    have a2 := (hrD t).hasDerivAt.mul (hdgD t).hasDerivAt
    refine HasDerivAt.congr_deriv (a1.sub a2) ?_
    ring
  have hEq : (fun x => deriv u (z x)) =ᶠ[nhds t] W :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun x hx => hA x hx)
  have hB : HasDerivAt (fun x => deriv u (z x)) (deriv (deriv u) (z t) * deriv z t) t :=
    HasDerivAt.comp t (hduD (z t)).hasDerivAt (hzD t).hasDerivAt
  have hfin := hB.unique (hWd.congr_of_eventuallyEq hEq)
  have hgt : 0 < g t := hpos t ht
  have hode' : deriv (deriv g) t = -(f t * g t) := by linarith [hode t ht]
  rw [hz' t ht, hp t hgt, hode'] at hfin
  calc deriv (deriv u) (z t) = (deriv (deriv u) (z t) * ((g t)^2)⁻¹) * (g t)^2 := by
        field_simp
    _ = (deriv (deriv r) t * g t - r t * (-(f t * g t))) * (g t)^2 := by rw [hfin]
    _ = (g t)^3 * (deriv (deriv r) t + f t * r t) := by ring

end RepulsiveChaos
