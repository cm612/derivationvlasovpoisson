module
public import RepulsiveChaos.Long.Affine.Width
public import RepulsiveChaos.Long.Affine.Kappa
public import RepulsiveChaos.Long.Chains.Laws
public import RepulsiveChaos.Long.Group.Mass
public import RepulsiveChaos.Long.Group.Centres

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

theorem stv_cont_w {d : ℕ} (t : ℝ) : Continuous (fun x : Space d => spaceTimeVector t x) := by
  first | fun_prop | (unfold spaceTimeVector; fun_prop) | continuity

theorem width_continuous_w {d : ℕ} (K : Set (Space d)) (hK : IsCompact K) :
    Continuous (fun y : Space d => width K y) := by
  have hset : ∀ y : Space d, {r | ∃ ξ ∈ K, ∃ ζ ∈ K, r = inner ℝ (ξ - ζ) y} =
      (fun p : Space d × Space d => inner ℝ (p.1 - p.2) y) '' (K ×ˢ K) := by
    intro y
    ext r
    constructor
    · rintro ⟨ξ, hξ, ζ, hζ, rfl⟩
      exact ⟨(ξ, ζ), ⟨hξ, hζ⟩, rfl⟩
    · rintro ⟨⟨ξ, ζ⟩, ⟨hξ, hζ⟩, rfl⟩
      exact ⟨ξ, hξ, ζ, hζ, rfl⟩
  have hcont : Continuous (fun q : Space d × (Space d × Space d) => inner ℝ (q.2.1 - q.2.2) q.1) := by
    first | fun_prop | continuity
  have hsSup := IsCompact.continuous_sSup
    (f := fun (y : Space d) (p : Space d × Space d) => inner ℝ (p.1 - p.2) y) (K := K ×ˢ K)
    (hK.prod hK) hcont
  have hfun : (fun y : Space d => width K y) =
      fun y : Space d => sSup ((fun p : Space d × Space d => inner ℝ (p.1 - p.2) y) '' (K ×ˢ K)) := by
    funext y
    unfold width
    rw [hset y]
  rw [hfun]
  exact hsSup

theorem width_le_two_norm_w {d : ℕ} (K : Set (Space d)) (hK : K ⊆ Metric.closedBall 0 1) (y : Space d) :
    width K y ≤ 2 * ‖y‖ := by
  unfold width
  apply Real.sSup_le
  · rintro r ⟨ξ, hξ, ζ, hζ, rfl⟩
    have hξ' : ‖ξ‖ ≤ 1 := by simpa using hK hξ
    have hζ' : ‖ζ‖ ≤ 1 := by simpa using hK hζ
    have h2 : ‖ξ - ζ‖ ≤ 2 := by linarith [norm_sub_le ξ ζ]
    calc inner ℝ (ξ - ζ) y ≤ ‖ξ - ζ‖ * ‖y‖ := real_inner_le_norm _ _
      _ ≤ 2 * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
  · positivity

theorem width_integrable_w (P : CoordinateProj 2) (K : Set (Space 3)) (hK : IsCompact K)
    (hK' : K.Nonempty) (hK1 : K ⊆ Metric.closedBall 0 1) (μ : Measure Pos) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, ‖v‖ = 1) :
    Integrable (fun v => width K (spaceTimeVector 0 (projection P v))) μ := by
  have hc : Continuous (fun v : Pos => width K (spaceTimeVector 0 (projection P v))) :=
    (width_continuous_w K hK).comp ((stv_cont_w 0).comp (pressure_projection_cont P))
  refine Integrable.of_bound hc.aestronglyMeasurable 2 ?_
  filter_upwards [hμ] with v hv
  have hnn : 0 ≤ width K (spaceTimeVector 0 (projection P v)) :=
    width_nonneg_of_compact K hK hK' _
  have hle := width_le_two_norm_w K hK1 (spaceTimeVector 0 (projection P v))
  have hpn := (StressChord.projection_norms P v 0).2.1
  rw [hv] at hpn
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

theorem integral_le_one_w {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ᵐ x ∂μ, f x ≤ 1) :
    0 ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ 1 := by
  refine ⟨integral_nonneg h0, ?_⟩
  by_cases hf : Integrable f μ
  · calc ∫ x, f x ∂μ ≤ ∫ x, (1:ℝ) ∂μ := integral_mono_ae hf (integrable_const 1) h1
      _ = 1 := by simp
  · rw [integral_undef hf]; norm_num

theorem planeCross_nonneg_w (P : CoordinateProj 2) (v w : Pos) : 0 ≤ planeCross P v w := by
  unfold planeCross
  exact Real.sqrt_nonneg _

theorem planeCross_le_one_w (P : CoordinateProj 2) (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    planeCross P v w ≤ 1 := by
  unfold planeCross
  have h1 := (StressChord.projection_norms P v 0).1
  have h2 := (StressChord.projection_norms P w 0).1
  rw [hv] at h1
  rw [hw] at h2
  have hpv : 0 ≤ ‖projection P v‖ := norm_nonneg _
  have hpw : 0 ≤ ‖projection P w‖ := norm_nonneg _
  have hv2 : ‖projection P v‖ ^ 2 ≤ 1 := by nlinarith
  have hw2 : ‖projection P w‖ ^ 2 ≤ 1 := by nlinarith
  have hvw : ‖projection P v‖ ^ 2 * ‖projection P w‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖projection P v‖, sq_nonneg ‖projection P w‖]
  have hX : ‖projection P v‖ ^ 2 * ‖projection P w‖ ^ 2 -
      (inner ℝ (projection P v) (projection P w)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (inner ℝ (projection P v) (projection P w))]
  calc Real.sqrt (‖projection P v‖ ^ 2 * ‖projection P w‖ ^ 2 -
        (inner ℝ (projection P v) (projection P w)) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hX
    _ = 1 := Real.sqrt_one

theorem planeAngle_bounds_w (P : CoordinateProj 2) (μin μout : Measure Pos)
    [IsProbabilityMeasure μin] [IsProbabilityMeasure μout]
    (hin : ∀ᵐ v ∂μin, ‖v‖ = 1) (hout : ∀ᵐ v ∂μout, ‖v‖ = 1) :
    0 ≤ ∫ v, ∫ w, planeCross P v w ∂μout ∂μin ∧ ∫ v, ∫ w, planeCross P v w ∂μout ∂μin ≤ 1 := by
  refine integral_le_one_w μin (fun v => ∫ w, planeCross P v w ∂μout)
    (fun v => integral_nonneg (fun w => planeCross_nonneg_w P v w)) ?_
  filter_upwards [hin] with v hv
  exact (integral_le_one_w μout (planeCross P v) (fun w => planeCross_nonneg_w P v w)
    (by filter_upwards [hout] with w hw; exact planeCross_le_one_w P v w hv hw)).2

theorem centre_laws_w (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (H s rho : ℝ), LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ q : Fin fam.count,
      (IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) ∧
        ∀ᵐ v ∂incomingLaw p a H s c (fam.centre q), ‖v‖ = 1) ∧
      (IsProbabilityMeasure (outgoingLaw p a H s c (fam.centre q)) ∧
        ∀ᵐ v ∂outgoingLaw p a H s c (fam.centre q), ‖v‖ = 1) := by
  obtain ⟨N₀, hN⟩ := centre_normalization D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨N₀, fun {n} p a hfix hN0 full H s rho hLD fam hfam hobs q => ?_⟩
  obtain ⟨hsd, hvalid, hH, hs, hrho, hneg⟩ := hLD
  obtain ⟨⟨hPt, hSt⟩, hprev⟩ :=
    hN p a hfix hN0 full H s rho ⟨hsd, hvalid, hH, hs, hrho, hneg⟩ fam hfam hobs q
  have hH0 : 0 < H := speedScale_pos hH
  have hq := hfam.2.1 q
  dsimp only at hq
  obtain ⟨hlt, he, -, -, -⟩ := hq
  obtain ⟨hdeep, -, -⟩ := he
  have he1 : (fam.centre q).passage.1 ∈ Icc 0 (H * s) :=
    ⟨hdeep.1, hdeep.2.1.le.trans hdeep.2.2.1⟩
  have he2 : (fam.centre q).passage.2 ∈ Icc 0 (H * s) :=
    ⟨hdeep.1.trans hdeep.2.1.le, hdeep.2.2.1⟩
  have hij : (fam.centre q).anchor ≠ (fam.centre q).companion := ne_of_lt hlt
  have hdirac : ∀ x : Pos, ‖x‖ = 1 → ∀ᵐ v ∂(Measure.dirac x), ‖v‖ = 1 := by
    intro x hx
    rw [ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact hx
  constructor
  · rcases hpq : (fam.centre q).previous with _ | t
    · simp only [incomingLaw, hpq]
      exact ⟨inferInstance, hdirac _ (scaledN_unit_of_mem p a hsd hH0 hs _ he1 _ _ hij)⟩
    · simp only [incomingLaw, hpq]
      exact direction_law_facts p a H s t c _ hsd hH hs (hprev t hpq).1 (hprev t hpq).2
  · by_cases hT : (fam.centre q).time = (fam.centre q).passage.2
    · simp only [outgoingLaw, if_pos hT]
      exact ⟨inferInstance, hdirac _ (scaledN_unit_of_mem p a hsd hH0 hs _ he2 _ _ hij)⟩
    · simp only [outgoingLaw, if_neg hT]
      exact direction_law_facts p a H s _ c _ hsd hH hs hPt hSt

theorem stv_zero_w {d : ℕ} : spaceTimeVector (0:ℝ) (0 : Space d) = 0 := by
  ext i
  rw [finiteDim_spaceTime_apply]
  cases i using Fin.cases <;> simp

theorem stv_add_w {d : ℕ} (t1 t2 : ℝ) (x1 x2 : Space d) :
    spaceTimeVector t1 x1 + spaceTimeVector t2 x2 = spaceTimeVector (t1 + t2) (x1 + x2) := by
  ext i
  rw [PiLp.add_apply, finiteDim_spaceTime_apply, finiteDim_spaceTime_apply, finiteDim_spaceTime_apply]
  cases i using Fin.cases <;> simp

theorem stv_sub_w {d : ℕ} (t1 t2 : ℝ) (x1 x2 : Space d) :
    spaceTimeVector t1 x1 - spaceTimeVector t2 x2 = spaceTimeVector (t1 - t2) (x1 - x2) := by
  ext i
  rw [PiLp.sub_apply, finiteDim_spaceTime_apply, finiteDim_spaceTime_apply, finiteDim_spaceTime_apply]
  cases i using Fin.cases <;> simp

theorem stv_smul_w {d : ℕ} (c t : ℝ) (x : Space d) :
    c • spaceTimeVector t x = spaceTimeVector (c * t) (c • x) := by
  ext i
  rw [PiLp.smul_apply, finiteDim_spaceTime_apply, finiteDim_spaceTime_apply]
  cases i using Fin.cases <;> simp

theorem stv_sum_w {d : ℕ} {ι : Type*} (S : Finset ι) (t : ι → ℝ) (y : ι → Space d) :
    ∑ i ∈ S, spaceTimeVector (t i) (y i) = spaceTimeVector (∑ i ∈ S, t i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [stv_zero_w]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, stv_add_w]

theorem groupMeanZ_eq_w {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s τ : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame)
    (hm : ((groupLabels p a H s fam K).card : ℝ) ≠ 0) :
    groupMeanZ p a P H s τ fam K b = spaceTimeVector τ
      ((((groupLabels p a H s fam K).card : ℝ))⁻¹ •
        ∑ i ∈ groupLabels p a H s fam K, projection P (a.x (τ / H) i - τ • frameVec b)) := by
  unfold groupMeanZ
  simp only [frameZ]
  rw [stv_sum_w, Finset.sum_const, nsmul_eq_mul, stv_smul_w]
  congr 1
  field_simp

theorem groupTimeRow_eq_w {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey) (b : Frame)
    (hm : ((groupLabels p a H s fam K).card : ℝ) ≠ 0) :
    ∃ x : Space d, groupTimeRow p a P H s fam K b = spaceTimeVector (heightUnit K.scale / 4) x := by
  unfold groupTimeRow
  dsimp only
  rw [groupMeanZ_eq_w p a P H s _ fam K b hm, groupMeanZ_eq_w p a P H s _ fam K b hm, stv_sub_w]
  exact ⟨_, congrArg₂ spaceTimeVector (by ring) rfl⟩

theorem incidentWidth_nonneg_w (P : CoordinateProj 2) (K : Set (Space 3)) (hK : IsCompact K)
    (hK' : K.Nonempty) (μ : Measure Pos) : 0 ≤ incidentWidth P K μ := by
  unfold incidentWidth
  exact integral_nonneg (fun v => width_nonneg_of_compact K hK hK' _)

/-- Group width price (`group_width_price`): time-row width, incident widths of the centres and the
determinant price for the group slopes, from `group_time_row_width`, `centre_incident_width`,
`group_mass_facts`, `plane_angle_volume` and `cube_root_combination`. -/
theorem group_width_price_w (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj 2) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
      let b := assignedFrame p a H s fam K
      let slopes := groupSlopes p a P H s c fam K b φ
      let U := heightUnit K.scale
      let m := ((groupLabels p a H s fam K).card:ℝ)
      let A_G := groupCost p a P H s fam K b φ
      width slopes (groupTimeRow p a P H s fam K b) ≤ C*(logScale p.N)^A*U*A_G/m ∧
      (∑ q ∈ groupCentres p a H s fam K, (
        incidentWidth P slopes (incomingLaw p a H s c (fam.centre q))+
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) ≤
          C*(logScale p.N)^A*U*m*A_G ∧
      (ell p H*(volume slopes).toReal*(groupPlaneSum p a P H s c fam K)^2)^(1/3:ℝ) ≤
        C*(logScale p.N)^A*A_G := by
  obtain ⟨C1, A1, hC1, hA1, N1, hG1⟩ := group_time_row_width D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C2, A2, hC2, hA2, N2, hG2⟩ := centre_incident_width D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Cm, hCm, Nm, hMass⟩ := group_mass_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Nl, hLaw⟩ := centre_laws_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = max (max 1 (4 * C1)) (max (4 * C2) Cm) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; exact le_max_of_le_left (le_max_left _ _)
  have hΛC1 : 4 * C1 ≤ Λ := by rw [hΛdef]; exact le_max_of_le_left (le_max_right _ _)
  have hΛC2 : 4 * C2 ≤ Λ := by rw [hΛdef]; exact le_max_of_le_right (le_max_left _ _)
  have hΛCm : Cm ≤ Λ := by rw [hΛdef]; exact le_max_of_le_right (le_max_right _ _)
  have hΛ0 : 0 < Λ := by linarith
  have hΛ2 : 1 ≤ Λ * Λ := by nlinarith
  have hΛ3 : Λ ≤ Λ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hΛ2 hΛ0.le]
  have hΛ4 : Λ ≤ 4 * Λ ^ 3 := by linarith [pow_pos hΛ0 3]
  have hΛ43 : 0 < 4 * Λ ^ 3 := by linarith [pow_pos hΛ0 3]
  refine ⟨4 * Λ ^ 3, max A1 A2, hΛ43, le_max_of_le_left hA1,
    max (max N1 N2) (max (max Nm Nl) 2), ?_⟩
  intro n p a hfix hN0 hSD full hfull P H s rho hspeed hs hrho hneg fam hfam hOL K hK φ hφ
  have h2N : (2:ℕ) ≤ p.N :=
    le_trans (le_trans (le_max_right (max Nm Nl) 2) (le_max_right (max N1 N2) (max (max Nm Nl) 2))) hN0
  have hN1p : N1 ≤ p.N :=
    le_trans (le_trans (le_max_left N1 N2) (le_max_left (max N1 N2) (max (max Nm Nl) 2))) hN0
  have hN2p : N2 ≤ p.N :=
    le_trans (le_trans (le_max_right N1 N2) (le_max_left (max N1 N2) (max (max Nm Nl) 2))) hN0
  have hNmp : Nm ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left Nm Nl) (le_max_left (max Nm Nl) 2))
      (le_max_right (max N1 N2) (max (max Nm Nl) 2))) hN0
  have hNlp : Nl ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right Nm Nl) (le_max_left (max Nm Nl) 2))
      (le_max_right (max N1 N2) (max (max Nm Nl) 2))) hN0
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨hSD, hfull, hspeed, hs, hrho, hneg⟩
  have hH0 : 0 < H := speedScale_pos hspeed
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of h2N
  have hLpos : 0 < logScale p.N := by linarith
  have hLA1 : (logScale p.N) ^ A1 ≤ (logScale p.N) ^ (max A1 A2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left A1 A2)
  have hLA2 : (logScale p.N) ^ A2 ≤ (logScale p.N) ^ (max A1 A2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right A1 A2)
  have hLApos : 0 ≤ (logScale p.N) ^ (max A1 A2) := Real.rpow_nonneg hLpos.le _
  have hLA1pos : 0 ≤ (logScale p.N) ^ A1 := Real.rpow_nonneg hLpos.le _
  have hLA2pos : 0 ≤ (logScale p.N) ^ A2 := Real.rpow_nonneg hLpos.le _
  have hKmem := hK
  unfold groupKeys at hKmem
  obtain ⟨q0, -, hq0⟩ := Finset.mem_image.1 hKmem
  have hq0c : q0 ∈ groupCentres p a H s fam K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0⟩
  have hlab0 : (groupLabels p a H s fam K).Nonempty := ⟨_, centre_anchor_label_w p a H s fam K q0 hq0c⟩
  have hm1 : (1:ℝ) ≤ ((groupLabels p a H s fam K).card : ℝ) := by
    have hpos : 0 < (groupLabels p a H s fam K).card := Finset.card_pos.2 hlab0
    exact_mod_cast hpos
  have hm0 : (0:ℝ) < ((groupLabels p a H s fam K).card : ℝ) := by linarith
  have hmne : ((groupLabels p a H s fam K).card : ℝ) ≠ 0 := hm0.ne'
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hκ : 0 ≤ metricKappa p := by
    obtain ⟨hκpos, -⟩ := frameKappa_le_radius p hSD.valid
    exact hκpos.le
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  intro b slopes U m A_G
  have hAG : 0 ≤ A_G := by
    show 0 ≤ groupCost p a P H s fam K b φ
    unfold groupCost
    exact Finset.sum_nonneg
      (fun i _ => groupLabelCost_nonneg p a P H s fam K b φ hφ i hSD hH0 hIm hκ hU)
  have hm0' : 0 ≤ m := hm0.le
  have hAeq : A_G = ∑ i ∈ groupLabels p a H s fam K, groupLabelCost p a P H s fam K b φ i := rfl
  -- conjunct 1
  have h1 : width slopes (groupTimeRow p a P H s fam K b) ≤
      C1 * (logScale p.N) ^ A1 * U * A_G / m :=
    hG1 p a hfix hN1p full P H s rho hLD fam hfam hOL K hK φ hφ
  have c1 : width slopes (groupTimeRow p a P H s fam K b) ≤
      4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) * U * A_G / m := by
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ hm0')
    have hC : C1 * (logScale p.N) ^ A1 ≤ 4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) :=
      mul_le_mul (by linarith) hLA1 hLA1pos hΛ43.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hU.le) hAG
  -- conjunct 2, intermediate with constant Λ
  have hper : ∀ q ∈ groupCentres p a H s fam K,
      incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) ≤
      C2 * (logScale p.N) ^ A2 * U * (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
        groupLabelCost p a P H s fam K b φ (fam.centre q).companion) :=
    fun q hq => hG2 p a hfix hN2p full P H s rho hLD fam hfam hOL K hK φ hφ q hq
  have hsum0 := incidence_sum_le (groupCentres p a H s fam K) (groupLabels p a H s fam K)
    (fun q => (fam.centre q).anchor) (fun q => (fam.centre q).companion)
    (fun q hq => centre_anchor_label_w p a H s fam K q hq)
    (fun q hq => centre_companion_label_w p a H s fam K q hq)
    (fun q _ => ne_of_lt (hfam.2.1 q).1)
    (fun i => groupLabelCost p a P H s fam K b φ i)
    (fun i => groupLabelCost_nonneg p a P H s fam K b φ hφ i hSD hH0 hIm hκ hU) (4 * m)
    (fun i hi => by
      have h := group_incidence_assembly p a full H s rho hLD fam hfam K i hi
      have h' : ((groupLabels p a H s fam K).card : ℝ) = m := rfl
      rw [← h']
      exact_mod_cast h)
  have hK4 : 4 * (C2 * (logScale p.N) ^ A2) ≤ Λ * (logScale p.N) ^ (max A1 A2) := by
    calc 4 * (C2 * (logScale p.N) ^ A2) = (4 * C2) * (logScale p.N) ^ A2 := by ring
      _ ≤ Λ * (logScale p.N) ^ (max A1 A2) := mul_le_mul hΛC2 hLA2 hLA2pos hΛ0.le
  have hUm : 0 ≤ U * m * A_G := mul_nonneg (mul_nonneg hU.le hm0') hAG
  have hsumW : ∑ q ∈ groupCentres p a H s fam K,
      (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))) ≤
      Λ * (logScale p.N) ^ (max A1 A2) * U * m * A_G := by
    calc _ ≤ ∑ q ∈ groupCentres p a H s fam K, C2 * (logScale p.N) ^ A2 * U *
          (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) :=
          Finset.sum_le_sum hper
      _ = C2 * (logScale p.N) ^ A2 * U *
          ∑ q ∈ groupCentres p a H s fam K, (groupLabelCost p a P H s fam K b φ (fam.centre q).anchor +
            groupLabelCost p a P H s fam K b φ (fam.centre q).companion) := by
          rw [Finset.mul_sum]
      _ ≤ C2 * (logScale p.N) ^ A2 * U * (4 * m * ∑ i ∈ groupLabels p a H s fam K,
            groupLabelCost p a P H s fam K b φ i) :=
          mul_le_mul_of_nonneg_left hsum0 (mul_nonneg (mul_nonneg hC2.le hLA2pos) hU.le)
      _ = (4 * (C2 * (logScale p.N) ^ A2)) * (U * m * A_G) := by rw [hAeq]; ring
      _ ≤ (Λ * (logScale p.N) ^ (max A1 A2)) * (U * m * A_G) :=
          mul_le_mul_of_nonneg_right hK4 hUm
      _ = Λ * (logScale p.N) ^ (max A1 A2) * U * m * A_G := by ring
  have c2 : ∑ q ∈ groupCentres p a H s fam K,
      (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))) ≤
      4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) * U * m * A_G := by
    refine le_trans hsumW ?_
    have hA : Λ * (logScale p.N) ^ (max A1 A2) ≤ 4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) :=
      mul_le_mul_of_nonneg_right hΛ4 hLApos
    calc Λ * (logScale p.N) ^ (max A1 A2) * U * m * A_G
        = (Λ * (logScale p.N) ^ (max A1 A2)) * (U * m * A_G) := by ring
      _ ≤ (4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2)) * (U * m * A_G) :=
          mul_le_mul_of_nonneg_right hA hUm
      _ = 4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) * U * m * A_G := by ring
  -- conjunct 3
  have hell : 0 < ell p H := ell_pos hSD H hH0
  have htent : tentEta p ≤ 1 := by
    unfold tentEta
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hcount : ell p H * U ^ 2 * m ≤ Λ := by
    have hM := hMass p a hfix hNmp hSD full hfull H s rho hspeed hs hrho hneg fam hfam K hK
    have h := hM.2
    calc ell p H * U ^ 2 * m ≤ Cm * tentEta p := h
      _ ≤ Cm := mul_le_of_le_one_right hCm.le htent
      _ ≤ Λ := hΛCm
  have hplane_facts : ∀ q ∈ groupCentres p a H s fam K,
      0 ≤ planeAngle p a P H s c (fam.centre q) ∧ planeAngle p a P H s c (fam.centre q) ≤ 1 := by
    intro q _
    obtain ⟨⟨hPi, hUi⟩, ⟨hPo, hUo⟩⟩ := hLaw p a hfix hNlp full H s rho hLD fam hfam hOL q
    haveI := hPi
    haveI := hPo
    unfold planeAngle
    exact planeAngle_bounds_w P _ _ hUi hUo
  have hcpt : IsCompact slopes := (ConvexProof.supportSlopes_compact hφ
    (groupBary p a P H s c fam K b)).2.1
  have hne : slopes.Nonempty := (ConvexProof.supportSlopes_compact hφ
    (groupBary p a P H s c fam K b)).1
  have hsub : slopes ⊆ Metric.closedBall 0 1 := (ConvexProof.supportSlopes_compact hφ
    (groupBary p a P H s c fam K b)).2.2
  have hy0 : ∃ x : Space 2, groupTimeRow p a P H s fam K b = spaceTimeVector (U / 4) x := by
    obtain ⟨x, hx⟩ := groupTimeRow_eq_w p a P H s fam K b hmne
    exact ⟨x, hx⟩
  have hτ : 0 < U / 4 := div_pos hU (by norm_num)
  have key : ∀ q ∈ groupCentres p a H s fam K,
      (volume slopes).toReal * planeAngle p a P H s c (fam.centre q) ≤
        Λ * ((logScale p.N) ^ (max A1 A2) * A_G / m) *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))) := by
    intro q hq
    obtain ⟨⟨hPi, hUi⟩, ⟨hPo, hUo⟩⟩ := hLaw p a hfix hNlp full H s rho hLD fam hfam hOL q
    haveI := hPi
    haveI := hPo
    haveI : IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) := hPi
    have hplane := plane_angle_volume P slopes hcpt hne (groupTimeRow p a P H s fam K b) (U / 4)
      (C1 * (logScale p.N) ^ A1 * U * A_G / m) hτ hy0 h1
      (incomingLaw p a H s c (fam.centre q)) (outgoingLaw p a H s c (fam.centre q)) hUi hUo
      (width_integrable_w P slopes hcpt hne hsub _ hUi)
      (width_integrable_w P slopes hcpt hne hsub _ hUo)
    have hWin : 0 ≤ incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) :=
      incidentWidth_nonneg_w P slopes hcpt hne _
    have hWout : 0 ≤ incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) :=
      incidentWidth_nonneg_w P slopes hcpt hne _
    have hW : 0 ≤ incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) := mul_nonneg hWin hWout
    have hcoef : 4 * C1 * (logScale p.N) ^ A1 ≤ Λ * (logScale p.N) ^ (max A1 A2) :=
      mul_le_mul (by linarith) hLA1 hLA1pos hΛ0.le
    have hmain : (U / 4) * ((volume slopes).toReal * planeAngle p a P H s c (fam.centre q)) ≤
        (U / 4) * (4 * (C1 * (logScale p.N) ^ A1 * A_G / m *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))))) := by
      calc (U / 4) * ((volume slopes).toReal * planeAngle p a P H s c (fam.centre q))
          = U / 4 * (volume slopes).toReal * planeAngle p a P H s c (fam.centre q) := by ring
        _ ≤ C1 * (logScale p.N) ^ A1 * U * A_G / m *
            incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)) := hplane
        _ = (U / 4) * (4 * (C1 * (logScale p.N) ^ A1 * A_G / m *
            (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
              incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))))) := by ring
    have hYD := le_of_mul_le_mul_left hmain hτ
    calc (volume slopes).toReal * planeAngle p a P H s c (fam.centre q)
        ≤ 4 * (C1 * (logScale p.N) ^ A1 * A_G / m *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) := hYD
      _ = (4 * C1 * (logScale p.N) ^ A1) * (A_G / m *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) := by ring
      _ ≤ (Λ * (logScale p.N) ^ (max A1 A2)) * (A_G / m *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) :=
          mul_le_mul_of_nonneg_right hcoef
            (mul_nonneg (div_nonneg hAG hm0') hW)
      _ = Λ * ((logScale p.N) ^ (max A1 A2) * A_G / m) *
          (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) *
            incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))) := by ring
  have hsumW' : ∑ q ∈ groupCentres p a H s fam K,
      (incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)) +
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q))) ≤
      Λ * U * m * ((logScale p.N) ^ (max A1 A2) * A_G) := by
    calc _ ≤ Λ * (logScale p.N) ^ (max A1 A2) * U * m * A_G := hsumW
      _ = Λ * U * m * ((logScale p.N) ^ (max A1 A2) * A_G) := by ring
  have hcube := cube_root_combination Λ (ell p H) U m ((logScale p.N) ^ (max A1 A2) * A_G)
    (volume slopes).toReal hΛ1 hell hU hm1 (mul_nonneg hLApos hAG) ENNReal.toReal_nonneg
    (groupCentres p a H s fam K) (fun q => planeAngle p a P H s c (fam.centre q))
    (fun q => incidentWidth P slopes (incomingLaw p a H s c (fam.centre q)))
    (fun q => incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))
    (fun q hq => (hplane_facts q hq).1) (fun q hq => (hplane_facts q hq).2)
    (fun q _ => ⟨incidentWidth_nonneg_w P slopes hcpt hne _, incidentWidth_nonneg_w P slopes hcpt hne _⟩)
    key hsumW' hcount
  have c3 : (ell p H * (volume slopes).toReal *
      (groupPlaneSum p a P H s c fam K) ^ 2) ^ (1 / 3 : ℝ) ≤
      4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) * A_G := by
    have hgps : groupPlaneSum p a P H s c fam K =
        ∑ q ∈ groupCentres p a H s fam K, planeAngle p a P H s c (fam.centre q) := rfl
    rw [hgps]
    calc _ ≤ (4 * Λ ^ 3) * ((logScale p.N) ^ (max A1 A2) * A_G) := hcube
      _ = 4 * Λ ^ 3 * (logScale p.N) ^ (max A1 A2) * A_G := by ring
  exact ⟨c1, c2, c3⟩
end RepulsiveChaos
