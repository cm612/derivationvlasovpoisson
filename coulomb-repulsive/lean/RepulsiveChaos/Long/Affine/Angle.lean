module
public import RepulsiveChaos.Long.Affine.Price
public import RepulsiveChaos.Long.Affine.CostSum
public import RepulsiveChaos.Long.Group.Tent
public import RepulsiveChaos.Long.Observations

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

def embP01 : CoordinateProj 2 := ⟨![0, 1], by decide⟩
def embP02 : CoordinateProj 2 := ⟨![0, 2], by decide⟩
def embP12 : CoordinateProj 2 := ⟨![1, 2], by decide⟩

theorem planeCross_coord_w (P : CoordinateProj 2) (v w : Pos) :
    planeCross P v w = |v (P 0) * w (P 1) - v (P 1) * w (P 0)| := by
  unfold planeCross
  have hn : ∀ x : Pos, ‖projection P x‖ ^ 2 = x (P 0) ^ 2 + x (P 1) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [projection, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ (projection P v) (projection P w) = v (P 0) * w (P 0) + v (P 1) * w (P 1) := by
    simp [projection, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [hn v, hn w, hi, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

theorem crossNorm_coord_w (v w : Pos) :
    crossNorm v w = Real.sqrt ((v 0 * w 1 - v 1 * w 0) ^ 2 + (v 0 * w 2 - v 2 * w 0) ^ 2 +
      (v 1 * w 2 - v 2 * w 1) ^ 2) := by
  unfold crossNorm
  congr 1
  have hn : ∀ x : Pos, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hn v, hn w, hi]
  ring

/-- (AB2) `|v × w| ≤ ∑` of the plane minors: `crossNorm v w ≤ ∑_{P : Fin 2 ↪ Fin 3} planeCross P v w` (Lagrange: `crossNorm² = ∑` of the three squared minors, each coordinate
plane appears twice in the sum over embeddings, so the sum is `≥ 2 ·` the sum over planes). -/
theorem crossNorm_le_planeCross_sum (v w : Pos) :
    crossNorm v w ≤ ∑ P : CoordinateProj 2, planeCross P v w := by
  have hsub : ({embP01, embP02, embP12} : Finset (CoordinateProj 2)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnn : ∀ P ∈ (Finset.univ : Finset (CoordinateProj 2)),
      0 ≤ planeCross P v w := by
    intro P _
    unfold planeCross
    exact Real.sqrt_nonneg _
  have h3 : ∑ P ∈ ({embP01, embP02, embP12} : Finset (CoordinateProj 2)), planeCross P v w ≤
      ∑ P : CoordinateProj 2, planeCross P v w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P hP _ => hnn P (Finset.mem_univ _))
  have hne01 : embP01 ≠ embP02 := by decide
  have hne02 : embP02 ≠ embP12 := by decide
  have hne01' : embP01 ≠ embP12 := by decide
  rw [Finset.sum_insert (by simp [hne01, hne01']), Finset.sum_insert (by simp [hne02]),
    Finset.sum_singleton] at h3
  refine le_trans ?_ h3
  rw [planeCross_coord_w embP01 v w, planeCross_coord_w embP02 v w, planeCross_coord_w embP12 v w,
    crossNorm_coord_w]
  simp only [embP01, embP02, embP12]
  simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs (v 0 * w 1 - v 1 * w 0), sq_abs (v 0 * w 2 - v 2 * w 0),
    sq_abs (v 1 * w 2 - v 2 * w 1), abs_nonneg (v 0 * w 1 - v 1 * w 0),
    abs_nonneg (v 0 * w 2 - v 2 * w 0), abs_nonneg (v 1 * w 2 - v 2 * w 1)]


theorem planeCross_cont_w (P : CoordinateProj 2) :
    Continuous (fun x : Pos × Pos => planeCross P x.1 x.2) := by
  have h : (fun x : Pos × Pos => planeCross P x.1 x.2) =
      fun x : Pos × Pos => |x.1 (P 0) * x.2 (P 1) - x.1 (P 1) * x.2 (P 0)| :=
    funext fun x => planeCross_coord_w P x.1 x.2
  rw [h]
  first | fun_prop | continuity

theorem crossNorm_cont_w :
    Continuous (fun x : Pos × Pos => crossNorm x.1 x.2) := by
  have h : (fun x : Pos × Pos => crossNorm x.1 x.2) =
      fun x : Pos × Pos => Real.sqrt ((x.1 0 * x.2 1 - x.1 1 * x.2 0) ^ 2 +
        (x.1 0 * x.2 2 - x.1 2 * x.2 0) ^ 2 + (x.1 1 * x.2 2 - x.1 2 * x.2 1) ^ 2) :=
    funext fun x => crossNorm_coord_w x.1 x.2
  rw [h]
  first | fun_prop | continuity

theorem crossNorm_nonneg_w (v w : Pos) : 0 ≤ crossNorm v w := by
  unfold crossNorm
  exact Real.sqrt_nonneg _

theorem crossNorm_le_one_w (v w : Pos) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : crossNorm v w ≤ 1 := by
  unfold crossNorm
  rw [hv, hw]
  have hx : (inner ℝ v w) ^ 2 ≥ 0 := sq_nonneg _
  calc Real.sqrt (1 ^ 2 * 1 ^ 2 - (inner ℝ v w) ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 := Real.sqrt_one

theorem planeCross_slice_w (P : CoordinateProj 2) (v : Pos) (μ : Measure Pos) [IsProbabilityMeasure μ]
    (hv : ‖v‖ = 1) (hμ : ∀ᵐ w ∂μ, ‖w‖ = 1) : Integrable (fun w : Pos => planeCross P v w) μ := by
  have hc : Continuous (fun w : Pos => planeCross P v w) := by
    have h : (fun w : Pos => planeCross P v w) =
        fun w : Pos => |v (P 0) * w (P 1) - v (P 1) * w (P 0)| :=
      funext fun w => planeCross_coord_w P v w
    rw [h]
    first | fun_prop | continuity
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (planeCross_nonneg_w P v w)]
  exact planeCross_le_one_w P v w hv hw

theorem angle_le_planes_w (μin μout : Measure Pos) [IsProbabilityMeasure μin]
    [IsProbabilityMeasure μout] (hin : ∀ᵐ v ∂μin, ‖v‖ = 1) (hout : ∀ᵐ v ∂μout, ‖v‖ = 1) :
    ∫ v, ∫ w, crossNorm v w ∂μout ∂μin ≤ ∑ P : CoordinateProj 2, ∫ v, ∫ w, planeCross P v w ∂μout ∂μin := by
  have hFint : ∀ P : CoordinateProj 2, Integrable (fun v => ∫ w, planeCross P v w ∂μout) μin := by
    intro P
    have hsm : StronglyMeasurable (fun v => ∫ w, planeCross P v w ∂μout) :=
      (planeCross_cont_w P).stronglyMeasurable.integral_prod_right'
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
    filter_upwards [hin] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => planeCross_nonneg_w P v w)]
    exact (integral_le_one_w μout (planeCross P v) (fun w => planeCross_nonneg_w P v w)
      (by filter_upwards [hout] with w hw; exact planeCross_le_one_w P v w hv hw)).2
  have hsum_int : Integrable (fun v => ∑ P : CoordinateProj 2, ∫ w, planeCross P v w ∂μout) μin :=
    integrable_finsetSum _ (fun P _ => hFint P)
  have hpt : ∀ᵐ v ∂μin, ∫ w, crossNorm v w ∂μout ≤ ∑ P : CoordinateProj 2, ∫ w, planeCross P v w ∂μout := by
    filter_upwards [hin] with v hv
    have hsl : ∀ P : CoordinateProj 2, Integrable (fun w : Pos => planeCross P v w) μout :=
      fun P => planeCross_slice_w P v μout hv hout
    have hsum_eq : ∑ P : CoordinateProj 2, ∫ w, planeCross P v w ∂μout =
        ∫ w, ∑ P : CoordinateProj 2, planeCross P v w ∂μout :=
      (integral_finsetSum _ (fun P _ => hsl P)).symm
    rw [hsum_eq]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => crossNorm_nonneg_w v w)
      (integrable_finsetSum _ (fun P _ => hsl P))
      (Filter.Eventually.of_forall fun w => crossNorm_le_planeCross_sum v w)
  calc ∫ v, ∫ w, crossNorm v w ∂μout ∂μin
      ≤ ∫ v, ∑ P : CoordinateProj 2, ∫ w, planeCross P v w ∂μout ∂μin :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => integral_nonneg fun w => crossNorm_nonneg_w v w)
          hsum_int hpt
    _ = ∑ P : CoordinateProj 2, ∫ v, ∫ w, planeCross P v w ∂μout ∂μin :=
        integral_finsetSum _ (fun P _ => hFint P)

/-- (AB6) Telescoping of angle costs by planes: `∑_q angleCost q = ∫∫ crossNorm ≤ ∑_P ∑_q ∫∫ planeCross P = ∑_P ∑_K groupPlaneSum P K`
(`AB2`, `Finset.sum_comm`, linearity of the integral; integrability of the bounded `crossNorm`, `planeCross`).  Every centre lies in exactly one group (`centreKey`). -/
theorem angle_cost_le_plane_sums {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c : ℝ) (fam : CentreFamily n)
    (hunit : ∀ q, (∀ᵐ v ∂incomingLaw p a H s c (fam.centre q), ‖v‖ = 1) ∧
      (∀ᵐ v ∂outgoingLaw p a H s c (fam.centre q), ‖v‖ = 1))
    (hprob : ∀ q, IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) ∧
      IsProbabilityMeasure (outgoingLaw p a H s c (fam.centre q))) :
    ∑ q, angleCost p a H s c (fam.centre q) ≤
      ∑ P : CoordinateProj 2, ∑ K ∈ groupKeys p a H s fam, groupPlaneSum p a P H s c fam K := by
  calc ∑ q, angleCost p a H s c (fam.centre q)
      ≤ ∑ q, ∑ P : CoordinateProj 2, planeAngle p a P H s c (fam.centre q) := by
        refine Finset.sum_le_sum fun q _ => ?_
        obtain ⟨hPi, hPo⟩ := hprob q
        haveI := hPi
        haveI := hPo
        exact angle_le_planes_w _ _ (hunit q).1 (hunit q).2
    _ = ∑ P : CoordinateProj 2, ∑ q, planeAngle p a P H s c (fam.centre q) := Finset.sum_comm
    _ = ∑ P : CoordinateProj 2, ∑ K ∈ groupKeys p a H s fam, groupPlaneSum p a P H s c fam K := by
        refine Finset.sum_congr rfl fun P _ => ?_
        refine (Finset.sum_fiberwise_of_maps_to (g := fun q => centreKey p a H s (fam.centre q))
          (t := groupKeys p a H s fam) (fun q _ => ?_) (fun q => planeAngle p a P H s c (fam.centre q))).symm
        unfold groupKeys
        exact Finset.mem_image_of_mem _ (Finset.mem_univ q)


theorem floor_dist_sq_w (V : Pos) (b : Frame) (hb : ∀ j, b j = ⌊V j + 1 / 2⌋) :
    ‖V - frameVec b‖ ^ 2 ≤ 3 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hc : ∀ j : Fin 3, ‖(V - frameVec b) j‖ ^ 2 ≤ 1 / 4 := by
    intro j
    have h1 : (V - frameVec b) j = V j - (b j : ℝ) := by
      simp [frameVec]
    rw [h1, Real.norm_eq_abs, sq_abs, hb j]
    have f1 := Int.floor_le (V j + 1 / 2)
    have f2 := Int.lt_floor_add_one (V j + 1 / 2)
    nlinarith
  linarith [hc 0, hc 1, hc 2]

theorem velocityWeight_lower_w (w : Pos) (hw : ‖w‖ ^ 2 ≤ 3 / 4) :
    Real.exp (-Real.sqrt 2) ≤ velocityWeight w := by
  unfold velocityWeight
  apply Real.exp_le_exp.2
  apply neg_le_neg
  apply Real.sqrt_le_sqrt
  linarith

theorem velocityWeight_le_one_w (w : Pos) : velocityWeight w ≤ 1 := by
  unfold velocityWeight
  apply Real.exp_le_one_iff.2
  exact neg_nonpos.2 (Real.sqrt_nonneg _)

/-- (AB1) The assigned frame is close to the anchor velocity: `‖V_anchor(t_*) - frameVec b‖ ≤ √3/2` (`b = ⌊V + 1/2⌋`), so `groupChi ≥ c0 > 0` (`t_* ∈ interior`, `velocityWeight`), and
`‖frameVec b‖ ≤ N^{D+2}` for `N` large (`‖V‖ ≤ N^D` by `StressData` / `speedScale`). -/
theorem assigned_frame_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ‖frameVec (assignedFrame p a H s fam K)‖ ≤ (p.N:ℝ)^(p.D+2) ∧
      c0 ≤ groupChi p a H s fam K (assignedFrame p a H s fam K) := by
  obtain ⟨Nf, hframe⟩ := assigned_frame_norm D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ni, hInner⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨Real.exp (-Real.sqrt 2), Real.exp_pos _, max Nf Ni,
    fun {n} p a hfix hN full H s rho hLD fam hfam K hK => ?_⟩
  have hNf : Nf ≤ p.N := le_trans (le_max_left _ _) hN
  have hNi : Ni ≤ p.N := le_trans (le_max_right _ _) hN
  refine ⟨hframe p a hfix hNf full embP01 H s rho hLD fam hfam K hK, ?_⟩
  -- representative centre of the key
  have hKm := hK
  unfold groupKeys at hKm
  obtain ⟨q0, -, hq0⟩ := Finset.mem_image.1 hKm
  have hq0c : q0 ∈ groupCentres p a H s fam K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0⟩
  have hne : (groupCentres p a H s fam K).Nonempty := ⟨q0, hq0c⟩
  set i := (fam.centre ((groupCentres p a H s fam K).min' hne)).anchor with hi_def
  have hi_lab : i ∈ groupLabels p a H s fam K :=
    centre_anchor_label_w p a H s fam K _ (Finset.min'_mem _ hne)
  have hAF : assignedFrame p a H s fam K =
      fun j => Int.floor (scaledV a H (longCellMid (heightUnit K.scale) K.cell) i j + 1 / 2) := by
    unfold assignedFrame
    rw [dif_pos hne]
  set tc := longCellMid (heightUnit K.scale) K.cell with htc
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have htc_mem : tc ∈ groupInterior p a H s fam K := by
    apply hInner p a hfix hNi full H s rho hLD fam hfam K hK
    constructor <;> linarith
  have hdist : ‖scaledV a H tc i - frameVec (assignedFrame p a H s fam K)‖ ^ 2 ≤ 3 / 4 := by
    apply floor_dist_sq_w
    intro j
    rw [hAF]
  have hw := velocityWeight_lower_w _ hdist
  have hmem : frameChi a H tc (assignedFrame p a H s fam K) i ∈
      {y | ∃ t ∈ groupInterior p a H s fam K, ∃ i' ∈ groupLabels p a H s fam K,
        y = frameChi a H t (assignedFrame p a H s fam K) i'} :=
    ⟨tc, htc_mem, i, hi_lab, rfl⟩
  have hbdd : BddAbove {y | ∃ t ∈ groupInterior p a H s fam K, ∃ i' ∈ groupLabels p a H s fam K,
      y = frameChi a H t (assignedFrame p a H s fam K) i'} := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, -, i', -, rfl⟩
    exact velocityWeight_le_one_w _
  unfold groupChi
  calc Real.exp (-Real.sqrt 2) ≤ frameChi a H tc (assignedFrame p a H s fam K) i := hw
    _ ≤ _ := le_csSup hbdd hmem


/-- (AB5) Number of scales: `#{j | ∃ K ∈ groupKeys, K.scale = j} ≤ C L`: `U = heightUnit j ≤ h ≤ H s/θ ≤ 8 N^{2D}/θ` (a centre's height is `≤ (duration)/θ`) and
`U ≥ 1/2 · √(η/(k ell)) > 1` (`tent_height_facts`, `k ell ≤ N^{-Δ}`), so `j ∈ [0, log₂(8N^{2D}/θ)]`. -/
theorem scale_count (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
      (((groupKeys p a H s fam).image (fun K => K.scale)).card : ℝ) ≤ C * logScale p.N := by
  obtain ⟨NL, hNL⟩ := log_pow_domination Delta hDelta
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1600 : 0 ≤ Real.log 1600 := Real.log_nonneg (by norm_num)
  have hC1 : 0 ≤ (Real.log 1600 + 2 * D) / Real.log 2 :=
    div_nonneg (by linarith) hlog2.le
  refine ⟨(Real.log 1600 + 2 * D) / Real.log 2 + 1, by linarith, NL, ?_⟩
  intro n p a hfix hN0 full H s rho hL fam hfam
  unfold LongData at hL
  obtain ⟨ha, hvalid, hH, hs, hrho, hneg⟩ := hL
  have hbig : 64 * (logScale p.N) ^ 12 ≤ (p.N:ℝ) ^ p.delta := by
    rw [hfix.2.1]; exact hNL p.N hN0
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of ha.valid.1
  have hNpos : (0:ℝ) < p.N := by exact_mod_cast (show 0 < p.N by have := ha.valid.1; omega)
  set C1 := (Real.log 1600 + 2 * D) / Real.log 2 with hC1def
  have hsub : (groupKeys p a H s fam).image (fun K => K.scale) ⊆
      Finset.Icc (0:ℤ) ⌊C1 * logScale p.N⌋ := by
    intro j hj
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hj
    have hU1 : 1 ≤ heightUnit K.scale := group_unit_ge_one p a ha H s hH hs fam K hK hbig
    have hKm := hK
    unfold groupKeys at hKm
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hKm
    obtain ⟨hU_lo, -, -⟩ := centre_tent_facts p a ha H s hH hs fam K q hq
    obtain ⟨hret, hl, ht⟩ : retainedExcursion a H s rho (fam.centre q).anchor (fam.centre q).companion (fam.centre q).passage ∧
        longPassage p a H s (fam.centre q).anchor (fam.centre q).passage ∧
        (fam.centre q).time ∈ Icc (fam.centre q).passage.1 (fam.centre q).passage.2 :=
      ⟨(hfam.2.1 q).2.1, (hfam.2.1 q).2.2.1, (hfam.2.1 q).2.2.2.2⟩
    obtain ⟨hdeep, -, -⟩ := hret
    have hlip := (tent_height_facts p a ha H s hH hs (fam.centre q).anchor).1
    have hlen := inc_longPassage_len hlip hl _ ht
    have hes : (fam.centre q).passage.2 ≤ H * s := hdeep.2.2.1
    have he1 : 0 ≤ (fam.centre q).passage.1 := hdeep.1
    have hv := ha.valid
    unfold StressParams.Valid at hv
    obtain ⟨hN2, hk1, hT0, -, -, -, -, -, -, hkT, -⟩ := hv
    obtain ⟨jH, -, hH1, hHN⟩ := hH
    rw [hfix.1] at hkT hHN
    have hTN : p.T ≤ (p.N:ℝ) ^ D := by
      have hk1R : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
      linarith
    have hHs : H * s ≤ 8 * (p.N:ℝ) ^ D * (p.N:ℝ) ^ D := by
      have hsT : s ≤ p.T := hs.2
      have hH0 : 0 ≤ H := by linarith
      calc H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hsT hH0
        _ ≤ (8 * (p.N:ℝ) ^ D) * (p.N:ℝ) ^ D :=
            mul_le_mul hHN hTN hT0 (by positivity)
    have hh : tentHeight p a H s (fam.centre q).time (fam.centre q).anchor ≤
        1600 * ((p.N:ℝ) ^ D * (p.N:ℝ) ^ D) := by
      have h1 : (fam.centre q).passage.2 - (fam.centre q).passage.1 ≤ H * s := by linarith
      nlinarith [hlen, h1, hHs]
    have hpowpos : 0 < (p.N:ℝ) ^ D := Real.rpow_pos_of_pos hNpos D
    have hU_pos : 0 < heightUnit K.scale := by unfold heightUnit; positivity
    have hlogU : (K.scale : ℝ) * Real.log 2 ≤ Real.log 1600 + 2 * D * Real.log p.N := by
      have hle := Real.log_le_log hU_pos (le_trans hU_lo hh)
      have hzl : Real.log (heightUnit K.scale) = (K.scale : ℝ) * Real.log 2 := by
        unfold heightUnit
        rw [Real.log_zpow]
      have hr : Real.log (1600 * ((p.N:ℝ) ^ D * (p.N:ℝ) ^ D)) =
          Real.log 1600 + 2 * D * Real.log p.N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hNpos]
        ring
      linarith [hle, hzl, hr]
    have hL2 : Real.log (p.N:ℝ) ≤ logScale p.N := by
      unfold logScale
      exact Real.log_le_log hNpos (by linarith)
    have hjle : (K.scale : ℝ) ≤ C1 * logScale p.N := by
      have hC : Real.log 1600 + 2 * D * Real.log p.N ≤ (Real.log 1600 + 2 * D) * logScale p.N := by
        nlinarith [hlog1600, hL2, hL1]
      have : (K.scale : ℝ) * Real.log 2 ≤ (C1 * logScale p.N) * Real.log 2 := by
        rw [hC1def]; field_simp; linarith [hlogU, hC]
      exact le_of_mul_le_mul_right this hlog2
    have hj0 : (0:ℝ) ≤ K.scale := by
      have hlog0 : 0 ≤ Real.log (heightUnit K.scale) := Real.log_nonneg hU1
      have hzl : Real.log (heightUnit K.scale) = (K.scale : ℝ) * Real.log 2 := by
        unfold heightUnit
        rw [Real.log_zpow]
      have : 0 ≤ (K.scale : ℝ) * Real.log 2 := hzl ▸ hlog0
      exact nonneg_of_mul_nonneg_left this hlog2
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hj0, Int.le_floor.2 hjle⟩
  have hcard : ((((groupKeys p a H s fam).image (fun K => K.scale))).card : ℝ) ≤
      ((Finset.Icc (0:ℤ) ⌊C1 * logScale p.N⌋).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hX0 : 0 ≤ C1 * logScale p.N := mul_nonneg hC1 (by linarith)
  have hIcc : ((Finset.Icc (0:ℤ) ⌊C1 * logScale p.N⌋).card : ℝ) ≤ C1 * logScale p.N + 1 := by
    rw [Int.card_Icc]
    have hf0 : 0 ≤ ⌊C1 * logScale p.N⌋ := Int.floor_nonneg.2 hX0
    have hfl := Int.floor_le (C1 * logScale p.N)
    have h6 : (((⌊C1 * logScale p.N⌋ + 1 - 0).toNat : ℕ) : ℝ) =
        (((⌊C1 * logScale p.N⌋ + 1 - 0 : ℤ)) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h6]
    push_cast
    linarith
  calc (((groupKeys p a H s fam).image (fun K => K.scale)).card : ℝ)
      ≤ C1 * logScale p.N + 1 := le_trans hcard hIcc
    _ ≤ (C1 + 1) * logScale p.N := by nlinarith [hL1]

theorem cube_rpow_third_w (s : ℝ) (hs : 0 ≤ s) : (s ^ 3) ^ (1/3:ℝ) = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num

theorem frame_root_bound_w {ι : Type*} (G : Finset ι) (s A : ι → ℝ) (S E K : ℝ)
    (hE : 0 ≤ E) (hs : ∀ i ∈ G, 0 ≤ s i) (hSdef : ∑ i ∈ G, s i = S) (hS : 0 < S)
    (h : ∀ i ∈ G, (E * (s i / S) * (s i) ^ 2) ^ (1/3:ℝ) ≤ K * A i) :
    E ^ (1/3:ℝ) * S ^ (2/3:ℝ) ≤ K * ∑ i ∈ G, A i := by
  have hS3 : 0 < S ^ (1/3:ℝ) := Real.rpow_pos_of_pos hS _
  have hsplit : S ^ (1/3:ℝ) * S ^ (2/3:ℝ) = S := by
    rw [← Real.rpow_add hS]; norm_num
  have key : ∀ i ∈ G, (E * (s i / S) * (s i) ^ 2) ^ (1/3:ℝ) = E ^ (1/3:ℝ) * (s i / S ^ (1/3:ℝ)) := by
    intro i hi
    rw [show E * (s i / S) * (s i) ^ 2 = E * ((s i) ^ 3 / S) by ring,
      Real.mul_rpow hE (div_nonneg (pow_nonneg (hs i hi) 3) hS.le),
      Real.div_rpow (pow_nonneg (hs i hi) 3) hS.le, cube_rpow_third_w _ (hs i hi)]
  have hsum : ∑ i ∈ G, E ^ (1/3:ℝ) * (s i / S ^ (1/3:ℝ)) = E ^ (1/3:ℝ) * S ^ (2/3:ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, hSdef]
    congr 1
    rw [div_eq_iff hS3.ne', mul_comm]
    exact hsplit.symm
  calc E ^ (1/3:ℝ) * S ^ (2/3:ℝ) = ∑ i ∈ G, E ^ (1/3:ℝ) * (s i / S ^ (1/3:ℝ)) := hsum.symm
    _ = ∑ i ∈ G, (E * (s i / S) * (s i) ^ 2) ^ (1/3:ℝ) :=
        Finset.sum_congr rfl (fun i hi => (key i hi).symm)
    _ ≤ ∑ i ∈ G, K * A i := Finset.sum_le_sum h
    _ = K * ∑ i ∈ G, A i := by rw [Finset.mul_sum]

theorem rpow_three_halves_w (Y : ℝ) (hY : 0 ≤ Y) : Y ^ (3/2:ℝ) = Y * Y ^ (1/2:ℝ) := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' hY (by norm_num), Real.rpow_one]

theorem frame_root_power_w (E S X K : ℝ) (hE : 0 ≤ E) (hS : 0 ≤ S) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (h : E ^ (1/3:ℝ) * S ^ (2/3:ℝ) ≤ K * X) :
    E ^ (1/2:ℝ) * S ≤ (K * X) ^ (3/2:ℝ) := by
  have h0 : 0 ≤ K * X := mul_nonneg hK hX
  have h1 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hE _) (Real.rpow_nonneg hS _)) h
    (by norm_num : (0:ℝ) ≤ 3/2)
  have eA : (E ^ (1/3:ℝ)) ^ (3/2:ℝ) = E ^ (1/2:ℝ) := by
    rw [← Real.rpow_mul hE]; norm_num
  have eB : (S ^ (2/3:ℝ)) ^ (3/2:ℝ) = S := by
    rw [← Real.rpow_mul hS]; norm_num
  rw [Real.mul_rpow (Real.rpow_nonneg hE _) (Real.rpow_nonneg hS _), eA, eB] at h1
  exact h1

theorem frame_sum_power_w {ι : Type*} (F : Finset ι) (T X : ι → ℝ) (E K : ℝ)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hX : ∀ i ∈ F, 0 ≤ X i) (hT : ∀ i ∈ F, 0 ≤ T i)
    (h : ∀ i ∈ F, E ^ (1/2:ℝ) * T i ≤ (K * X i) ^ (3/2:ℝ)) :
    E ^ (1/2:ℝ) * ∑ i ∈ F, T i ≤ (K * ∑ i ∈ F, X i) ^ (3/2:ℝ) := by
  have hXt : 0 ≤ ∑ i ∈ F, X i := Finset.sum_nonneg hX
  have hY : 0 ≤ K * ∑ i ∈ F, X i := mul_nonneg hK hXt
  have hterm : ∀ i ∈ F, (K * X i) ^ (3/2:ℝ) ≤ K * X i * (K * ∑ j ∈ F, X j) ^ (1/2:ℝ) := by
    intro i hi
    rw [rpow_three_halves_w _ (mul_nonneg hK (hX i hi))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (hX i hi))
    apply Real.rpow_le_rpow (mul_nonneg hK (hX i hi)) _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hK
    exact Finset.single_le_sum hX hi
  calc E ^ (1/2:ℝ) * ∑ i ∈ F, T i = ∑ i ∈ F, E ^ (1/2:ℝ) * T i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ F, (K * X i) ^ (3/2:ℝ) := Finset.sum_le_sum h
    _ ≤ ∑ i ∈ F, K * X i * (K * ∑ j ∈ F, X j) ^ (1/2:ℝ) := Finset.sum_le_sum hterm
    _ = (K * ∑ i ∈ F, X i) * (K * ∑ j ∈ F, X j) ^ (1/2:ℝ) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
    _ = (K * ∑ i ∈ F, X i) ^ (3/2:ℝ) := (rpow_three_halves_w _ hY).symm

theorem toReal_bound_w (φ : Space 3 → ℝ) (hφ : ConvexLip φ) (z : Space 3) (a : ℝ) (ha : 0 ≤ a)
    (h : ENNReal.ofReal a * volume (Metric.closedBall (0 : Space 3) 1) ≤
      volume (supportSlopes φ z)) :
    a * (volume (Metric.closedBall (0 : Space 3) 1)).toReal ≤
      (volume (supportSlopes φ z)).toReal := by
  have hfin : volume (supportSlopes φ z) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top.ne)
      (measure_mono (ConvexProof.supportSlopes_subset_ball hφ z))
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this

theorem convexLip_zero_w : ConvexLip (fun _ : Space 3 => (0:ℝ)) := by
  refine ⟨convexOn_const 0 convex_univ, ?_⟩
  exact (LipschitzWith.const (0:ℝ)).weaken (by norm_num)

theorem frame_test_exists_w {ι : Type*} (G : Finset ι) (z : ι → Space 3) (s : ι → ℝ)
    (hs : ∀ i ∈ G, 0 ≤ s i) :
    ∃ φ : Space 3 → ℝ, ConvexLip φ ∧ ∀ i ∈ G,
      ENNReal.ofReal (s i / ∑ k ∈ G, s k) * volume (Metric.closedBall (0 : Space 3) 1) ≤
        volume (supportSlopes φ (z i)) := by
  by_cases hpos : 0 < ∑ k ∈ G, s k
  · have hne : G.Nonempty := by
      rcases G.eq_empty_or_nonempty with h | h
      · simp [h] at hpos
      · exact h
    have hsum1 : ∑ i ∈ G, s i / ∑ k ∈ G, s k = 1 := by
      rw [← Finset.sum_div, div_self hpos.ne']
    have hw : ∀ i ∈ G, 0 ≤ s i / ∑ k ∈ G, s k := fun i hi => div_nonneg (hs i hi) hpos.le
    -- reindex the finset by Fin
    let e := G.equivFin.symm
    have hcard : 1 ≤ G.card := Finset.card_pos.2 hne
    obtain ⟨φ, hφ, hφa⟩ := atomic_support_volume (d := 3) (by norm_num) hcard
      (fun k => z (e k : ι)) (fun k => s (e k : ι) / ∑ k ∈ G, s k)
      (fun k => hw _ (e k).2)
      (by
        rw [← hsum1, ← Finset.sum_coe_sort G (fun i => s i / ∑ k ∈ G, s k)]
        exact (Equiv.sum_comp e (fun x : G => s (x : ι) / ∑ k ∈ G, s k)))
    refine ⟨φ, hφ, fun i hi => ?_⟩
    have hk : (e (G.equivFin ⟨i, hi⟩) : ι) = i := by simp [e]
    have := hφa (G.equivFin ⟨i, hi⟩)
    simp only [hk] at this
    exact this
  · have hz : ∑ k ∈ G, s k = 0 := by
      have h0 : 0 ≤ ∑ k ∈ G, s k := Finset.sum_nonneg hs
      linarith [not_lt.1 hpos]
    refine ⟨fun _ => 0, convexLip_zero_w, fun i hi => ?_⟩
    rw [hz, div_zero, ENNReal.ofReal_zero, zero_mul]
    exact zero_le


theorem frame_group_ineq_w (ell V s Sb vs K1 : ℝ) (hell : 0 ≤ ell) (hV : 0 ≤ V) (hs : 0 ≤ s)
    (hSb : 0 ≤ Sb) (hvb : s / Sb * V ≤ vs) (h3 : (ell * vs * s ^ 2) ^ (1/3:ℝ) ≤ K1) :
    (ell * V * (s / Sb) * s ^ 2) ^ (1/3:ℝ) ≤ K1 := by
  refine le_trans (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (mul_nonneg hell hV)
    (div_nonneg hs hSb)) (sq_nonneg _)) ?_ (by norm_num)) h3
  have e : ell * V * (s / Sb) * s ^ 2 = ell * (s / Sb * V) * s ^ 2 := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hvb hell

theorem groupChi_nonneg_w {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (fam : CentreFamily n) (K : GroupKey) (b : Frame) : 0 ≤ groupChi p a H s fam K b := by
  unfold groupChi
  apply Real.sSup_nonneg
  rintro y ⟨t, -, i, -, rfl⟩
  unfold frameChi
  exact velocityWeight_nonneg _

set_option maxHeartbeats 1000000 in
/-- (AB4) Allocation at one scale, one frame, one plane (X1): the groups `G` of scale `j` with assigned frame `b`, weights `a_G = s_G/s_b`, `s_G = groupPlaneSum`,
`s_b = ∑ s_G > 0`; points `z_G = groupBary`.  `atomic_support_volume` gives `φ_b` with `vol(slopes φ_b z_G) ≥ a_G vol(ball)`.  Then with `group_width_price` (3rd conjunct, `ConvexLip φ_b`):
`ell^{1/3} s_b^{2/3} ≤ C L^A ∑_G A_G(φ_b)`, and `group_cost_sum` for the single-frame test family (`χ_G ≥ c0`, `assigned_frame_facts`) gives `∑_G A_G(φ_b) ≤ C L J`
after summing over the frames `b` (the tests `φ_b` of different frames are independent).  Statement: summed over frames `b` at scale `j`, plane `P`. -/
theorem scale_plane_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj 2) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam → ∀ j : ℤ,
      ell p H * (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j),
        groupPlaneSum p a P H s c fam K) ≤
      C * (logScale p.N) ^ A * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3 / 2 : ℝ) := by
  obtain ⟨C1, A1, hC1, hA1, N1, hgwp⟩ := group_width_price_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Cc, hCc, Nc, hcs⟩ := group_cost_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨c0, hc0, N3, hafa⟩ := assigned_frame_facts D Delta sigma B hD hDelta hσ hσ' hB
  have hVb : 0 < (volume (Metric.closedBall (0 : Space 3) 1)).toReal := by
    apply ENNReal.toReal_pos
    · exact (Metric.measure_closedBall_pos volume (0 : Space 3) one_pos).ne'
    · exact measure_closedBall_lt_top.ne
  refine ⟨(C1 * Cc / c0) ^ (3/2:ℝ) / Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal,
    (A1 + 1) * (3/2), ?_, ?_, max (max N1 Nc) N3, ?_⟩
  · apply div_pos
    · exact Real.rpow_pos_of_pos (div_pos (mul_pos hC1 hCc) hc0) _
    · exact Real.sqrt_pos.2 hVb
  · exact mul_nonneg (by linarith) (by norm_num)
  intro n p a hfix hN hSD full P H s rho hL fam hfam hobs j
  have hN1 : N1 ≤ p.N := le_trans (le_trans (le_max_left N1 Nc) (le_max_left _ N3)) hN
  have hNc : Nc ≤ p.N := le_trans (le_trans (le_max_right N1 Nc) (le_max_left _ N3)) hN
  have hN3 : N3 ≤ p.N := le_trans (le_max_right _ N3) hN
  have hcomp := hL
  unfold LongData at hcomp
  obtain ⟨-, hfv, hspeed, hs, hrho, hneg⟩ := hcomp
  have hH0 : 0 < H := by
    obtain ⟨jH, -, hH1, -⟩ := hspeed
    linarith
  have hlam : 0 < p.lam := by
    have hv := hSD.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, -, -, -, -, -, -, h8, -, -, -⟩ := hv
    exact h8
  have hell : 0 < ell p H := by unfold ell; exact div_pos hlam (pow_pos hH0 2)
  have hκ : 0 ≤ metricKappa p := by
    obtain ⟨hκpos, -⟩ := frameKappa_le_radius p hSD.valid
    exact hκpos.le
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hSD.valid.1
  have hL0 : 0 ≤ logScale p.N := by linarith
  set S := (groupKeys p a H s fam).filter (fun K => K.scale = j) with hSdef
  have hmemS : ∀ K, K ∈ S ↔ K ∈ groupKeys p a H s fam ∧ K.scale = j := fun K => by
    rw [hSdef, Finset.mem_filter]
  have hsK : ∀ K : GroupKey, 0 ≤ groupPlaneSum p a P H s c fam K := fun K => by
    unfold groupPlaneSum
    exact Finset.sum_nonneg (fun q _ => by
      unfold planeAngle
      exact integral_nonneg (fun v => integral_nonneg (fun w => planeCross_nonneg_w P v w)))
  have hφ : ∀ b : Frame, ∃ φ : Space 3 → ℝ, ConvexLip φ ∧
      ∀ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        ENNReal.ofReal (groupPlaneSum p a P H s c fam K /
          ∑ K' ∈ S.filter (fun K' => assignedFrame p a H s fam K' = b), groupPlaneSum p a P H s c fam K') *
          volume (Metric.closedBall (0 : Space 3) 1) ≤
        volume (groupSlopes p a P H s c fam K b φ) := by
    intro b
    exact frame_test_exists_w (S.filter (fun K => assignedFrame p a H s fam K = b))
      (fun K => groupBary p a P H s c fam K b) (fun K => groupPlaneSum p a P H s c fam K)
      (fun K _ => hsK K)
  choose φ hφc hφa using hφ
  have hcost : ∀ (K : GroupKey) (b : Frame), 0 ≤ groupCost p a P H s fam K b (φ b) := by
    intro K b
    have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
    have hIm : MeasurableSet (groupInterior p a H s fam K) := by
      unfold groupInterior; exact measurableSet_Icc
    unfold groupCost
    exact Finset.sum_nonneg (fun i _ =>
      groupLabelCost_nonneg p a P H s fam K b (φ b) (hφc b) i hSD hH0 hIm hκ hU)
  set Fr := S.image (fun K => assignedFrame p a H s fam K) with hFr
  have hgmaps : ∀ K ∈ S, assignedFrame p a H s fam K ∈ Fr := fun K hK =>
    Finset.mem_image_of_mem _ hK
  -- per-frame root bound
  have hframe : ∀ b : Frame,
      (ell p H * (volume (Metric.closedBall (0 : Space 3) 1)).toReal) ^ (1/2:ℝ) *
        ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b), groupPlaneSum p a P H s c fam K ≤
      ((C1 * (logScale p.N) ^ A1) *
        ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b), groupCost p a P H s fam K b (φ b)) ^ (3/2:ℝ) := by
    intro b
    have hE : 0 ≤ ell p H * (volume (Metric.closedBall (0 : Space 3) 1)).toReal :=
      mul_nonneg hell.le hVb.le
    have hK0 : 0 ≤ C1 * (logScale p.N) ^ A1 :=
      mul_nonneg hC1.le (Real.rpow_nonneg hL0 _)
    have hX : 0 ≤ ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        groupCost p a P H s fam K b (φ b) := Finset.sum_nonneg (fun K _ => hcost K b)
    have hSb : 0 ≤ ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        groupPlaneSum p a P H s c fam K := Finset.sum_nonneg (fun K _ => hsK K)
    by_cases hpos : 0 < ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        groupPlaneSum p a P H s c fam K
    · apply frame_root_power_w _ _ _ _ hE hSb hK0 hX
      apply frame_root_bound_w (S.filter (fun K => assignedFrame p a H s fam K = b))
        (fun K => groupPlaneSum p a P H s c fam K) (fun K => groupCost p a P H s fam K b (φ b))
        _ _ _ hE (fun K _ => hsK K) rfl hpos
      intro K hK
      have hKS := (Finset.mem_filter.1 hK).1
      have hKgk : K ∈ groupKeys p a H s fam := ((hmemS K).1 hKS).1
      have h3 := hgwp p a hfix hN1 hSD full hfv P H s rho hspeed hs hrho hneg fam hfam hobs
        K hKgk (φ b) (hφc b)
      dsimp only at h3
      obtain ⟨-, -, h3⟩ := h3
      rw [(Finset.mem_filter.1 hK).2] at h3
      have hvb := toReal_bound_w (φ b) (hφc b) (groupBary p a P H s c fam K b)
        (groupPlaneSum p a P H s c fam K /
          ∑ K' ∈ S.filter (fun K' => assignedFrame p a H s fam K' = b), groupPlaneSum p a P H s c fam K')
        (div_nonneg (hsK K) hSb) (hφa b K hK)
      exact frame_group_ineq_w _ _ _ _ _ _ hell.le hVb.le (hsK K) hSb hvb h3
    · have h0 : ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
          groupPlaneSum p a P H s c fam K = 0 := le_antisymm (not_lt.1 hpos) hSb
      rw [h0, mul_zero]
      exact Real.rpow_nonneg (mul_nonneg hK0 hX) _
  -- sum over frames
  have hsum1 : ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
      groupPlaneSum p a P H s c fam K = ∑ K ∈ S, groupPlaneSum p a P H s c fam K :=
    Finset.sum_fiberwise_of_maps_to (g := fun K => assignedFrame p a H s fam K)
      (fun K hK => hgmaps K hK) (fun K => groupPlaneSum p a P H s c fam K)
  have hnormF : ∀ b ∈ Fr, ‖frameVec b‖ ≤ (p.N : ℝ) ^ (p.D + 2) := by
    intro b hb
    rw [hFr] at hb
    obtain ⟨K, hKS, rfl⟩ := Finset.mem_image.1 hb
    exact (hafa p a hfix hN3 full H s rho hL fam hfam K ((hmemS K).1 hKS).1).1
  have hcs_app := hcs p a hfix hNc hSD full hfv P H s rho (Or.inr rfl) hspeed hs hrho hneg fam hfam
    ⟨Fr, φ⟩ (fun b _ => hφc b) hnormF j
  -- the group-cost bound with the chi weights
  have hXc : c0 * ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
      groupCost p a P H s fam K b (φ b) ≤ Cc * logScale p.N * stressJReal p a s := by
    have step1 : ∀ b ∈ Fr, ∀ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        c0 * groupCost p a P H s fam K b (φ b) ≤
          groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) := by
      intro b _ K hK
      have hKS := (Finset.mem_filter.1 hK).1
      have hKgk : K ∈ groupKeys p a H s fam := ((hmemS K).1 hKS).1
      have hc := (hafa p a hfix hN3 full H s rho hL fam hfam K hKgk).2
      rw [(Finset.mem_filter.1 hK).2] at hc
      exact mul_le_mul_of_nonneg_right hc (hcost K b)
    have step2 : ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) ≤
        ∑ K ∈ S, ∑ b ∈ Fr, groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (g := fun K => assignedFrame p a H s fam K)
        (s := S) (t := Fr) (fun K hK => hgmaps K hK)
        (fun K => groupChi p a H s fam K (assignedFrame p a H s fam K) *
          groupCost p a P H s fam K (assignedFrame p a H s fam K) (φ (assignedFrame p a H s fam K)))
      calc ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
              groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b)
          = ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
              groupChi p a H s fam K (assignedFrame p a H s fam K) *
                groupCost p a P H s fam K (assignedFrame p a H s fam K) (φ (assignedFrame p a H s fam K)) := by
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro K hK
            rw [(Finset.mem_filter.1 hK).2]
        _ = ∑ K ∈ S, groupChi p a H s fam K (assignedFrame p a H s fam K) *
                groupCost p a P H s fam K (assignedFrame p a H s fam K) (φ (assignedFrame p a H s fam K)) := hfib
        _ ≤ ∑ K ∈ S, ∑ b ∈ Fr, groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) := by
            apply Finset.sum_le_sum
            intro K hK
            exact Finset.single_le_sum (f := fun b => groupChi p a H s fam K b *
              groupCost p a P H s fam K b (φ b))
              (fun b _ => mul_nonneg (groupChi_nonneg_w p a H s fam K b) (hcost K b))
              (hgmaps K hK)
    calc c0 * ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
            groupCost p a P H s fam K b (φ b)
        = ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
            c0 * groupCost p a P H s fam K b (φ b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
            groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) := by
          apply Finset.sum_le_sum
          intro b hb
          exact Finset.sum_le_sum (fun K hK => step1 b hb K hK)
      _ ≤ ∑ K ∈ S, ∑ b ∈ Fr, groupChi p a H s fam K b * groupCost p a P H s fam K b (φ b) := step2
      _ ≤ Cc * logScale p.N * stressJReal p a s := hcs_app
  -- combine
  have hK0 : 0 ≤ C1 * (logScale p.N) ^ A1 := mul_nonneg hC1.le (Real.rpow_nonneg hL0 _)
  have hE : 0 ≤ ell p H * (volume (Metric.closedBall (0 : Space 3) 1)).toReal :=
    mul_nonneg hell.le hVb.le
  have hsumpow := frame_sum_power_w Fr
    (fun b => ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b), groupPlaneSum p a P H s c fam K)
    (fun b => ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b), groupCost p a P H s fam K b (φ b))
    _ _ hE hK0 (fun b _ => Finset.sum_nonneg (fun K _ => hcost K b))
    (fun b _ => Finset.sum_nonneg (fun K _ => hsK K)) (fun b _ => hframe b)
  rw [hsum1] at hsumpow
  have hXtot : ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
      groupCost p a P H s fam K b (φ b) ≤ Cc * logScale p.N * stressJReal p a s / c0 := by
    rw [le_div_iff₀ hc0, mul_comm]
    exact hXc
  have hpow : (C1 * (logScale p.N) ^ A1 *
      ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
        groupCost p a P H s fam K b (φ b)) ^ (3/2:ℝ) ≤
      (C1 * Cc / c0) ^ (3/2:ℝ) * ((logScale p.N) ^ ((A1 + 1) * (3/2))) *
        (stressJReal p a s) ^ (3/2:ℝ) := by
    have hJ : 0 ≤ stressJReal p a s := by unfold stressJReal; exact ENNReal.toReal_nonneg
    have hM : 0 ≤ C1 * Cc / c0 := div_nonneg (mul_nonneg hC1.le hCc.le) hc0.le
    have hmid : C1 * (logScale p.N) ^ A1 *
        ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
          groupCost p a P H s fam K b (φ b) ≤
        C1 * Cc / c0 * (logScale p.N) ^ (A1 + 1) * stressJReal p a s := by
      have e : C1 * Cc / c0 * (logScale p.N) ^ (A1 + 1) * stressJReal p a s =
          C1 * (logScale p.N) ^ A1 * (Cc * logScale p.N * stressJReal p a s / c0) := by
        rw [Real.rpow_add_one (ne_of_gt (lt_of_lt_of_le one_pos hL1))]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hXtot hK0
    have hnn : 0 ≤ C1 * (logScale p.N) ^ A1 *
        ∑ b ∈ Fr, ∑ K ∈ S.filter (fun K => assignedFrame p a H s fam K = b),
          groupCost p a P H s fam K b (φ b) := by
      apply mul_nonneg hK0
      exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun K _ => hcost K b))
    calc _ ≤ (C1 * Cc / c0 * (logScale p.N) ^ (A1 + 1) * stressJReal p a s) ^ (3/2:ℝ) :=
          Real.rpow_le_rpow hnn hmid (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (mul_nonneg hM (Real.rpow_nonneg hL0 _)) hJ,
            Real.mul_rpow hM (Real.rpow_nonneg hL0 _),
            ← Real.rpow_mul hL0]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hell.le] at hsumpow
  have hsumE := le_trans hsumpow hpow
  have hw : 0 < Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal :=
    Real.sqrt_pos.2 hVb
  have hsq : Real.sqrt (ell p H) * Real.sqrt (ell p H) = ell p H := Real.mul_self_sqrt hell.le
  have hrS : Real.sqrt (ell p H) * ∑ K ∈ S, groupPlaneSum p a P H s c fam K ≤
      (C1 * Cc / c0) ^ (3/2:ℝ) * (logScale p.N) ^ ((A1 + 1) * (3/2)) * (stressJReal p a s) ^ (3/2:ℝ) /
        Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal := by
    rw [le_div_iff₀ hw]
    have e : (Real.sqrt (ell p H) * (∑ K ∈ S, groupPlaneSum p a P H s c fam K)) *
        Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal =
        Real.sqrt (ell p H) * Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal *
          (∑ K ∈ S, groupPlaneSum p a P H s c fam K) := by ring
    rw [e]
    exact hsumE
  calc ell p H * ∑ K ∈ S, groupPlaneSum p a P H s c fam K
      = Real.sqrt (ell p H) * (Real.sqrt (ell p H) * ∑ K ∈ S, groupPlaneSum p a P H s c fam K) := by
        rw [← mul_assoc, hsq]
    _ ≤ Real.sqrt (ell p H) * ((C1 * Cc / c0) ^ (3/2:ℝ) * (logScale p.N) ^ ((A1 + 1) * (3/2)) *
          (stressJReal p a s) ^ (3/2:ℝ) / Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal) :=
        mul_le_mul_of_nonneg_left hrS (Real.sqrt_nonneg _)
    _ = (C1 * Cc / c0) ^ (3/2:ℝ) / Real.sqrt (volume (Metric.closedBall (0 : Space 3) 1)).toReal *
          (logScale p.N) ^ ((A1 + 1) * (3/2)) * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ) := by
        ring

theorem long_angle_bound_w (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
      ell p H*(∑ q, angleCost p a H s c (fam.centre q)) ≤
        C*(logScale p.N)^A*Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ) := by
  obtain ⟨Cs, As, hCs, hAs, Ns, hsp⟩ := scale_plane_bound D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Cc, hCc, Nc, hsc⟩ := scale_count D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Nl, hcl⟩ := centre_laws_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  haveI : Nonempty (CoordinateProj 2) := ⟨embP01⟩
  refine ⟨((Finset.univ : Finset (CoordinateProj 2)).card : ℝ) * (Cc * Cs), As + 1,
    mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 Finset.univ_nonempty)) (mul_pos hCc hCs),
    by linarith, max (max Ns Nc) Nl, ?_⟩
  intro n p a hfix hN hSD full hfull H s rho hspeed hs hrho hneg fam hfam hobs
  have hN_s : Ns ≤ p.N := le_trans (le_trans (le_max_left Ns Nc) (le_max_left _ Nl)) hN
  have hN_c : Nc ≤ p.N := le_trans (le_trans (le_max_right Ns Nc) (le_max_left _ Nl)) hN
  have hN_l : Nl ≤ p.N := le_trans (le_max_right _ Nl) hN
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨hSD, hfull, hspeed, hs, hrho, hneg⟩
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hSD.valid.1
  have hL0 : 0 ≤ logScale p.N := by linarith
  have hLne : logScale p.N ≠ 0 := (by linarith : (0:ℝ) < logScale p.N).ne'
  have hcl' := hcl p a hfix hN_l full H s rho hLD fam hfam hobs
  have hunit : ∀ q, (∀ᵐ v ∂incomingLaw p a H s c (fam.centre q), ‖v‖ = 1) ∧
      (∀ᵐ v ∂outgoingLaw p a H s c (fam.centre q), ‖v‖ = 1) :=
    fun q => ⟨(hcl' q).1.2, (hcl' q).2.2⟩
  have hprob : ∀ q, IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) ∧
      IsProbabilityMeasure (outgoingLaw p a H s c (fam.centre q)) :=
    fun q => ⟨(hcl' q).1.1, (hcl' q).2.1⟩
  have hAB6 := angle_cost_le_plane_sums p a H s rho c fam hunit hprob
  have hJ0 : 0 ≤ stressJReal p a s := by unfold stressJReal; exact ENNReal.toReal_nonneg
  have hellnn : 0 ≤ ell p H := by
    have hv := hSD.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, -, -, -, -, -, -, h8, -, -, -⟩ := hv
    have hH1 : 0 < H := by
      obtain ⟨jH, -, hH1, -⟩ := hspeed
      linarith
    unfold ell
    exact (div_pos h8 (pow_pos hH1 2)).le
  have hBnn : 0 ≤ Cs * (logScale p.N) ^ As * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCs.le (Real.rpow_nonneg hL0 _)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hJ0 _)
  have hcard : (((groupKeys p a H s fam).image (fun K => K.scale)).card : ℝ) ≤ Cc * logScale p.N :=
    hsc p a hfix hN_c full H s rho hLD fam hfam
  have hfib : ∀ P : CoordinateProj 2, ∑ K ∈ groupKeys p a H s fam, groupPlaneSum p a P H s c fam K =
      ∑ j ∈ (groupKeys p a H s fam).image (fun K => K.scale),
        ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), groupPlaneSum p a P H s c fam K :=
    fun P => (Finset.sum_fiberwise_of_maps_to (s := groupKeys p a H s fam)
      (t := (groupKeys p a H s fam).image (fun K => K.scale)) (g := fun K => K.scale)
      (fun K hK => Finset.mem_image_of_mem _ hK) (fun K => groupPlaneSum p a P H s c fam K)).symm
  calc ell p H * ∑ q, angleCost p a H s c (fam.centre q)
      ≤ ell p H * ∑ P : CoordinateProj 2, ∑ K ∈ groupKeys p a H s fam, groupPlaneSum p a P H s c fam K :=
        mul_le_mul_of_nonneg_left hAB6 hellnn
    _ = ∑ P : CoordinateProj 2, ∑ j ∈ (groupKeys p a H s fam).image (fun K => K.scale),
          ell p H * ∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), groupPlaneSum p a P H s c fam K := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro P _
        rw [hfib P, Finset.mul_sum]
    _ ≤ ∑ P : CoordinateProj 2, ∑ j ∈ (groupKeys p a H s fam).image (fun K => K.scale),
          Cs * (logScale p.N) ^ As * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ) :=
        Finset.sum_le_sum (fun P _ => Finset.sum_le_sum (fun j _ =>
          hsp p a hfix hN_s hSD full P H s rho hLD fam hfam hobs j))
    _ ≤ ∑ P : CoordinateProj 2, (Cc * logScale p.N) *
          (Cs * (logScale p.N) ^ As * Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ)) := by
        apply Finset.sum_le_sum
        intro P _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hBnn
    _ = ((Finset.univ : Finset (CoordinateProj 2)).card : ℝ) * (Cc * Cs) * (logScale p.N) ^ (As + 1) *
          Real.sqrt (ell p H) * (stressJReal p a s) ^ (3/2:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add_one hLne]
        ring

end RepulsiveChaos
