module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlowPsi

/-!
# S9 velocity shell: coordinate-change bound

The force-weighted second-mark bound of TeX 1596–1608 on the indicated
position/velocity region of the independent flow.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- **Coordinate-change bound for the velocity shell (TeX 1596–1608).**
For the independent Vlasov flow, on the region `|Y| ≤ b` and `|W| ≤ R`
of the relative path at offset `u`, the force-weighted second-mark
expectation is at most `C R^3 b^{1+d}`, uniformly in the first mark,
the centre `ζ`, the time `s` and the offset `u ∈ [0,u₀]`. -/
theorem micJVel_coord_change_bound
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα1 : 1 < α) (hα3 : α < 3) {d : ℝ} (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) u₀,
        ∀ (z : Phase) (ζ : Pos),
        ∀ b R : ℝ, 0 < b → b ≤ 1 / 4 → 0 < R →
          ∫ z' : Phase,
            (if ‖position (independentRel Φ s u z z')‖ ≤ b ∧
                ‖velocity (independentRel Φ s u z z')‖ ≤ R
              then (1 : ℝ) else 0) *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)
          ≤ C * R ^ 3 * b ^ (1 + d) := by
  classical
  have hα : IsRieszExponent α := ⟨hα1, hα3⟩
  obtain ⟨Lc, hLc0, hPsi⟩ := micJVel_psi_bounds hbase hframe hα
  obtain ⟨Lf, hLf0, hfix⟩ := micJVel_pos_fixedVel_lip hbase hframe hα
  obtain ⟨Cker, hCker0, hker⟩ := micJVel_small_set_force_le (α := α) (d := d)
    (by linarith) hα3 hd0 hdα
  obtain ⟨M, hM0, hM⟩ := RieszChaos.ProofsB.density_value_bound_of_baseProfile hbase
  set V3 : ℝ := Real.pi * 4 / 3 with hV3def
  have hV30 : 0 ≤ V3 := by positivity
  set Ctot : ℝ := M * 2 * Cker * V3 with hCtotdef
  have hCtot0 : 0 ≤ Ctot := by positivity
  set Lmax : ℝ := max Lc Lf + 1 with hLmaxdef
  have hLmax_pos : 0 < Lmax := by positivity
  have hLmax_ge1 : 1 ≤ Lmax := by
    rw [hLmaxdef]
    linarith [hLc0, le_max_left Lc Lf]
  have hLc_le : Lc ≤ Lmax := by rw [hLmaxdef]; linarith [le_max_left Lc Lf]
  have hLf_le : Lf ≤ Lmax := by rw [hLmaxdef]; linarith [le_max_right Lc Lf]
  refine ⟨Ctot, hCtot0, 1 / (4 * Lmax), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · intro s hs u hu z ζ b R hbpos hb14 hRpos
    have hu0 : 0 ≤ u := hu.1
    have hu_le : u ≤ 1 / (4 * Lmax) := hu.2
    have hu1 : u ≤ 1 := by
      refine le_trans hu_le ?_
      rw [div_le_one (by positivity)]
      linarith
    have hLc_u : Lc * u ^ 2 ≤ 1 / 10 := by
      have hsq : u ^ 2 ≤ (1 / (4 * Lmax)) ^ 2 := by gcongr
      calc Lc * u ^ 2 ≤ Lmax * (1 / (4 * Lmax)) ^ 2 := by gcongr
        _ = 1 / (16 * Lmax) := by field_simp; ring
        _ ≤ 1 / 10 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
    have hLf_u : Lf * u ^ 2 ≤ 1 := by
      have hsq : u ^ 2 ≤ (1 / (4 * Lmax)) ^ 2 := by gcongr
      calc Lf * u ^ 2 ≤ Lmax * (1 / (4 * Lmax)) ^ 2 := by gcongr
        _ = 1 / (16 * Lmax) := by field_simp; ring
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
    obtain ⟨hinj, hPsideriv, hdet⟩ := hPsi hs hu0 hu1 hLc_u
    have hfixu := hfix hs hu0 hu1 hLf_u
    have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hsuprof : s + u ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hu0], by linarith [hs.2, hu1]⟩
    let Psi : Phase → Phase := micJVelPsi Φ s u
    let Y : Phase → Pos := fun z' => position (independentRel Φ s u z z')
    let W : Phase → Pos := fun z' => velocity (independentRel Φ s u z z')
    let Vi : Pos := velocity (independentPath Φ s u z)
    let Aset : Set Phase := {z' : Phase | ‖Y z'‖ ≤ b ∧ ‖W z'‖ ≤ R}
    let Bset : Set Phase := Psi '' {z' : Phase | ‖Y z'‖ ≤ b}
    have hFlowCont : Continuous (fun z' : Phase => Φ (s + u) s z') :=
      RieszChaos.ProofsB.flow_two_time_continuous hframe hsprof hsuprof
    have hpos_cont : Continuous (fun p : Phase => position p) := by
      simpa [position] using (continuous_fst : Continuous (fun p : Phase => p.1))
    have hvel_cont : Continuous (fun p : Phase => velocity p) := by
      simpa [velocity] using (continuous_snd : Continuous (fun p : Phase => p.2))
    have hYcont : Continuous Y := by
      have h1 : Continuous (fun z' : Phase =>
          position (Φ (s + u) s z) - position (Φ (s + u) s z')) :=
        continuous_const.sub (hpos_cont.comp hFlowCont)
      simpa [Y, independentRel, independentPath, position] using h1
    have hWcont : Continuous W := by
      have h1 : Continuous (fun z' : Phase =>
          velocity (Φ (s + u) s z) - velocity (Φ (s + u) s z')) :=
        continuous_const.sub (hvel_cont.comp hFlowCont)
      simpa [W, independentRel, independentPath, velocity] using h1
    have hAmeas : MeasurableSet Aset := by
      exact (measurableSet_le hYcont.norm.measurable measurable_const).inter
        (measurableSet_le hWcont.norm.measurable measurable_const)
    -- measurability of the image set `Bset`
    have hsetB_meas : MeasurableSet {z' : Phase | ‖Y z'‖ ≤ b} :=
      measurableSet_le hYcont.norm.measurable measurable_const
    have hinjPsi : Function.Injective Psi := by simpa [Psi] using hinj
    have hPsiderivWithin : ∀ z ∈ (univ : Set Phase),
        HasFDerivWithinAt Psi (fderiv ℝ Psi z) univ z := by
      intro z _
      have h := (hPsideriv z).hasFDerivWithinAt (s := (univ : Set Phase))
      simpa [Psi] using h
    have hEmbSub : MeasurableEmbedding ((univ : Set Phase).domRestrict Psi) :=
      measurableEmbedding_of_fderivWithin (s := (univ : Set Phase)) MeasurableSet.univ
        hPsiderivWithin hinjPsi.injOn
    let Ssub : Set ((univ : Set Phase)) := {p | ‖Y p.1‖ ≤ b}
    have hSsub_meas : MeasurableSet Ssub := by
      have hp : Continuous (fun p : (univ : Set Phase) => p.1) := continuous_subtype_val
      exact measurableSet_le ((hYcont.comp hp).norm.measurable) measurable_const
    have hBmeas_sub : MeasurableSet ((univ.domRestrict Psi) '' Ssub) :=
      hEmbSub.measurableSet_image.mpr hSsub_meas
    have hB_eq : (univ.domRestrict Psi) '' Ssub = Bset := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, rfl⟩
      · rintro ⟨z', hz', rfl⟩
        exact ⟨⟨z', Set.mem_univ _⟩, hz', rfl⟩
    have hBmeas : MeasurableSet Bset := by
      rw [← hB_eq]
      exact hBmeas_sub
    -- the target function on the `(x', w)` coordinates
    let g : Phase → ENNReal := fun y =>
      if y ∈ Bset ∧ ‖Vi - velocity y‖ ≤ R then
        ENNReal.ofReal ‖rieszKernel α (position y - ζ)‖ else 0
    have hvelnorm_cont : Continuous (fun y : Phase => ‖Vi - velocity y‖) :=
      (continuous_const.sub hvel_cont).norm
    have hkerENN_meas : Measurable (fun z' : Phase =>
        ENNReal.ofReal ‖rieszKernel α (position z' - ζ)‖) := by
      have h1 : Measurable (fun z' : Phase => position z' - ζ) :=
        (hpos_cont.sub continuous_const).measurable
      exact ENNReal.measurable_ofReal.comp
        (((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp h1).norm)
    have hgmeas : Measurable g := by
      have hcond : MeasurableSet {y : Phase | y ∈ Bset ∧ ‖Vi - velocity y‖ ≤ R} :=
        hBmeas.inter (measurableSet_le hvelnorm_cont.measurable measurable_const)
      dsimp only [g]
      exact Measurable.ite hcond hkerENN_meas measurable_const
    -- pointwise domination by `g ∘ Psi`
    let Fen : Phase → ENNReal :=
      Aset.indicator (fun z' : Phase => ENNReal.ofReal ‖rieszKernel α (position z' - ζ)‖)
    have hFen_meas : Measurable Fen := hkerENN_meas.indicator hAmeas
    have hF_le_g : ∀ z' : Phase, Fen z' ≤ g (Psi z') := by
      intro z'
      by_cases hz : z' ∈ Aset
      · have hmemB : Psi z' ∈ Bset := ⟨z', hz.1, rfl⟩
        have hvelPsi : velocity (Psi z') = velocity (independentPath Φ s u z') := rfl
        have hW_eq : Vi - velocity (Psi z') = W z' := by
          dsimp [Vi, W]
          rw [hvelPsi, micJVel_vel_indRel, independentPath]
        have hcond : Psi z' ∈ Bset ∧ ‖Vi - velocity (Psi z')‖ ≤ R := by
          refine ⟨hmemB, ?_⟩
          rw [hW_eq]
          exact hz.2
        have hposPsi : position (Psi z') = position z' := rfl
        dsimp only [Fen, g]
        rw [Set.indicator_of_mem hz, if_pos hcond, hposPsi]
      · dsimp only [Fen]
        rw [Set.indicator_of_notMem hz]
        exact zero_le
    have hdet_lower : ∀ z' : Phase,
        (1 / 2 : ℝ) ≤
          |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| := by
      intro z'
      have h := (hdet z').1
      simpa [Psi] using h
    have hF_le_det : ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase) ≤
        ENNReal.ofReal 2 *
          ∫⁻ z' : Phase,
            ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| *
              Fen z' ∂(volume : Measure Phase) := by
      have hpoint : ∀ z' : Phase, Fen z' ≤ ENNReal.ofReal 2 *
          (ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| *
            Fen z') := by
        intro z'
        have hdetE : ENNReal.ofReal (1 / 2 : ℝ) ≤
            ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| :=
          ENNReal.ofReal_le_ofReal (hdet_lower z')
        have h1 : ENNReal.ofReal (1 / 2 : ℝ) * Fen z' ≤
            ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z' :=
          mul_le_mul_left hdetE _
        have h2 : ENNReal.ofReal 2 *
            (ENNReal.ofReal (1 / 2 : ℝ) * Fen z') = Fen z' := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc Fen z' = ENNReal.ofReal 2 *
              (ENNReal.ofReal (1 / 2 : ℝ) * Fen z') := h2.symm
          _ ≤ ENNReal.ofReal 2 *
              (ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z') := by
              exact mul_le_mul_right h1 _
      calc ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase)
          ≤ ∫⁻ z' : Phase, ENNReal.ofReal 2 *
              (ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z')
              ∂(volume : Measure Phase) := lintegral_mono hpoint
        _ = ENNReal.ofReal 2 *
              ∫⁻ z' : Phase,
                ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z'
                ∂(volume : Measure Phase) :=
            lintegral_const_mul' _ _ (by simp)
    -- the change of variables on the image `Psi '' univ`
    have himage := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure Phase)) (s := (univ : Set Phase))
      (f := Psi) (f' := fun z => fderiv ℝ Psi z)
      MeasurableSet.univ hPsiderivWithin hinjPsi.injOn g
    have hle_g : ∫⁻ z' : Phase,
          ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z'
          ∂(volume : Measure Phase) ≤ ∫⁻ y : Phase, g y ∂(volume : Measure Phase) := by
      calc ∫⁻ z' : Phase,
            ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * Fen z'
            ∂(volume : Measure Phase)
          ≤ ∫⁻ z' : Phase,
              ENNReal.ofReal |LinearMap.det (fderiv ℝ Psi z' : Phase →ₗ[ℝ] Phase)| * g (Psi z')
              ∂(volume : Measure Phase) := by
              refine lintegral_mono (fun z' => ?_)
              exact mul_le_mul_right (hF_le_g z') _
        _ = ∫⁻ y in (Psi '' (univ : Set Phase)), g y ∂(volume : Measure Phase) := by
              simpa [Set.domRestrict] using himage.symm
        _ ≤ ∫⁻ y : Phase, g y ∂(volume : Measure Phase) :=
              setLIntegral_le_lintegral _ _
    -- Fubini: integrate `g` over `(x, w)`
    have hg_fub : ∫⁻ y : Phase, g y ∂(volume : Measure Phase) =
        ∫⁻ w : Pos,
          ∫⁻ x : Pos, g (x, w) ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
      have hprod : (volume : Measure Phase) =
          (volume : Measure Pos).prod (volume : Measure Pos) := rfl
      rw [hprod]
      exact lintegral_prod_symm g hgmeas.aemeasurable
    let Eset : Pos → Set Pos := fun w => {x : Pos | (x, w) ∈ Bset}
    have hEmeas : ∀ w : Pos, MeasurableSet (Eset w) := by
      intro w
      have hmap : Measurable (fun x : Pos => (x, w)) := measurable_id.prodMk measurable_const
      exact hBmeas.preimage hmap
    -- the fibres `Eset w` have diameter at most `4b`
    have hdiam : ∀ w : Pos, ∃ x₀ : Pos, Eset w ⊆ Metric.closedBall x₀ (4 * b) := by
      intro w
      by_cases hne : (Eset w).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        refine ⟨x₀, fun x hx => ?_⟩
        have hmemx : (x, w) ∈ Bset := hx
        have hmemx0 : (x₀, w) ∈ Bset := hx₀
        obtain ⟨v, hv, hYv⟩ := (micJVelB_mem_iff Φ s u z b x w).mp hmemx
        obtain ⟨v₀, hv₀, hYv₀⟩ := (micJVelB_mem_iff Φ s u z b x₀ w).mp hmemx0
        have hveq : velocity (independentPath Φ s u (x, v)) =
            velocity (independentPath Φ s u (x₀, v₀)) := by rw [hv, hv₀]
        have hbil := (hfixu (x, v) (x₀, v₀) hveq).1
        have hfinal_le : ‖position (independentPath Φ s u (x, v)) -
            position (independentPath Φ s u (x₀, v₀))‖ ≤ 2 * b := by
          have hYv' : ‖position (independentPath Φ s u z) -
              position (independentPath Φ s u (x, v))‖ ≤ b := by
            simpa [Y, micJVel_pos_indRel] using hYv
          have hYv0' : ‖position (independentPath Φ s u z) -
              position (independentPath Φ s u (x₀, v₀))‖ ≤ b := by
            simpa [Y, micJVel_pos_indRel] using hYv₀
          have hdiff : position (independentPath Φ s u (x, v)) -
              position (independentPath Φ s u (x₀, v₀)) =
              (position (independentPath Φ s u z) -
                position (independentPath Φ s u (x₀, v₀))) -
              (position (independentPath Φ s u z) -
                position (independentPath Φ s u (x, v))) := by abel
          rw [hdiff]
          calc ‖(position (independentPath Φ s u z) -
                  position (independentPath Φ s u (x₀, v₀))) -
                (position (independentPath Φ s u z) -
                  position (independentPath Φ s u (x, v)))‖
              ≤ ‖position (independentPath Φ s u z) -
                  position (independentPath Φ s u (x₀, v₀))‖ +
                ‖position (independentPath Φ s u z) -
                  position (independentPath Φ s u (x, v))‖ := norm_sub_le _ _
            _ ≤ b + b := add_le_add hYv0' hYv'
            _ = 2 * b := by ring
        have hinit_le : ‖position (x, v) - position (x₀, v₀)‖ ≤ 4 * b := by
          linarith [hbil, hfinal_le]
        have hxx : ‖x - x₀‖ ≤ 4 * b := by
          simpa [position] using hinit_le
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hxx
      · refine ⟨0, fun x hx => ?_⟩
        exact absurd ⟨x, hx⟩ hne
    -- inner integral bound for each final velocity `w`
    have hinner : ∀ w : Pos, ∫⁻ x : Pos, g (x, w) ∂(volume : Measure Pos) ≤
        if ‖Vi - w‖ ≤ R then ENNReal.ofReal (Cker * b ^ (1 + d)) else 0 := by
      intro w
      by_cases hw : ‖Vi - w‖ ≤ R
      · rw [if_pos hw]
        have hg_eq : ∀ x : Pos, g (x, w) =
            (Eset w).indicator (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - ζ)‖) x := by
          intro x
          dsimp only [g]
          by_cases hx : x ∈ Eset w
          · have hxB : (x, w) ∈ Bset := hx
            have hcond : (x, w) ∈ Bset ∧ ‖Vi - velocity (x, w)‖ ≤ R :=
              ⟨hxB, by simpa [velocity] using hw⟩
            rw [if_pos hcond, Set.indicator_of_mem hx]
            simp [position]
          · have hxB : (x, w) ∉ Bset := hx
            have hcond : ¬ ((x, w) ∈ Bset ∧ ‖Vi - velocity (x, w)‖ ≤ R) :=
              fun h => hxB h.1
            rw [if_neg hcond, Set.indicator_of_notMem hx]
        calc ∫⁻ x : Pos, g (x, w) ∂(volume : Measure Pos)
            = ∫⁻ x : Pos, (Eset w).indicator
                (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - ζ)‖) x
                ∂(volume : Measure Pos) := lintegral_congr hg_eq
          _ = ∫⁻ x in Eset w, ENNReal.ofReal ‖rieszKernel α (x - ζ)‖ ∂(volume : Measure Pos) :=
                lintegral_indicator (hEmeas w) _
          _ ≤ ENNReal.ofReal (Cker * b ^ (1 + d)) := by
                obtain ⟨x₀, hx₀⟩ := hdiam w
                exact hker ζ x₀ (Eset w) b (hEmeas w) hbpos hb14 hx₀
      · rw [if_neg hw]
        have hzero : ∀ x : Pos, g (x, w) = 0 := by
          intro x
          dsimp only [g]
          have hcond : ¬ ((x, w) ∈ Bset ∧ ‖Vi - velocity (x, w)‖ ≤ R) := by
            rintro ⟨-, h⟩
            exact hw (by simpa [velocity] using h)
          simp [hcond]
        have hfun0 : (fun x : Pos => g (x, w)) = fun _ : Pos => (0 : ENNReal) := funext hzero
        rw [hfun0]
        simp
    -- outer integral over the ball of radius `R`
    have houter_eq : ∫⁻ w : Pos,
          (if ‖Vi - w‖ ≤ R then ENNReal.ofReal (Cker * b ^ (1 + d)) else 0)
          ∂(volume : Measure Pos) =
        ENNReal.ofReal (Cker * b ^ (1 + d) * (R ^ 3 * V3)) := by
      have hsetW : MeasurableSet {w : Pos | ‖Vi - w‖ ≤ R} :=
        measurableSet_le ((continuous_const.sub continuous_id).norm.measurable) measurable_const
      have hfunw : (fun w : Pos =>
            if ‖Vi - w‖ ≤ R then ENNReal.ofReal (Cker * b ^ (1 + d)) else 0) =
          ({w : Pos | ‖Vi - w‖ ≤ R}).indicator
            (fun _ : Pos => ENNReal.ofReal (Cker * b ^ (1 + d))) := by
        funext w
        by_cases h : ‖Vi - w‖ ≤ R
        · have hmem : w ∈ {w : Pos | ‖Vi - w‖ ≤ R} := h
          rw [if_pos h, Set.indicator_of_mem hmem]
        · have hnot : w ∉ {w : Pos | ‖Vi - w‖ ≤ R} := h
          rw [if_neg h, Set.indicator_of_notMem hnot]
      rw [hfunw, lintegral_indicator_const hsetW]
      have hball : {w : Pos | ‖Vi - w‖ ≤ R} = Metric.closedBall Vi R := by
        ext w
        simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      rw [hball, EuclideanSpace.volume_closedBall_fin_three,
        ← ENNReal.ofReal_pow hRpos.le]
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity)]
    have hg_bound : ∫⁻ y : Phase, g y ∂(volume : Measure Phase) ≤
        ENNReal.ofReal (Cker * b ^ (1 + d) * (R ^ 3 * V3)) := by
      rw [hg_fub]
      exact (lintegral_mono hinner).trans (le_of_eq houter_eq)
    have hvol_bound : ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase) ≤
        ENNReal.ofReal 2 *
          ENNReal.ofReal (Cker * b ^ (1 + d) * (R ^ 3 * V3)) :=
      hF_le_det.trans (mul_le_mul_right hle_g _) |>.trans
        (mul_le_mul_right hg_bound _)
    -- pass to `vlasovMeasure`
    have hfs_meas : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) := by
      have hfcont : Continuous (f s) := (hbase.schwartz.contDiff s hsprof).continuous
      exact ENNReal.measurable_ofReal.comp hfcont.measurable
    have hdens_le : ∫⁻ z' : Phase, Fen z' ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal M * ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase) := by
      rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hfs_meas hFen_meas]
      calc ∫⁻ z' : Phase, (ENNReal.ofReal (f s z') * Fen z') ∂(volume : Measure Phase)
          ≤ ∫⁻ z' : Phase, (ENNReal.ofReal M * Fen z') ∂(volume : Measure Phase) := by
            refine lintegral_mono (fun z' => ?_)
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM s hsprof z')) _
        _ = ENNReal.ofReal M * ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase) :=
            lintegral_const_mul' _ _ (by simp)
    have hlin_bound : ∫⁻ z' : Phase, Fen z' ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal (Ctot * R ^ 3 * b ^ (1 + d)) := by
      calc ∫⁻ z' : Phase, Fen z' ∂(vlasovMeasure f s)
          ≤ ENNReal.ofReal M * ∫⁻ z' : Phase, Fen z' ∂(volume : Measure Phase) := hdens_le
        _ ≤ ENNReal.ofReal M * (ENNReal.ofReal 2 *
              ENNReal.ofReal (Cker * b ^ (1 + d) * (R ^ 3 * V3))) :=
            mul_le_mul_right hvol_bound _
        _ = ENNReal.ofReal (Ctot * R ^ 3 * b ^ (1 + d)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hM0,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [hCtotdef]
            ring
    -- convert the real Bochner integral
    have hFmeas_real : Measurable (fun z' : Phase =>
        Aset.indicator (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z') := by
      have h1 : Measurable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) := by
        have h2 : Measurable (fun z' : Phase => position z' - ζ) :=
          (hpos_cont.sub continuous_const).measurable
        exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp h2).norm
      exact h1.indicator hAmeas
    have hofReal_eq : ∀ z' : Phase, ENNReal.ofReal (Aset.indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z') = Fen z' := by
      intro z'
      by_cases h : z' ∈ Aset <;> simp [Fen, h]
    have hF_nonneg : 0 ≤ᵐ[vlasovMeasure f s]
        (fun z' : Phase => Aset.indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z') :=
      Eventually.of_forall (fun z' => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z')
    have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := vlasovMeasure f s)
      hF_nonneg hFmeas_real.aestronglyMeasurable
    have hlin_eq : (∫⁻ z' : Phase, ENNReal.ofReal
        (Aset.indicator (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z')
        ∂(vlasovMeasure f s)) = ∫⁻ z' : Phase, Fen z' ∂(vlasovMeasure f s) :=
      lintegral_congr hofReal_eq
    have hreal_le : ∫ z' : Phase,
        Aset.indicator (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
        ∂(vlasovMeasure f s) ≤ Ctot * R ^ 3 * b ^ (1 + d) := by
      rw [hint_eq, hlin_eq]
      have htot : ENNReal.ofReal (Ctot * R ^ 3 * b ^ (1 + d)) ≠ ⊤ := by simp
      have h := ENNReal.toReal_mono htot hlin_bound
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      exact h
    have hfun_target : (fun z' : Phase =>
        (if ‖position (independentRel Φ s u z z')‖ ≤ b ∧
            ‖velocity (independentRel Φ s u z z')‖ ≤ R then (1 : ℝ) else 0) *
          ‖rieszKernel α (position z' - ζ)‖) =
        fun z' : Phase => Aset.indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z' := by
      funext z'
      by_cases h : z' ∈ Aset
      · have hraw : ‖position (independentRel Φ s u z z')‖ ≤ b ∧
            ‖velocity (independentRel Φ s u z z')‖ ≤ R := h
        rw [if_pos hraw, one_mul, Set.indicator_of_mem h]
      · have hraw : ¬ (‖position (independentRel Φ s u z z')‖ ≤ b ∧
            ‖velocity (independentRel Φ s u z z')‖ ≤ R) := by
          simpa [Aset] using h
        rw [if_neg hraw, zero_mul, Set.indicator_of_notMem h]
    rw [hfun_target]
    exact hreal_le

end RieszChaos
