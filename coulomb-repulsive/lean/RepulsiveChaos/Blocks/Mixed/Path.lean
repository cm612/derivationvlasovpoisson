module
public import RepulsiveChaos.Blocks.Mixed.Kernel
public import RepulsiveChaos.Blocks.Bumps.SumActive
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! Path facts of the mixed-impulse split: block structure at regular times (MS15-MS17). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set
open Classical

/-- (MS15) `i ∈ B u ↔ i ∈ B(len) ∧ e_i ≤ u` for `u ∈ [0,len]`, and `e_i ∈ [0,len]`
(library: `BlockTestSplit.mem_blockActive_iff_enterMoment'`). -/
theorem mem_blockActive_iff_enterMoment {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hv : EntryTraceValid b es) (hlen : 0 ≤ b.len) (i : Fin N) :
    enterMoment b es i ∈ Icc 0 b.len ∧
    ∀ u ∈ Icc 0 b.len, (i ∈ blockActive b es u ↔ i ∈ blockActive b es b.len ∧ enterMoment b es i ≤ u) :=
  BlockTestSplit.mem_blockActive_iff_enterMoment' b es hv hlen i

/-- (MS16) Regular times are almost every time. -/
theorem regTime_ae {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) {t : ℝ} (ht : t ≤ b.len) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 t)), RegTime b es u := by
  set S : Set ℝ := insert b.len (Set.range (fun j : Fin N => enterMoment b es j)) with hSdef
  have hS : S.Finite := (Set.finite_range _).insert _
  have h0 : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ S := by
    rw [ae_iff]
    simpa using hS.measure_zero volume
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_Icc] with u hu hmem
  rw [hSdef, Set.mem_insert_iff, not_or] at hu
  refine ⟨⟨hmem.1, lt_of_le_of_ne (hmem.2.trans ht) hu.1⟩, fun j hj => ?_⟩
  exact hu.2 (Set.mem_range.2 ⟨j, hj.symm⟩)

/-- (MS17) Structure of the sources at a regular time. -/
theorem source_structure {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ}
    (hS : MixedSetting b es t Cocc)
    {u : ℝ} (hu : u ∈ Icc 0 t) (hr : RegTime b es u) {j : Fin N} :
    (j ∈ blockActive b es u → contVel b es u j = (blockInitial b j).2) ∧
    (j ∉ blockActive b es u → contVel b es u j = (blockPath b u j).2 ∧
        ‖(blockPath b u j).2 - (blockInitial b j).2‖ ≤ b.C₀ * blockH N ∧
        continuedPosition b es u j = (blockPath b u j).1) ∧
    (∀ i ∈ blockActive b es u, j ∉ blockActive b es u → pairDist (blockPath b u) i j ≤ groupRadius N →
        bumpW b.δ N < pairSpeed (blockPath b u) i j ∧
        (b.C₀ * blockH N ≤ bumpW b.δ N / 4 → bumpW b.δ N / 2 ≤ ‖relVel b u i j‖)) := by
  have huI : u ∈ Icc 0 b.len := ⟨hu.1, hu.2.trans hS.t_mem.2⟩
  have hult : u < b.len := hr.1.2
  have hu0 : 0 ≤ u := hu.1
  have hmem := mem_blockActive_iff_enterMoment b es hS.valid hS.len_nonneg
  have hV := hS.valid.2.1
  obtain ⟨-, -, -, -, -, hW0, -, -⟩ := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    have hle : enterMoment b es j ≤ u := (((hmem j).2 u huI).1 hj).2
    unfold contVel
    rw [if_neg (not_lt.2 hle)]
  · intro hj
    have hlt : u < enterMoment b es j := by
      by_cases hl : j ∈ blockActive b es b.len
      · by_contra hc
        push_neg at hc
        exact hj (((hmem j).2 u huI).2 ⟨hl, hc⟩)
      · have he : enterMoment b es j = b.len := by
          unfold enterMoment
          have hsing : ({b.len} ∪ {x ∈ Icc 0 b.len | j ∈ blockActive b es x} : Set ℝ) = {b.len} := by
            ext x
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
            constructor
            · rintro (h | ⟨hxI, hx⟩)
              · exact h
              · exact absurd (blockActive_mono b es hxI.2 hx) hl
            · intro h
              exact Or.inl h
          rw [hsing, csInf_singleton]
        rw [he]
        exact hult
    have hcontVel : contVel b es u j = (blockPath b u j).2 := by
      unfold contVel
      rw [if_pos hlt]
    refine ⟨hcontVel, ?_, ?_⟩
    · have := hV u huI j hj
      exact this
    · unfold continuedPosition
      rw [if_pos hlt.le]
  · intro i hi hj hd
    have hnt := hS.valid.2.2 u ⟨hu0, hult⟩ (EntryCause.encounter i j)
    have hspeed : bumpW b.δ N < pairSpeed (blockPath b u) i j := by
      by_contra hc
      push_neg at hc
      exact hnt ⟨hi, hj, hd, hc⟩
    refine ⟨hspeed, ?_⟩
    intro hC
    have hvj := hV u huI j hj
    have hsplit : ‖(blockPath b u i).2 - (blockPath b u j).2‖ ≤
        ‖relVel b u i j‖ + ‖(blockPath b u j).2 - (blockInitial b j).2‖ := by
      have e : (blockPath b u i).2 - (blockPath b u j).2 =
          relVel b u i j - ((blockPath b u j).2 - (blockInitial b j).2) := by
        unfold relVel; abel
      rw [e]
      exact norm_sub_le _ _
    have hs : pairSpeed (blockPath b u) i j = ‖(blockPath b u i).2 - (blockPath b u j).2‖ := rfl
    rw [hs] at hspeed
    linarith


/-! ### MS5-MS9: the block path and the mixed term along it -/

/-- Radial coefficient of `coreForce` (for `‖x‖ ≥ η`), globally continuous in `r`. -/
noncomputable def radCoef (ε σ η r : ℝ) : ℝ :=
  if ε ≤ r then (max r η) ^ (-3:ℝ) else ε ^ (-3:ℝ) * (max r η / ε) ^ (-σ)

lemma rpow_neg_three_eq (r : ℝ) (hr : 0 < r) : r ^ (-3:ℝ) = (r ^ 3)⁻¹ := by
  rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]

lemma radCoef_continuous (ε σ η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) :
    Continuous (radCoef ε σ η) := by
  unfold radCoef
  have hmax : ∀ r : ℝ, 0 < max r η := fun r => lt_max_of_lt_right hη
  have c1 : Continuous fun r : ℝ => (max r η) ^ (-3:ℝ) :=
    (continuous_id.max continuous_const).rpow_const (fun r => Or.inl (hmax r).ne')
  have c2 : Continuous fun r : ℝ => ε ^ (-3:ℝ) * (max r η / ε) ^ (-σ) :=
    continuous_const.mul ((((continuous_id.max continuous_const)).div_const ε).rpow_const
      (fun r => Or.inl (div_pos (hmax r) hε).ne'))
  refine Continuous.if_le (f := fun _ : ℝ => ε) (g := fun r : ℝ => r) c1 c2 continuous_const continuous_id ?_
  intro r hr
  have hr' : ε = r := hr
  subst hr'
  show (max ε η) ^ (-3:ℝ) = ε ^ (-3:ℝ) * (max ε η / ε) ^ (-σ)
  rw [max_eq_left hηε, div_self hε.ne', Real.one_rpow, mul_one]

lemma coreForce_eq_radCoef (ε σ η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε) (y : Pos)
    (hy : η < ‖y‖) : coreForce ε σ y = radCoef ε σ η ‖y‖ • y := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy; linarith
  have hmx : max ‖y‖ η = ‖y‖ := max_eq_left hy.le
  unfold coreForce radCoef
  rw [if_neg hy0, hmx]
  by_cases h : ε ≤ ‖y‖
  · rw [if_pos h, if_pos h, coulomb_kernel_one_eq, rpow_neg_three_eq _ (by linarith)]
  · rw [if_neg h, if_neg h]

lemma coreForce_continuousAt (ε σ : ℝ) (hε : 0 < ε) (x0 : Pos) (hx0 : x0 ≠ 0) :
    ContinuousAt (coreForce ε σ) x0 := by
  have hx0pos : 0 < ‖x0‖ := norm_pos_iff.2 hx0
  have hη : 0 < min (‖x0‖ / 2) ε := lt_min (by linarith) hε
  have hηε : min (‖x0‖ / 2) ε ≤ ε := min_le_right _ _
  have hηx : min (‖x0‖ / 2) ε < ‖x0‖ :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hG : Continuous (fun y : Pos => radCoef ε σ (min (‖x0‖ / 2) ε) ‖y‖ • y) :=
    ((radCoef_continuous ε σ _ hε hη hηε).comp continuous_norm).smul continuous_id
  apply hG.continuousAt.congr
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hηx)] with y hy
  exact (coreForce_eq_radCoef ε σ _ hε hη hηε y hy).symm

lemma pathPos_continuous {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (k : Fin N) :
    Continuous fun u => (blockPath b u k).1 :=
  continuous_fst.comp ((continuous_apply k).comp (blockPath_regular b hg).1)

lemma pathVel_continuous {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (k : Fin N) :
    Continuous fun u => (blockPath b u k).2 :=
  continuous_snd.comp ((continuous_apply k).comp (blockPath_regular b hg).1)

lemma blockPath_comp_deriv {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (i : Fin N) (u : ℝ) :
    HasDerivAt (fun u => (blockPath b u i).1) (blockPath b u i).2 u ∧
      HasDerivAt (fun u => (blockPath b u i).2) (accelOf b u i) u := by
  obtain ⟨-, -, hD⟩ := blockPath_regular b hg
  have hcomp : HasDerivAt (fun t => blockPath b t i) (field b.δ b.σ (blockPath b u) i) u :=
    hasDerivAt_pi.mp (hD u) i
  exact ⟨(ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u hcomp,
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u hcomp⟩

/-- (MS5) The block path: positions `C¹` with derivative the velocity, velocities `C¹` with derivative `force`; `continuedPosition` is continuous, `C¹` off `e_j`, with derivative `contVel`. -/
theorem continuedPosition_facts {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hg : b.initial ∈ goodInitial b.δ b.σ) (j : Fin N) :
    Continuous (fun u => continuedPosition b es u j) ∧
    (∀ u, u ≠ enterMoment b es j → HasDerivAt (fun u => continuedPosition b es u j) (contVel b es u j) u) ∧
    (∀ u i, HasDerivAt (fun u => (blockPath b u i).1) (blockPath b u i).2 u) ∧
    (∀ u i, HasDerivAt (fun u => (blockPath b u i).2) (accelOf b u i) u) := by
  refine ⟨?_, ?_, fun u i => (blockPath_comp_deriv b hg i u).1,
    fun u i => (blockPath_comp_deriv b hg i u).2⟩
  · have hfun : (fun u => continuedPosition b es u j) = fun u =>
        if u ≤ enterMoment b es j then (blockPath b u j).1
        else (blockPath b (enterMoment b es j) j).1 + (u - enterMoment b es j) • (blockInitial b j).2 := by
      funext u; rfl
    rw [hfun]
    refine Continuous.if_le (pathPos_continuous b hg j) ?_ continuous_id continuous_const ?_
    · exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    · intro u hu
      have hu' : u = enterMoment b es j := hu
      rw [hu']
      simp
  · intro u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hcp : (fun u => continuedPosition b es u j) =ᶠ[nhds u] fun u => (blockPath b u j).1 := by
        filter_upwards [Iio_mem_nhds hlt] with w hw
        show continuedPosition b es w j = (blockPath b w j).1
        unfold continuedPosition
        rw [if_pos (le_of_lt hw)]
      have hc : contVel b es u j = (blockPath b u j).2 := by
        unfold contVel; rw [if_pos hlt]
      rw [hc]
      exact (blockPath_comp_deriv b hg j u).1.congr_of_eventuallyEq hcp
    · have hcp : (fun u => continuedPosition b es u j) =ᶠ[nhds u] fun w =>
          (blockPath b (enterMoment b es j) j).1 + (w - enterMoment b es j) • (blockInitial b j).2 := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw
        show continuedPosition b es w j = _
        unfold continuedPosition
        rw [if_neg (not_le.2 hw)]
      have hd : HasDerivAt (fun w => (blockPath b (enterMoment b es j) j).1 +
          (w - enterMoment b es j) • (blockInitial b j).2) (blockInitial b j).2 u := by
        have h1 : HasDerivAt (fun w : ℝ => (w - enterMoment b es j) • (blockInitial b j).2)
            ((1:ℝ) • (blockInitial b j).2) u :=
          ((hasDerivAt_id u).sub_const _).smul_const _
        have h2 := h1.const_add ((blockPath b (enterMoment b es j) j).1)
        rwa [one_smul] at h2
      have hc : contVel b es u j = (blockInitial b j).2 := by
        unfold contVel; rw [if_neg (not_lt.2 hgt.le)]
      rw [hc]
      exact hd.congr_of_eventuallyEq hcp

/-- (MS6) `u ↦ accelOf b u i` is continuous. -/
theorem accelOf_continuous {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (i : Fin N) :
    Continuous (fun u => accelOf b u i) := by
  unfold accelOf force CoulombCutoff.particleForce
  have hsum : Continuous fun u => ∑ j ∈ Finset.univ.erase i,
      coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u j).1) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    refine tendsto_finsetSum _ fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hne : (blockPath b u i).1 - (blockPath b u j).1 ≠ 0 :=
      sub_ne_zero.2 ((blockPath_regular b hg).2.1 u i j hij)
    exact ContinuousAt.comp (g := coreForce (coreRadius b.δ N) b.σ)
      (coreForce_continuousAt _ _ hε _ hne)
      (((pathPos_continuous b hg i).sub (pathPos_continuous b hg j)).continuousAt)
  exact hsum.const_smul ((N : ℝ)⁻¹)

/-- (MS7) `mixedDerivWith` is continuous in `u` for a continuous source velocity `w`. -/
theorem mixedDerivWith_continuous {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {w : ℝ → Pos} (hw : Continuous w) :
    Continuous (fun u => mixedDerivWith χ b es (w u) u i j) := by
  have hX : Continuous fun u => relX b es u i j :=
    (pathPos_continuous b hg i).sub (continuedPosition_facts b es hg j).1
  have hgv : Continuous fun u => (blockPath b u i).2 - w u :=
    (pathVel_continuous b hg i).sub hw
  have hA : Continuous fun u => accelOf b u i := accelOf_continuous b hg hε i
  have hG : Continuous fun u => cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j) :=
    (cutG_contDiff χ hχ _ _ hε hgR).continuous.comp hX
  have hDG : Continuous fun u => fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) :=
    ((cutG_contDiff χ hχ _ _ hε hgR).continuous_fderiv one_ne_zero).comp hX
  have hJ : Continuous fun u => velocityJ (bumpW b.δ N) (relVel b u i j) :=
    (velocityJ_contDiff _ hW).continuous.comp ((pathVel_continuous b hg i).sub continuous_const)
  have hDJ : Continuous fun u => fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) :=
    ((velocityJ_contDiff _ hW).continuous_fderiv (by norm_num)).comp
      ((pathVel_continuous b hg i).sub continuous_const)
  unfold mixedDerivWith
  exact ((hDG.clm_apply hgv).inner hJ).add (hG.inner (hDJ.clm_apply hA))

/-- (MS8) Derivative of `Φ_ij` at `u ≠ e_j`. -/
theorem mixedTerm_hasDerivAt {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {u : ℝ} (hu : u ≠ enterMoment b es j) :
    HasDerivAt (fun u => mixedTerm χ b es u i j) (mixedDeriv χ b es u i j) u := by
  obtain ⟨-, hcpd, hxd, hvd⟩ := continuedPosition_facts b es hg j
  have hX : HasDerivAt (fun u => relX b es u i j) ((blockPath b u i).2 - contVel b es u j) u :=
    (hxd u i).sub (hcpd u hu)
  have hV : HasDerivAt (fun u => relVel b u i j) (accelOf b u i) u :=
    (hvd u i).sub_const _
  have hGd : HasDerivAt (fun u => cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j)
        ((blockPath b u i).2 - contVel b es u j)) u :=
    ((cutG_contDiff χ hχ _ _ hε hgR).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt u hX
  have hJd : HasDerivAt (fun u => velocityJ (bumpW b.δ N) (relVel b u i j))
      (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelOf b u i)) u :=
    ((velocityJ_contDiff _ hW).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt u hV
  have key := HasDerivAt.inner ℝ hGd hJd
  have hfun : (fun u => mixedTerm χ b es u i j) = fun u =>
      inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
        (velocityJ (bumpW b.δ N) (relVel b u i j)) :=
    funext fun u => mixedTerm_eq_inner χ b es u i j
  rw [hfun]
  unfold mixedDeriv mixedDerivWith
  convert key using 1
  exact add_comm _ _

/-- A function equal to `h₁` below `c` and `h₂` above, with `h₁,h₂` continuous, is interval integrable. -/
lemma intervalIntegrable_ite_of_cont (c a t : ℝ) (h1 h2 : ℝ → ℝ) (c1 : Continuous h1) (c2 : Continuous h2) :
    IntervalIntegrable (fun u => if u < c then h1 u else h2 u) volume a t := by
  obtain ⟨M1, hM1⟩ := (isCompact_uIcc (a := a) (b := t)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_uIcc (a := a) (b := t)).exists_bound_of_continuousOn c2.continuousOn
  have hmeas : Measurable fun u => if u < c then h1 u else h2 u :=
    Measurable.ite measurableSet_Iio c1.measurable c2.measurable
  refine intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded (M := max M1 M2) ?_
    hmeas.aestronglyMeasurable ?_)
  · exact ((measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  · rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu' := Set.uIoc_subset_uIcc hu
    split_ifs
    · exact (hM1 u hu').trans (le_max_left _ _)
    · exact (hM2 u hu').trans (le_max_right _ _)

/-- (MS9) FTC for one pair on `[a,t]`. -/
theorem mixedTerm_ftc {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hε : 0 < coreRadius b.δ N) (hgR : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (i j : Fin N) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ b.len) :
    IntervalIntegrable (fun u => mixedDeriv χ b es u i j) volume a t ∧
      mixedTerm χ b es t i j - mixedTerm χ b es a i j = ∫ u in a..t, mixedDeriv χ b es u i j := by
  have hX : Continuous fun u => relX b es u i j :=
    (pathPos_continuous b hg i).sub (continuedPosition_facts b es hg j).1
  have hV : Continuous fun u => relVel b u i j :=
    (pathVel_continuous b hg i).sub continuous_const
  have hcont : Continuous fun u => mixedTerm χ b es u i j := by
    have hfun : (fun u => mixedTerm χ b es u i j) = fun u =>
        inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
          (velocityJ (bumpW b.δ N) (relVel b u i j)) :=
      funext fun u => mixedTerm_eq_inner χ b es u i j
    rw [hfun]
    exact ((cutG_contDiff χ hχ _ _ hε hgR).continuous.comp hX).inner
      ((velocityJ_contDiff _ hW).continuous.comp hV)
  have hfd : (fun u => mixedDeriv χ b es u i j) = fun u =>
      if u < enterMoment b es j then mixedDerivWith χ b es ((blockPath b u j).2) u i j
      else mixedDerivWith χ b es ((blockInitial b j).2) u i j := by
    funext u
    unfold mixedDeriv contVel
    split_ifs <;> rfl
  have h1 := mixedDerivWith_continuous χ hχ b es hg hε hgR hW i j
    (w := fun u => (blockPath b u j).2) (pathVel_continuous b hg j)
  have h2 := mixedDerivWith_continuous χ hχ b es hg hε hgR hW i j
    (w := fun _ => (blockInitial b j).2) continuous_const
  have hint : IntervalIntegrable (fun u => mixedDeriv χ b es u i j) volume a t := by
    rw [hfd]
    exact intervalIntegrable_ite_of_cont _ a t _ _ h1 h2
  refine ⟨hint, ?_⟩
  have key := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun u => mixedTerm χ b es u i j)
    (fun u => mixedDeriv χ b es u i j) hat (s := {enterMoment b es j}) (Set.countable_singleton _)
    hcont.continuousOn
    (fun u hu => mixedTerm_hasDerivAt χ hχ b es hg hε hgR hW i j (u := u) hu.2) hint
  exact key.symm


/-- (MS14) The acceleration splits: for `i ∈ B u`, `accelOf b u i = accelInt b es u i + accelExt b es u i`. -/
theorem accel_split {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) {i : Fin N}
    (hi : i ∈ blockActive b es u) :
    accelOf b u i = accelInt b es u i + accelExt b es u i := by
  have key : ∑ l ∈ Finset.univ.erase i, coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1) =
      ∑ l ∈ (blockActive b es u).erase i, coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1) +
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
        coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l => l ∈ blockActive b es u)]
    congr 1
    · congr 1
      ext l
      simp [Finset.mem_erase]
    · congr 1
      ext l
      by_cases hl : l = i
      · subst hl
        simp [hi]
      · simp [hl]
  unfold accelOf accelInt accelExt force CoulombCutoff.particleForce charge
  rw [key, smul_add, Finset.smul_sum, Finset.smul_sum]

end RepulsiveChaos.MixedSplit
