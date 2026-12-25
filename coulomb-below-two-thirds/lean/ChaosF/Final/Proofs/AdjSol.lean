module

public import ChaosF.Final.Proofs.AdjSolA

/-! # ADJ, J5: the Picard solution is an adjoint solution. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit Asymptotics
open scoped ContDiff

set_option maxSynthPendingDepth 3

set_option maxHeartbeats 800000 in
/-- **J5**: the Picard solution is an adjoint solution. -/
theorem adj_solves {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hpad : 0 < pad)
    (hD : adj_Data T pad f) (hΦ : ReferenceFlow T pad f Φ) (_h1 : adj_J1Stmt T pad Φ)
    (h2 : adj_J2Stmt T pad f) : adj_J5Stmt T pad f Φ := by
  obtain ⟨C₀, hC₀, hi, hii, _⟩ := h2
  intro τ hτ ψ _ φ hP ⟨B, hB⟩ hj
  set U : Set ℝ := Ioo (-(pad / 2)) (T + pad / 2) with hUd
  have hUo : IsOpen U := isOpen_Ioo
  have hUI : U ⊆ adj_I T pad := Ioo_subset_Icc_self
  have hτI : τ ∈ adj_I T pad := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hIw : ∀ t ∈ adj_I T pad, t ∈ paddedWindow T pad := by
    intro t ht
    have a : t ∈ Icc (-(pad / 2)) (T + pad / 2) := ht
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have huIcc : ∀ s ∈ adj_I T pad, ∀ t ∈ adj_I T pad, uIcc s t ⊆ adj_I T pad := fun s hs t ht =>
    (convex_Icc (-(pad / 2)) (T + pad / 2)).ordConnected.uIcc_subset hs ht
  have huIccU : ∀ s ∈ U, ∀ t ∈ U, uIcc s t ⊆ U := fun s hs t ht =>
    (convex_Ioo (-(pad / 2)) (T + pad / 2)).ordConnected.uIcc_subset hs ht
  -- the jet of `φ`
  set Φ1 : ℝ → Phase → Phase →L[ℝ] ℝ := fun t y => fderiv ℝ (φ t) y with hΦ1
  set Φ2 : ℝ → Phase → Phase →L[ℝ] Phase →L[ℝ] ℝ := fun t y => fderiv ℝ (Φ1 t) y with hΦ2
  set Φ3 : ℝ → Phase → Phase →L[ℝ] Phase →L[ℝ] Phase →L[ℝ] ℝ := fun t y => fderiv ℝ (Φ2 t) y with hΦ3
  obtain ⟨hC4, ⟨Kj, hKj⟩, _, _⟩ := jet_to_contDiff 4 hj
  have hj1 := adj_sol_jet_fderiv (m := 3) hj
  have hj2 := adj_sol_jet_fderiv (m := 2) hj1
  have hj3 := adj_sol_jet_fderiv (m := 1) hj2
  have c0 : ContinuousOn (fun p : ℝ × Phase => φ p.1 p.2) (adj_I T pad ×ˢ univ) :=
    adj_sol_contOn (adj_pic_jet_cont hj)
  have c1 : ContinuousOn (fun p : ℝ × Phase => Φ1 p.1 p.2) (adj_I T pad ×ˢ univ) :=
    adj_sol_contOn (adj_pic_jet_cont hj1)
  have c2 : ContinuousOn (fun p : ℝ × Phase => Φ2 p.1 p.2) (adj_I T pad ×ˢ univ) :=
    adj_sol_contOn (adj_pic_jet_cont hj2)
  have c3 : ContinuousOn (fun p : ℝ × Phase => Φ3 p.1 p.2) (adj_I T pad ×ˢ univ) :=
    adj_sol_contOn (adj_pic_jet_cont hj3)
  have sm0 : ∀ t ∈ adj_I T pad, ContDiff ℝ 4 (φ t) := fun t ht => hC4 ⟨t, ht⟩
  have sm1 : ∀ t ∈ adj_I T pad, ContDiff ℝ 3 (Φ1 t) := fun t ht =>
    (sm0 t ht).fderiv_right (by norm_num)
  have sm2 : ∀ t ∈ adj_I T pad, ContDiff ℝ 2 (Φ2 t) := fun t ht =>
    (sm1 t ht).fderiv_right (by norm_num)
  have d0 : ∀ t ∈ adj_I T pad, ∀ y, HasFDerivAt (φ t) (Φ1 t y) y := fun t ht y =>
    ((sm0 t ht).differentiable (by norm_num) y).hasFDerivAt
  have d1 : ∀ t ∈ adj_I T pad, ∀ y, HasFDerivAt (Φ1 t) (Φ2 t y) y := fun t ht y =>
    ((sm1 t ht).differentiable (by norm_num) y).hasFDerivAt
  have d2 : ∀ t ∈ adj_I T pad, ∀ y, HasFDerivAt (Φ2 t) (Φ3 t y) y := fun t ht y =>
    ((sm2 t ht).differentiable (by norm_num) y).hasFDerivAt
  set K : ℝ := max |B| |Kj| with hK
  have hK0 : 0 ≤ K := (abs_nonneg B).trans (le_max_left _ _)
  have hφK : ∀ t ∈ adj_I T pad, ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j (φ t) y‖ ≤ K := by
    intro t ht j hj4 y
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hB t ht y).trans ((le_abs_self B).trans (le_max_left _ _))
    · have := hKj ⟨t, ht⟩ y j h hj4
      simp only [unitW, mul_one] at this
      exact this.trans ((le_abs_self Kj).trans (le_max_right _ _))
  have b1 : ∀ t ∈ adj_I T pad, ∀ y, ‖Φ1 t y‖ ≤ K := by
    intro t ht y
    have := hφK t ht 1 (by omega) y
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  have b2 : ∀ t ∈ adj_I T pad, ∀ y, ‖Φ2 t y‖ ≤ K := by
    intro t ht y
    have := hφK t ht 2 (by omega) y
    rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
  -- the operator
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos → ℝ, G = fun t x => adj_kernelConvolution (adj_testCurrent f φ t) x :=
    ⟨_, rfl⟩
  have cG : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2) (adj_I T pad ×ˢ univ) :=
    by
      rw [hG]
      exact adj_sol_contOn (s := adj_I T pad) (F := fun t x => adj_kernelConvolution (adj_testCurrent f φ t) x)
        (adj_pic_jet_cont (hii φ ⟨B, hB⟩ hj))
  have bG : ∀ t ∈ adj_I T pad, ∀ x : Pos, |G t x| ≤ C₀ * K := by
    intro t ht x
    have := (hi t ht (φ t) K (sm0 t ht) (hφK t ht)).2 0 (by omega) x
    rw [norm_iteratedFDeriv_zero] at this
    rw [hG]
    exact this
  -- the field
  have hab : -(pad / 2) ≤ T + pad / 2 := by linarith
  let cl : ℝ → ↥(adj_I T pad) := fun t => projIcc (-(pad / 2)) (T + pad / 2) hab t
  have hEj := adj_flow_field_jet hT hpad hD cl (continuous_projIcc (h := hab)) (fun t => projIcc_val hab t)
  obtain ⟨E, hE⟩ : ∃ E : ℝ → Pos → Pos, E = fun t x => RepulsiveChaos.E f t x := ⟨_, rfl⟩
  have cE : ContinuousOn (fun p : ℝ × Pos => E p.1 p.2) (adj_I T pad ×ˢ univ) :=
    by
      rw [hE]
      exact adj_sol_contOn (s := adj_I T pad) (F := fun t x => RepulsiveChaos.E f t x) (adj_pic_jet_cont hEj)
  obtain ⟨CE', hCE'⟩ := hD.extra.2
  set CE : ℝ := max CE' 0 with hCEd
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have bE : ∀ t ∈ adj_I T pad, ∀ x : Pos, ‖E t x‖ ≤ CE := by
    intro t ht x
    have := hCE' t (hIw t ht) x 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at this
    rw [hE]
    exact this.trans (le_max_left _ _)
  -- the flow
  have fd : ∀ t ∈ adj_I T pad, ∀ s ∈ adj_I T pad, ∀ z,
      HasDerivAt (fun u => Φ u t z) ((Φ s t z).2, E s (Φ s t z).1) s :=
    fun t ht s hs z => by
      rw [hE]
      exact hΦ.deriv t (hIw t ht) s (hIw s hs) z
  have gc : ∀ t ∈ adj_I T pad, ∀ z, ContinuousOn (fun u => G u (Φ u t z).1) (adj_I T pad) := by
    intro t ht z
    have hc : ContinuousOn (fun u => (Φ u t z).1) (adj_I T pad) := fun u hu =>
      (continuous_fst.continuousAt.comp (fd t ht u hu z).continuousAt).continuousWithinAt
    exact adj_sol_compOn cG hc
  -- along characteristics
  have hchar : ∀ s ∈ adj_I T pad, ∀ t ∈ adj_I T pad, ∀ z,
      φ s (Φ s t z) = ψ (Φ τ t z) - ∫ u in s..τ, G u (Φ u t z).1 := by
    intro s hs t ht z
    rw [hP s hs, hΦ.comp τ (hIw τ hτI) s (hIw s hs) t (hIw t ht)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := huIcc s hs τ hτI hu
    simp only [hΦ.comp u (hIw u hu') s (hIw s hs) t (hIw t ht), hG]
  have hder : ∀ s ∈ U, ∀ z, HasDerivAt (fun r => φ r (Φ r s z)) (G s z.1) s := by
    intro s hs z
    have hsI := hUI hs
    set g : ℝ → ℝ := fun u => G u (Φ u s z).1 with hg
    have hgc : ContinuousOn g U := (gc s hsI z).mono hUI
    have h := intervalIntegral.integral_hasDerivAt_left (f := g) (a := s) (b := τ)
      (((gc s hsI z).mono (huIcc s hsI τ hτI)).intervalIntegrable)
      (hgc.stronglyMeasurableAtFilter hUo s hs) (hgc.continuousAt (hUo.mem_nhds hs))
    have h' := h.const_sub (ψ (Φ τ s z))
    have e : g s = G s z.1 := by simp only [hg, hΦ.self s (hIw s hsI)]
    rw [neg_neg, e] at h'
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hs] with r hr
    exact hchar r (hUI hr) s hsI z
  -- the time derivative
  set Dt : ℝ → Phase → ℝ := fun s y => G s y.1 - Φ1 s y (y.2, E s y.1) with hDt
  have hdt : ∀ s ∈ U, ∀ y, HasDerivAt (fun r => φ r y) (Dt s y) s := by
    intro s hs y
    have hsI := hUI hs
    set V : Phase := (y.2, E s y.1) with hV
    have hX : HasDerivAt (fun r => Φ r s y) V s := by
      have h := fd s hsI s hsI y
      rwa [hΦ.self s (hIw s hsI)] at h
    have hXs : Φ s s y = y := hΦ.self s (hIw s hsI) y
    have hXt : Tendsto (fun r => Φ r s y) (𝓝 s) (𝓝 y) := by
      have := hX.continuousAt.tendsto
      rwa [hXs] at this
    have ho := adj_sol_isLittleO (φ := φ) (φ' := Φ1) (s := s) (y := y) (X := fun r => Φ r s y) hXt
      (by
        filter_upwards [hUo.mem_nhds hs] with r hr
        exact d0 r (hUI hr))
      (c1.continuousAt (mem_of_superset ((hUo.prod isOpen_univ).mem_nhds
        (show (s, y) ∈ U ×ˢ (univ : Set Phase) from ⟨hs, mem_univ _⟩)) (prod_mono hUI Subset.rfl)))
    have hOX : (fun r => Φ r s y - y) =O[𝓝 s] (fun r => r - s) := by
      have := hX.hasFDerivAt.isBigO_sub
      simpa only [hXs] using this
    have hoX : (fun r => Φ r s y - y - (r - s) • V) =o[𝓝 s] (fun r => r - s) := by
      have := hasDerivAt_iff_isLittleO.1 hX
      simpa only [hXs] using this
    have hh : HasDerivAt (fun r => φ r (Φ r s y) - φ r y) (Φ1 s y V) s := by
      rw [hasDerivAt_iff_isLittleO]
      have h1 := ho.trans_isBigO hOX
      have h2 := ((Φ1 s y).isBigO_comp (fun r => Φ r s y - y - (r - s) • V) (𝓝 s)).trans_isLittleO hoX
      refine (h1.add h2).congr_left fun r => ?_
      simp only [hXs, sub_self, sub_zero, map_sub, map_smul]
      abel
    have h := (hder s hs y).sub hh
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    simp
  -- continuity on `U`
  have hsubU : U ×ˢ (univ : Set Phase) ⊆ adj_I T pad ×ˢ univ := prod_mono hUI Subset.rfl
  have mapx : MapsTo (fun p : ℝ × Phase => (p.1, p.2.1)) (U ×ˢ univ) (adj_I T pad ×ˢ univ) :=
    fun p hp => ⟨hUI hp.1, mem_univ _⟩
  have cpx : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cGU : ContinuousOn (fun p : ℝ × Phase => G p.1 p.2.1) (U ×ˢ univ) := cG.comp cpx.continuousOn mapx
  have cEU : ContinuousOn (fun p : ℝ × Phase => E p.1 p.2.1) (U ×ˢ univ) := cE.comp cpx.continuousOn mapx
  have c1U := c1.mono hsubU
  have c2U := c2.mono hsubU
  have c3U := c3.mono hsubU
  have cv : ContinuousOn (fun p : ℝ × Phase => ((p.2.2, E p.1 p.2.1) : Phase)) (U ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn.prodMk cEU
  have cDt : ContinuousOn (fun p : ℝ × Phase => Dt p.1 p.2) (U ×ˢ univ) := cGU.sub (c1U.clm_apply cv)
  obtain ⟨hFD, hC1⟩ := adj_sol_partial hUo (g := φ) (gt := Dt) (gy := Φ1) hdt
    (fun s hs y => d0 s (hUI hs) y) cDt c1U
  -- the second velocity derivative
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℝ → Phase → Pos →L[ℝ] Pos →L[ℝ] ℝ, P2 = fun r y =>
    -(adj_sol_pre.comp ((adj_sol_flip (Φ2 r y)).comp (ContinuousLinearMap.inl ℝ Pos Pos) +
        (adj_sol_flip.comp ((Φ3 r y).comp (ContinuousLinearMap.inr ℝ Pos Pos))).flip (y.2, E r y.1)) +
      ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)).comp
        ((Φ2 r y).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := ⟨_, rfl⟩
  have cP2 : ContinuousOn (fun p : ℝ × Phase => P2 p.1 p.2) (U ×ˢ univ) := by
    rw [hP2]
    refine ContinuousOn.neg (ContinuousOn.add (continuousOn_const.clm_comp (ContinuousOn.add ?_ ?_))
      (continuousOn_const.clm_comp (c2U.clm_comp continuousOn_const)))
    · exact (adj_sol_flip.continuous.comp_continuousOn c2U).clm_comp continuousOn_const
    · have h : ContinuousOn (fun p : ℝ × Phase =>
          adj_sol_flip.comp ((Φ3 p.1 p.2).comp (ContinuousLinearMap.inr ℝ Pos Pos))) (U ×ˢ univ) :=
        continuousOn_const.clm_comp (c3U.clm_comp continuousOn_const)
      exact ((ContinuousLinearMap.flipₗᵢ ℝ Pos Phase (Phase →L[ℝ] ℝ)).continuous.comp_continuousOn h).clm_apply
        cv
  set R2 : ℝ → Phase → Pos →L[ℝ] Pos →L[ℝ] ℝ := fun s y => adj_sol_res (Φ2 s y) with hR2
  have hR2t : ∀ s ∈ U, ∀ y, HasDerivAt (fun r => R2 r y) (P2 s y) s := by
    intro s hs y
    set x : Pos := y.1 with hx
    set P : ℝ → Pos → ℝ := fun r v => -(Φ1 r (x, v) (v, E r x)) with hPd
    set P1 : ℝ → Pos → Pos →L[ℝ] ℝ := fun r v =>
      -(adj_sol_pre ((adj_sol_flip (Φ2 r (x, v))) (v, E r x)) +
        (Φ1 r (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) with hP1
    have hBd : ∀ (r : ℝ) (v : Pos), HasFDerivAt (fun v : Pos => ((v, E r x) : Phase))
        (ContinuousLinearMap.inl ℝ Pos Pos) v := fun r v => hasFDerivAt_prodMk_left v (E r x)
    have hιv : ∀ v : Pos, HasFDerivAt (fun v : Pos => ((x, v) : Phase))
        (ContinuousLinearMap.inr ℝ Pos Pos) v := fun v => hasFDerivAt_prodMk_right x v
    have dP : ∀ r ∈ U, ∀ v, HasFDerivAt (P r) (P1 r v) v := by
      intro r hr v
      have ha := (d1 r (hUI hr) (x, v)).comp v (hιv v)
      have h := (ha.clm_apply (hBd r v)).neg
      have e : P1 r v = -((Φ1 r (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) +
          ((Φ2 r (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)).flip (v, E r x)) := by
        refine ContinuousLinearMap.ext fun k => ?_
        show -(Φ2 r (x, v) (0, k) (v, E r x) + Φ1 r (x, v) (k, 0)) =
          -(Φ1 r (x, v) (k, 0) + Φ2 r (x, v) (0, k) (v, E r x))
        rw [add_comm]
      rw [e]
      exact h
    have dP1 : ∀ r ∈ U, ∀ v, HasFDerivAt (P1 r) (P2 r (x, v)) v := by
      intro r hr v
      have ha := (d2 r (hUI hr) (x, v)).comp v (hιv v)
      have hb := adj_sol_flip.hasFDerivAt.comp v ha
      have h1 := adj_sol_pre.hasFDerivAt.comp v (hb.clm_apply (hBd r v))
      have h2 := ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip
        (ContinuousLinearMap.inl ℝ Pos Pos)).hasFDerivAt.comp v ((d1 r (hUI hr) (x, v)).comp v (hιv v))
      rw [hP2]
      exact (h1.add h2).neg
    have mapv : MapsTo (fun p : ℝ × Pos => (p.1, ((x, p.2) : Phase))) (U ×ˢ univ) (U ×ˢ univ) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    have cpv : Continuous (fun p : ℝ × Pos => (p.1, ((x, p.2) : Phase))) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have c1v : ContinuousOn (fun p : ℝ × Pos => Φ1 p.1 (x, p.2)) (U ×ˢ univ) := c1U.comp cpv.continuousOn mapv
    have c2v : ContinuousOn (fun p : ℝ × Pos => Φ2 p.1 (x, p.2)) (U ×ˢ univ) := c2U.comp cpv.continuousOn mapv
    have cBv : ContinuousOn (fun p : ℝ × Pos => ((p.2, E p.1 x) : Phase)) (U ×ˢ univ) := cv.comp cpv.continuousOn mapv
    have cPv : ContinuousOn (fun p : ℝ × Pos => P p.1 p.2) (U ×ˢ univ) := (c1v.clm_apply cBv).neg
    have cP1v : ContinuousOn (fun p : ℝ × Pos => P1 p.1 p.2) (U ×ˢ univ) := by
      refine ContinuousOn.neg (ContinuousOn.add ?_ (c1v.clm_comp continuousOn_const))
      exact adj_sol_pre.continuous.comp_continuousOn
        ((adj_sol_flip.continuous.comp_continuousOn c2v).clm_apply cBv)
    have cP2v : ContinuousOn (fun p : ℝ × Pos => P2 p.1 (x, p.2)) (U ×ˢ univ) := cP2.comp cpv.continuousOn mapv
    -- integral formula
    have key : ∀ r ∈ U, ∀ v : Pos, R2 r (x, v) = R2 s (x, v) + ∫ q in s..r, P2 q (x, v) := by
      intro r hr v
      have hsr : uIcc s r ⊆ U := huIccU s hs r hr
      have hsub' : ∀ {X : Type}, uIcc s r ×ˢ (univ : Set X) ⊆ U ×ˢ univ := @fun X => Set.prod_mono hsr (Subset.refl (univ : Set X))
      have hGi : IntervalIntegrable (fun q => G q x) volume s r := by
        refine ContinuousOn.intervalIntegrable ?_
        exact adj_sol_compOn (cG.mono (Set.prod_mono (hsr.trans hUI) Subset.rfl)) continuousOn_const
      have hPi : ∀ v : Pos, IntervalIntegrable (fun q => P q v) volume s r := fun v =>
        (cPv.comp (continuousOn_id.prodMk continuousOn_const)
          (fun q hq => ⟨hsr hq, mem_univ _⟩)).intervalIntegrable
      have e0 : ∀ v : Pos, (∫ q in s..r, P q v) = φ r (x, v) - φ s (x, v) - ∫ q in s..r, G q x := by
        intro v
        have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := r)
          (f := fun q => φ q (x, v)) (f' := fun q => G q x + P q v)
          (fun q hq => by
            have h := hdt q (hsr hq) (x, v)
            simp only [hDt, sub_eq_add_neg] at h
            exact h)
          (hGi.add (hPi v))
        rw [intervalIntegral.integral_add hGi (hPi v)] at hft
        linarith
      have e1 : ∀ v : Pos, (∫ q in s..r, P1 q v) =
          adj_sol_pre (Φ1 r (x, v)) - adj_sol_pre (Φ1 s (x, v)) := by
        intro v
        have ha := adj_sol_fderiv_integral (a := s) (b := r) (f := P) (f' := P1)
          (fun q hq v => dP q (hsr hq) v) (cPv.mono hsub') (cP1v.mono hsub') v
        have hb : HasFDerivAt (fun v => ∫ q in s..r, P q v)
            (adj_sol_pre (Φ1 r (x, v)) - adj_sol_pre (Φ1 s (x, v))) v := by
          rw [funext e0]
          exact (((d0 r (hUI hr) (x, v)).comp v (hιv v)).sub ((d0 s (hUI hs) (x, v)).comp v (hιv v))).sub_const _
        exact ha.unique hb
      have ha := adj_sol_fderiv_integral (a := s) (b := r) (f := P1) (f' := fun q v => P2 q (x, v))
        (fun q hq v => dP1 q (hsr hq) v) (cP1v.mono hsub') (cP2v.mono hsub') v
      have hb : HasFDerivAt (fun v => ∫ q in s..r, P1 q v) (R2 r (x, v) - R2 s (x, v)) v := by
        rw [funext e1]
        exact (adj_sol_pre.hasFDerivAt.comp v ((d1 r (hUI hr) (x, v)).comp v (hιv v))).sub
          (adj_sol_pre.hasFDerivAt.comp v ((d1 s (hUI hs) (x, v)).comp v (hιv v)))
      have := ha.unique hb
      rw [this]
      abel
    have cq : ContinuousOn (fun q => P2 q (x, y.2)) U :=
      cP2v.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, mem_univ _⟩
    have h := intervalIntegral.integral_hasDerivAt_right (f := fun q => P2 q (x, y.2)) (a := s) (b := s)
      IntervalIntegrable.refl (cq.stronglyMeasurableAtFilter hUo s hs)
      (cq.continuousAt (hUo.mem_nhds hs))
    refine (h.const_add (R2 s (x, y.2))).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hs] with r hr
    exact key r hr y.2
  -- joint `C^1` of the Hessian
  set L : (Phase →L[ℝ] Phase →L[ℝ] ℝ) →L[ℝ] (Pos [×2]→L[ℝ] ℝ) := adj_sol_Psi.comp adj_sol_res with hL
  have cHt : ContinuousOn (fun p : ℝ × Phase => adj_sol_Psi (P2 p.1 p.2)) (U ×ˢ univ) :=
    adj_sol_Psi.continuous.comp_continuousOn cP2
  have cHy : ContinuousOn (fun p : ℝ × Phase => L.comp (Φ3 p.1 p.2)) (U ×ˢ univ) := continuousOn_const.clm_comp c3U
  obtain ⟨hHD, hHC⟩ := adj_sol_partial hUo (g := fun s y => L (Φ2 s y)) (gt := fun s y => adj_sol_Psi (P2 s y))
    (gy := fun s y => L.comp (Φ3 s y))
    (fun s hs y => adj_sol_Psi.hasFDerivAt.comp_hasDerivAt s (hR2t s hs y))
    (fun s hs y => L.hasFDerivAt.comp y (d2 s (hUI hs) y)) cHt cHy
  have hHeq : ∀ s ∈ U, ∀ y : Phase, adj_velocityHessian φ s y = L (Φ2 s y) := by
    intro s hs y
    have hsI := hUI hs
    set x : Pos := y.1 with hx
    have hf1 : fderiv ℝ (fun v : Pos => φ s (x, v)) = fun v => adj_sol_pre (Φ1 s (x, v)) := by
      funext v
      exact ((d0 s hsI (x, v)).comp v (hasFDerivAt_prodMk_right x v)).fderiv
    have hf2 : fderiv ℝ (fderiv ℝ (fun v : Pos => φ s (x, v))) y.2 = adj_sol_res (Φ2 s (x, y.2)) := by
      rw [hf1]
      exact (adj_sol_pre.hasFDerivAt.comp y.2
        ((d1 s hsI (x, y.2)).comp y.2 (hasFDerivAt_prodMk_right x y.2))).fderiv
    unfold adj_velocityHessian
    rw [adj_sol_hess, hf2]
    rfl
  -- symmetry of the third derivative
  have sym : ∀ t ∈ U, ∀ y a b c, Φ3 t y a b c = Φ3 t y b c a := fun t ht y a b c =>
    adj_sol_sym (sm0 t (hUI ht)) y a b c
  -- the window
  have hsubW : paddedWindow T (pad / 4) ⊆ U := by
    intro t ht
    have a : t ∈ Ioo (-(pad / 4)) (T + pad / 4) := ht
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have hD0 : ∀ t ∈ U, ∀ z : Phase, adj_timeTransport φ t z = G t z.1 - Φ1 t z (0, E t z.1) := by
    intro t ht z
    unfold adj_timeTransport
    rw [(hFD t ht z).fderiv]
    show (1 : ℝ) • (G t z.1 - Φ1 t z (z.2, E t z.1)) + Φ1 t z (z.2, 0) = _
    have e : ((z.2, E t z.1) : Phase) = (z.2, 0) + (0, E t z.1) := by simp
    rw [e, map_add, one_smul]
    ring
  have hE0 : ∀ e : Pos, ‖((0, e) : Phase)‖ = ‖e‖ := fun e => by simp [Prod.norm_def]
  have hE1 : ∀ e : Pos, ‖((e, 0) : Phase)‖ = ‖e‖ := fun e => by simp [Prod.norm_def]
  set N : ℝ := ‖adj_sol_Psi‖ * (K * CE + 2 * K) with hN
  have hN0 : 0 ≤ N := mul_nonneg (norm_nonneg _) (by positivity)
  set M : ℝ := 1 + K + C₀ * K + K * CE + N with hM
  have hKCE : 0 ≤ K * CE := mul_nonneg hK0 hCE0
  have hCK : 0 ≤ C₀ * K := mul_nonneg hC₀ hK0
  have hH2 : ∀ t ∈ U, ∀ z : Phase,
      ‖fderiv ℝ (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2) (t, z) (1, (z.2, 0))‖ ≤ N := by
    intro t ht z
    have htI := hUI ht
    have ev : (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2) =ᶠ[𝓝 (t, z)]
        fun p => L (Φ2 p.1 p.2) := by
      filter_upwards [(hUo.prod isOpen_univ).mem_nhds (show (t, z) ∈ U ×ˢ (univ : Set Phase) from
        ⟨ht, mem_univ _⟩)] with p hp
      exact hHeq p.1 hp.1 p.2
    rw [ev.fderiv_eq, (hHD t ht z).fderiv]
    have e : ((ContinuousLinearMap.fst ℝ ℝ Phase).smulRight (adj_sol_Psi (P2 t z)) +
        (L.comp (Φ3 t z)).comp (ContinuousLinearMap.snd ℝ ℝ Phase)) (1, (z.2, 0)) =
        adj_sol_Psi (P2 t z + adj_sol_res (Φ3 t z (z.2, 0))) := by
      show (1 : ℝ) • adj_sol_Psi (P2 t z) + adj_sol_Psi (adj_sol_res (Φ3 t z (z.2, 0))) = _
      rw [one_smul, map_add]
    rw [e]
    refine (adj_sol_Psi.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun h k => ?_
    have hval : (P2 t z + adj_sol_res (Φ3 t z (z.2, 0))) h k =
        -(Φ2 t z (0, k) (h, 0) + Φ3 t z (0, h) (0, k) (0, E t z.1) + Φ2 t z (0, h) (k, 0)) := by
      have e1 : (P2 t z + adj_sol_res (Φ3 t z (z.2, 0))) h k =
          -(Φ2 t z (0, k) (h, 0) + Φ3 t z (0, h) (0, k) (z.2, E t z.1) + Φ2 t z (0, h) (k, 0)) +
            Φ3 t z (z.2, 0) (0, h) (0, k) := by
        rw [hP2]
        rfl
      have e2 : ((z.2, E t z.1) : Phase) = (z.2, 0) + (0, E t z.1) := by simp
      rw [e1, sym t ht z (z.2, 0) (0, h) (0, k), e2, map_add]
      ring
    rw [hval, norm_neg]
    have h2 : ∀ a b : Phase, ‖Φ2 t z a b‖ ≤ K * ‖a‖ * ‖b‖ := fun a b =>
      (Φ2 t z).le_of_opNorm₂_le_of_le (b2 t htI z) le_rfl le_rfl
    have b3 : ‖Φ3 t z‖ ≤ K := by
      have := hφK t htI 3 (by omega) z
      rwa [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_zero] at this
    have h3 : ‖Φ3 t z (0, h) (0, k) (0, E t z.1)‖ ≤ K * ‖h‖ * ‖k‖ * CE := by
      have h4 : ‖Φ3 t z (0, h) (0, k)‖ ≤ K * ‖h‖ * ‖k‖ := by
        have := (Φ3 t z).le_of_opNorm₂_le_of_le b3 (le_of_eq (hE0 h)) (le_of_eq (hE0 k))
        exact this
      exact (Φ3 t z (0, h) (0, k)).le_of_opNorm_le_of_le h4 ((hE0 _).le.trans (bE t htI _))
    have h5 := h2 (0, k) (h, 0)
    have h6 := h2 (0, h) (k, 0)
    rw [hE0, hE1] at h5 h6
    refine (norm_add₃_le).trans ?_
    refine (add_le_add (add_le_add h5 h3) h6).trans_eq ?_
    ring
  refine ⟨?_, pad / 4, M, by linarith, by linarith, ?_, ?_⟩
  · funext z
    rw [hP τ hτI, hΦ.self τ (hIw τ hτI), intervalIntegral.integral_same, sub_zero]
  · refine ⟨by positivity, fun t ht => sm0 t (hUI (hsubW ht)), fun t ht z j hj4 => ?_, ?_, ?_,
      fun t ht z => ?_, fun t ht z => ?_⟩
    · exact (hφK t (hUI (hsubW ht)) j hj4 z).trans (by linarith)
    · exact hC1.mono (prod_mono hsubW Subset.rfl)
    · refine (hHC.mono (prod_mono hsubW Subset.rfl)).congr fun p hp => ?_
      exact hHeq p.1 (hsubW hp.1) p.2
    · have htU := hsubW ht
      have htI := hUI htU
      rw [hD0 t htU z]
      have h1 : |Φ1 t z (0, E t z.1)| ≤ K * CE := by
        rw [← Real.norm_eq_abs]
        exact (Φ1 t z).le_of_opNorm_le_of_le (b1 t htI z) ((hE0 _).le.trans (bE t htI _))
      have h2 : |G t z.1 - Φ1 t z (0, E t z.1)| ≤ M :=
        (abs_sub _ _).trans (by linarith [bG t htI z.1])
      exact h2.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg z.2]))
    · exact (hH2 t (hsubW ht) z).trans (by linarith)
  · intro t ht z
    have htU := hsubW ht
    have htI := hUI htU
    have hgrad : inner ℝ (E t z.1) (adj_velocityGrad φ t z) = Φ1 t z (0, E t z.1) := by
      have hc : HasFDerivAt (fun v : Pos => φ t (z.1, v))
          ((Φ1 t z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
        (d0 t htI (z.1, z.2)).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
      unfold adj_velocityGrad gradient
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, hc.fderiv]
      rfl
    unfold adj_linearisedGenerator
    rw [hD0 t htU z]
    have e1 : RepulsiveChaos.E f t z.1 = E t z.1 := by rw [hE]
    have e2 : adj_kernelConvolution (adj_testCurrent f φ t) z.1 = G t z.1 := by rw [hG]
    rw [e1, e2, hgrad]
    ring

end ChaosF.Proofs
