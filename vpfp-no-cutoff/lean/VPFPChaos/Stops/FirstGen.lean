module

public import VPFPChaos.Stops.FirstDefs
public import VPFPChaos.Stops.FirstTest
public import VPFPChaos.Stops.PairGen

/-! # The generator and the dual norm of the first approach (`Stops/FirstGen.lean`)

Section C of `scratch/audit/FirstApproachPlan.lean` (except `K_near_regular` and `genK_rel`, proved in `PairGen`),
and section D (measurability of the majorants and `isMaj_all`). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The partial gradient in the second slot of a smooth function on `ℝ³ × ℝ³` is jointly continuous. -/
theorem partial_snd_cont (F : Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (fun q : Phase => gradient (fun u => F (q.1, u)) q.2) := by
  have hd : ∀ q : Phase, fderiv ℝ (fun u => F (q.1, u)) q.2 =
      (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    intro q
    have h1 : HasFDerivAt (fun u : Pos => (q.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have h2 : HasFDerivAt F (fderiv ℝ F q) ((fun u : Pos => (q.1, u)) q.2) :=
      ((hF.differentiable (by simp)) q).hasFDerivAt
    exact (h2.comp q.2 h1).fderiv
  have hc : Continuous (fun q : Phase => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have heq : (fun q : Phase => gradient (fun u => F (q.1, u)) q.2) =
      (fun q : Phase => (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
    funext q
    unfold gradient
    rw [hd q]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hc

/-- The partial gradient in the first slot of a smooth function on `ℝ³ × ℝ³` is jointly continuous. -/
theorem partial_fst_cont (F : Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (fun q : Phase => gradient (fun z => F (z, q.2)) q.1) := by
  have hd : ∀ q : Phase, fderiv ℝ (fun z => F (z, q.2)) q.1 =
      (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ Pos Pos) := by
    intro q
    have h1 : HasFDerivAt (fun z : Pos => (z, q.2)) (ContinuousLinearMap.inl ℝ Pos Pos) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have h2 : HasFDerivAt F (fderiv ℝ F q) ((fun z : Pos => (z, q.2)) q.1) :=
      ((hF.differentiable (by simp)) q).hasFDerivAt
    exact (h2.comp q.1 h1).fderiv
  have hc : Continuous (fun q : Phase => (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ Pos Pos)) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  have heq : (fun q : Phase => gradient (fun z => F (z, q.2)) q.1) =
      (fun q : Phase => (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ Pos Pos))) := by
    funext q
    unfold gradient
    rw [hd q]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hc

/-- The Laplacian in the second slot of a smooth function on `ℝ³ × ℝ³` is jointly continuous. -/
theorem lap_snd_cont (F : Phase → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (fun q : Phase => Laplacian.laplacian (fun u => F (q.1, u)) q.2) := by
  have hT : Continuous (fun p : Phase => iteratedFDeriv ℝ 2 F p) :=
    hF.continuous_iteratedFDeriv (by simp)
  have hG : ∀ c : Phase, ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => F (p + c)) :=
    fun c => hF.comp (contDiff_id.add contDiff_const)
  have hd : ∀ q : Phase, ∀ u : Pos, iteratedFDeriv ℝ 2 (fun v => F (q.1, v)) u =
      (iteratedFDeriv ℝ 2 F (q.1, u)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ Pos Pos) := by
    intro q u
    have hfun : (fun v : Pos => F (q.1, v)) = (fun p : Phase => F (p + (q.1, 0))) ∘
        (ContinuousLinearMap.inr ℝ Pos Pos) := by
      funext v
      simp
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ (hG (q.1, 0)) u (by norm_num)]
    congr 1
    rw [iteratedFDeriv_comp_add_right]
    simp
  have heq : (fun q : Phase => Laplacian.laplacian (fun u => F (q.1, u)) q.2) =
      (fun q : Phase => ∑ i, (iteratedFDeriv ℝ 2 F q).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Pos Pos) ![(stdOrthonormalBasis ℝ Pos) i, (stdOrthonormalBasis ℝ Pos) i]) := by
    funext q
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only
    congr 1
    funext i
    rw [hd q q.2]
  rw [heq]
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (continuous_eval_const _).comp hT

/-- The relative-variable region `relS` is measurable. -/
theorem measurableSet_relS (N : ℕ) (M : ℝ) : MeasurableSet (relS N M) := by
  unfold relS
  exact (measurableSet_lt measurable_const (measurable_norm.comp measurable_fst)).inter
    (measurableSet_lt (measurable_norm.comp measurable_snd) measurable_const)

theorem measurable_valMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (valMaj N M Φ) := by
  unfold valMaj
  exact (ENNReal.measurable_ofReal.comp (phiCut_contDiff hN hM h).continuous.measurable).indicator
    (measurableSet_relS N M)

theorem measurable_opMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (opMaj I N M Φ) := by
  have hφ := phiCut_contDiff hN hM h
  have hA : Measurable (fun q : Phase => inner ℝ q.2 (gradient (fun z => phiCut N M Φ z q.2) q.1)) :=
    (continuous_snd.inner (partial_fst_cont (fun q : Phase => phiCut N M Φ q.1 q.2) hφ)).measurable
  have hB : Measurable (fun q : Phase => inner ℝ q.1 (gradient (fun u => phiCut N M Φ q.1 u) q.2)) :=
    (continuous_fst.inner (partial_snd_cont (fun q : Phase => phiCut N M Φ q.1 q.2) hφ)).measurable
  have hC : Measurable (fun q : Phase => Laplacian.laplacian (fun u => phiCut N M Φ q.1 u) q.2) :=
    (lap_snd_cont (fun q : Phase => phiCut N M Φ q.1 q.2) hφ).measurable
  have hD : Measurable (fun q : Phase => (-1 : ℝ) * (2 * I.c / N) / ‖q.1‖ ^ 3) :=
    measurable_const.div ((measurable_norm.comp measurable_fst).pow_const 3)
  have hpair : Measurable (fun q : Phase => pairOp (-1) (2 * I.c / N) I.σ (phiCut N M Φ) q.1 q.2) := by
    unfold pairOp
    exact (hA.add (hD.mul hB)).add (measurable_const.mul hC)
  unfold opMaj
  exact (ENNReal.measurable_ofReal.comp hpair).indicator (measurableSet_relS N M)

theorem measurable_gradMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (gradMaj N M Φ) := by
  unfold gradMaj
  exact (ENNReal.measurable_ofReal.comp (continuous_norm.comp
    (partial_snd_cont (fun q : Phase => phiCut N M Φ q.1 q.2) (phiCut_contDiff hN hM h))).measurable).indicator
    (measurableSet_relS N M)

/-- The region `relS` is open. -/
theorem relS_isOpen (N : ℕ) (M : ℝ) : IsOpen (relS N M) := by
  unfold relS
  exact (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

/-- On `relS`, the cut test function is the angular one. -/
theorem phiCut_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} {q : Phase}
    (hq : q ∈ relS N M) : phiCut N M Φ q.1 q.2 = Φ q.1 q.2 :=
  phiCut_eq hN hM hq.1.le hq.2.le

/-- In `u`, the cut and the angular test function agree near a point of `relS`. -/
theorem phiCut_ev_u {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} {z u : Pos}
    (hq : (z, u) ∈ relS N M) : (fun u' => phiCut N M Φ z u') =ᶠ[nhds u] (fun u' => Φ z u') := by
  have hc : Continuous (fun u' : Pos => (z, u')) := continuous_const.prodMk continuous_id
  have hopen : IsOpen ((fun u' : Pos => (z, u')) ⁻¹' relS N M) := (relS_isOpen N M).preimage hc
  have hm : u ∈ (fun u' : Pos => (z, u')) ⁻¹' relS N M := hq
  filter_upwards [hopen.mem_nhds hm] with u' hu'
  exact phiCut_eq_relS (q := (z, u')) hN hM hu'

/-- In `z`, the cut and the angular test function agree near a point of `relS`. -/
theorem phiCut_ev_z {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} {z u : Pos}
    (hq : (z, u) ∈ relS N M) : (fun z' => phiCut N M Φ z' u) =ᶠ[nhds z] (fun z' => Φ z' u) := by
  have hc : Continuous (fun z' : Pos => (z', u)) := continuous_id.prodMk continuous_const
  have hopen : IsOpen ((fun z' : Pos => (z', u)) ⁻¹' relS N M) := (relS_isOpen N M).preimage hc
  have hm : z ∈ (fun z' : Pos => (z', u)) ⁻¹' relS N M := hq
  filter_upwards [hopen.mem_nhds hm] with z' hz'
  exact phiCut_eq_relS (q := (z', u)) hN hM hz'

/-- `valMaj` is the indicator of `relS` of the angular test function. -/
theorem valMaj_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (Φ : Pos → Pos → ℝ) :
    valMaj N M Φ = (relS N M).indicator (fun q => ENNReal.ofReal (Φ q.1 q.2)) := by
  funext q
  unfold valMaj
  by_cases hq : q ∈ relS N M
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, phiCut_eq_relS hN hM hq]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]

/-- The `u`-gradient of the cut function equals that of the angular one on `relS`. -/
theorem gradU_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (Φ : Pos → Pos → ℝ) {q : Phase}
    (hq : q ∈ relS N M) : gradient (fun u' => phiCut N M Φ q.1 u') q.2 = gradient (fun u' => Φ q.1 u') q.2 := by
  unfold gradient
  rw [Filter.EventuallyEq.fderiv_eq (phiCut_ev_u hN hM hq)]

/-- `pairOp` of the cut function equals `pairOp` of the angular one on `relS`. -/
theorem pairOp_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (I : Interaction) (Φ : Pos → Pos → ℝ)
    {q : Phase} (hq : q ∈ relS N M) :
    pairOp (-1) (2 * I.c / N) I.σ (phiCut N M Φ) q.1 q.2 = pairOp (-1) (2 * I.c / N) I.σ Φ q.1 q.2 := by
  have e1 : gradient (fun z' => phiCut N M Φ z' q.2) q.1 = gradient (fun z' => Φ z' q.2) q.1 := by
    unfold gradient
    rw [Filter.EventuallyEq.fderiv_eq (phiCut_ev_z hN hM hq)]
  have e2 : gradient (fun u' => phiCut N M Φ q.1 u') q.2 = gradient (fun u' => Φ q.1 u') q.2 :=
    gradU_eq_relS hN hM Φ hq
  have e3 : Laplacian.laplacian (fun u' => phiCut N M Φ q.1 u') q.2 =
      Laplacian.laplacian (fun u' => Φ q.1 u') q.2 :=
    (InnerProductSpace.laplacian_congr_nhds (phiCut_ev_u hN hM hq)).eq_of_nhds
  unfold pairOp
  rw [e1, e2, e3]

/-- `opMaj` is the indicator of `relS` of the angular operator. -/
theorem opMaj_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (I : Interaction) (Φ : Pos → Pos → ℝ) :
    opMaj I N M Φ = (relS N M).indicator (fun q => ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ Φ q.1 q.2)) := by
  funext q
  unfold opMaj
  by_cases hq : q ∈ relS N M
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, pairOp_eq_relS hN hM I Φ hq]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]

/-- `gradMaj` is the indicator of `relS` of the `u`-gradient of the angular function. -/
theorem gradMaj_eq_relS {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (Φ : Pos → Pos → ℝ) :
    gradMaj N M Φ = (relS N M).indicator (fun q => ENNReal.ofReal ‖gradient (fun u' => Φ q.1 u') q.2‖) := by
  funext q
  unfold gradMaj
  by_cases hq : q ∈ relS N M
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, gradU_eq_relS hN hM Φ hq]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]

/-- The pair operator of an angular function vanishes for `|z| > 1/8`. -/
theorem pairOp_supp {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (I : Interaction) (h : IsAngular I N M l0 C Φ)
    (z u : Pos) (hz : 1 / 8 < ‖z‖) : pairOp (-1) (2 * I.c / N) I.σ Φ z u = 0 := by
  have hzero : (fun z' => Φ z' u) =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z' hz'
    exact h.supp z' u hz'
  have hu : (fun u' => Φ z u') = (fun _ => (0 : ℝ)) := funext fun u' => h.supp z u' hz
  unfold pairOp
  have g1 : gradient (fun z' => Φ z' u) z = 0 := by
    unfold gradient
    rw [Filter.EventuallyEq.fderiv_eq hzero]
    simp
  have g2 : gradient (fun u' => Φ z u') u = 0 := by
    rw [hu]
    simp [gradient]
  have g3 : Laplacian.laplacian (fun u' => Φ z u') u = 0 := by
    rw [hu, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  rw [g1, g2, g3]
  simp

/-- The indicator of `relS` of a nonnegative function, with the star integrand, is bounded by `starInt`. -/
theorem lint_star_bound {N : ℕ} {M : ℝ} (a lam : ℝ) (g : Pos → Pos → ℝ) (hg0 : ∀ z u, 0 ≤ g z u)
    (H : Phase → ℝ≥0∞) (hH : ∀ q, H q = (relS N M).indicator (fun q => ENNReal.ofReal (g q.1 q.2)) q) :
    ∫⁻ q, H q ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp ((lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))
      ≤ starInt N a lam g := by
  have hpt : ∀ q : Phase, H q ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp ((lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))
      = (relS N M).indicator (fun q => ENNReal.ofReal (|g q.1 q.2| ^ (256 / 255 : ℝ) *
          Real.exp ((lam * a / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))) q := by
    intro q
    by_cases hq : q ∈ relS N M
    · rw [hH, Set.indicator_of_mem hq, Set.indicator_of_mem hq, ENNReal.ofReal_rpow_of_nonneg (hg0 _ _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hg0 _ _) _), abs_of_nonneg (hg0 _ _)]
    · rw [hH, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      simp
  rw [lintegral_congr hpt, lintegral_indicator (measurableSet_relS N M)]
  refine lintegral_mono_set ?_
  intro q hq
  exact le_of_lt hq.1

/-- `ENNReal.ofReal` ignores negative parts. -/
theorem ofReal_max_zero_fa (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx]
  · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]

/-- An indicator of `relS` of a nonnegative function whose star integral is bounded is an admissible majorant. -/
theorem isMaj_of_relS {I : Interaction} {N : ℕ} {M l0 C : ℝ} (H : Phase → ℝ≥0∞) (g : Pos → Pos → ℝ)
    (hg0 : ∀ z u, 0 ≤ g z u) (hH : ∀ q, H q = (relS N M).indicator (fun q => ENNReal.ofReal (g q.1 q.2)) q)
    (hmeas : Measurable H) (hsupp : ∀ z u, 1 / 8 < ‖z‖ → H (z, u) = 0)
    (hstar : ∀ lam ∈ Set.Icc (l0 / 2) l0, starInt N (2 * I.c / N) lam g ≤ ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ))) :
    IsMaj I N l0 (C * dStar N ^ 2) H where
  meas := hmeas
  supp := hsupp
  low := fun z u hz => by
    have hnot : (z, u) ∉ relS N M := fun hq => not_lt.2 hz hq.1
    rw [hH, Set.indicator_of_notMem hnot]
  bound := fun lam hlam => (lint_star_bound (2 * I.c / N) lam g hg0 H hH).trans (hstar lam hlam)

/-- On the open set `relS` one has `phiCut = Φ` and the same derivatives; then `starInt` monotone. -/
theorem isMaj_all {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    IsMaj I N l0 (C * dStar N ^ 2) (valMaj N M Φ) ∧ IsMaj I N l0 (C * dStar N ^ 2) (opMaj I N M Φ) ∧
      IsMaj I N l0 (C * dStar N ^ 2) (gradMaj N M Φ) := by
  refine ⟨isMaj_of_relS (M := M) (valMaj N M Φ) (fun z u => Φ z u) (fun z u => (h.range z u).1)
    (fun q => congrFun (valMaj_eq_relS hN hM Φ) q) (measurable_valMaj hN hM h) ?_ (fun lam hlam => (h.star lam hlam).1),
    isMaj_of_relS (M := M) (opMaj I N M Φ) (fun z u => max (pairOp (-1) (2 * I.c / N) I.σ Φ z u) 0)
      (fun z u => le_max_right _ _) ?_ (measurable_opMaj hN hM h) ?_ (fun lam hlam => (h.star lam hlam).2.1),
    isMaj_of_relS (M := M) (gradMaj N M Φ) (fun z u => ‖gradient (fun u' => Φ z u') u‖)
      (fun z u => norm_nonneg _) ?_ (measurable_gradMaj hN hM h) ?_ (fun lam hlam => (h.star lam hlam).2.2)⟩
  · intro z u hz
    rw [valMaj_eq_relS hN hM Φ, Set.indicator_apply]
    split_ifs
    · simp [h.supp z u hz]
    · rfl
  · intro q
    rw [opMaj_eq_relS hN hM I Φ]
    by_cases hq : q ∈ relS N M
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, ofReal_max_zero_fa]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
  · intro z u hz
    rw [opMaj_eq_relS hN hM I Φ, Set.indicator_apply]
    split_ifs
    · simp [pairOp_supp I h z u hz]
    · rfl
  · intro q
    rw [gradMaj_eq_relS hN hM Φ]
  · intro z u hz
    have hu : (fun u' => Φ z u') = fun _ => (0 : ℝ) := funext fun u' => h.supp z u' hz
    rw [gradMaj_eq_relS hN hM Φ, Set.indicator_apply]
    split_ifs
    · simp [hu, gradient]
    · rfl

/-- Copy of `term_le_perSum`: one term of a periodic sum is at most the sum. -/
theorem term_le_perSum_fa (G : Geometry) (H : Phase → ℝ≥0∞) {n : Pos} (hn : n ∈ G.periods) (q : Phase) :
    H (q.1 - n, q.2) ≤ perSum G H q :=
  le_tsum (f := fun m : G.periods => H (q.1 - (m : Pos), q.2)) (⟨n, hn⟩ : G.periods)

/-- Copy of `nearest_period`: a nearest period to a point. -/
theorem nearest_period_fa (G : Geometry) (x : Pos) : ∃ n ∈ G.periods, Metric.infDist x G.periods = ‖x - n‖ := by
  obtain ⟨n, hn, h⟩ := (isClosed_periods G).exists_infDist_eq_dist ⟨0, Geometry.zero_mem_periods G⟩ x
  exact ⟨n, hn, by rw [h, dist_eq_norm]⟩

/-- Copy of `intForce_diff`: the difference of the internal forces of a pair. -/
theorem intForce_diff_fa (I : Interaction) (N : ℕ) (w : Fin 2 → Phase) (hx : (relOf w).1 ∉ I.geom.periods) :
    intForce I N w 0 - intForce I N w 1 = (2 / (N : ℝ)) • I.K (relOf w).1 := by
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  unfold intForce
  rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton]
  have : (w 1).1 - (w 0).1 = -(relOf w).1 := by simp [relOf]
  rw [this, K_neg I hx]
  show _ • I.K (relOf w).1 - _ = _
  rw [smul_neg, sub_neg_eq_add, ← add_smul]
  congr 1; ring

/-- Equal functions near a point have equal gradients there. -/
theorem gradient_eq_fa {f g : Pos → ℝ} {x : Pos} (h : f =ᶠ[nhds x] g) : gradient f x = gradient g x := by
  unfold gradient
  rw [Filter.EventuallyEq.fderiv_eq h]

/-- Pointwise bound of the generator: `intForce 0 - intForce 1 = (2/N) K(x_0 - x_1)`, `K` periodic, `K_near_regular`, `genK_rel`, `perSum_eq`. -/
theorem gen_pointwise (hε : I.ε = -1) {CK : ℝ} (hCK : ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 → ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK)
    (hCK0 : 0 ≤ CK) {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase)
    (hr : rStar N < rd I.geom (w 0).1 (w 1).1) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) :
    ENNReal.ofReal (genK I.σ (psiPair I N M Φ) w (intForce I N w)) ≤
      perSum I.geom (opMaj I N M Φ) (relOf w) + ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj N M Φ) (relOf w) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set F : Phase → ℝ := fun q => perSum I.geom (fun q' : Phase => phiCut N M Φ q'.1 q'.2) q with hF
  have hs : ∀ z u : Pos, 1 / 8 < ‖z‖ → (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (z, u) = 0 :=
    fun z u hz => phiCut_supp h z u hz
  have hgen : genK I.σ (psiPair I N M Φ) w (intForce I N w) =
      inner ℝ (relOf w).2 (gradient (fun x => F (x, (relOf w).2)) (relOf w).1)
        + inner ℝ (intForce I N w 0 - intForce I N w 1) (gradient (fun u => F ((relOf w).1, u)) (relOf w).2)
        + 2 * I.σ * Laplacian.laplacian (fun u => F ((relOf w).1, u)) (relOf w).2 :=
    genK_rel F I.σ w (intForce I N w)
  rw [hgen]
  obtain ⟨n, hn, hd⟩ := nearest_period_fa I.geom (relOf w).1
  have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hd
  rcases le_or_gt (Metric.infDist (relOf w).1 I.geom.periods) (1 / 8) with h1 | h1
  · set z := (relOf w).1 - n with hz
    set u := (relOf w).2 with hudef
    have hzr : rStar N < ‖z‖ := by rw [← hrd]; exact hr
    have hz8 : ‖z‖ ≤ 1 / 8 := by rw [← hd]; exact h1
    have hz0 : 0 < ‖z‖ := (rStar_pos hN).trans hzr
    have hu' : ‖u‖ < velU N M := hu
    have hx : (relOf w).1 ∉ I.geom.periods := fun hx => by
      have h0 := Metric.infDist_zero_of_mem hx
      rw [hd] at h0
      exact hz0.ne' h0
    have hzn : z ∉ I.geom.periods := fun hz' => hx (by
      have h2 := Geometry.sub_mem_periods I.geom hz' (Geometry.sub_mem_periods I.geom (Geometry.zero_mem_periods I.geom) hn)
      simpa [hz] using h2)
    have hKz : I.K (relOf w).1 = I.K z := by
      have := K_add_period I hn hzn
      rw [← this]
      congr 1
      simp [hz]
    rw [intForce_diff_fa I N w hx, hKz]
    -- slices of `F`
    have hopen_x : IsOpen {x : Pos | rStar N < ‖x - n‖ ∧ ‖x - n‖ < 1 / 2} :=
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
        (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)
    have hmem_x : (relOf w).1 ∈ {x : Pos | rStar N < ‖x - n‖ ∧ ‖x - n‖ < 1 / 2} :=
      ⟨hzr, by have : ‖z‖ < 1 / 2 := by linarith
               exact this⟩
    have s1 : (fun x => F (x, u)) =ᶠ[nhds (relOf w).1] (fun x => Φ (x - n) u) := by
      filter_upwards [hopen_x.mem_nhds hmem_x] with x hx'
      show perSum I.geom (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (x, u) = Φ (x - n) u
      rw [perSum_eq I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hn hx'.2]
      exact phiCut_eq hN hM hx'.1.le hu'.le
    have s2 : (fun v => F ((relOf w).1, v)) =ᶠ[nhds u] (fun v => Φ z v) := by
      have hopen_v : IsOpen {v : Pos | ‖v‖ < velU N M} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen_v.mem_nhds hu'] with v hv
      show perSum I.geom (fun q' : Phase => phiCut N M Φ q'.1 q'.2) ((relOf w).1, v) = Φ z v
      rw [perSum_eq I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hn
        (show ‖(relOf w).1 - n‖ < 1 / 2 by linarith)]
      exact phiCut_eq hN hM hzr.le hv.le
    have eF1 : gradient (fun x => F (x, u)) (relOf w).1 = gradient (fun x => Φ x u) z := by
      rw [gradient_eq_fa s1]
      exact gradient_sub_const (fun x => Φ x u) n (relOf w).1
    have eF2 : gradient (fun v => F ((relOf w).1, v)) u = gradient (fun v => Φ z v) u :=
      gradient_eq_fa s2
    have eL : Laplacian.laplacian (fun v => F ((relOf w).1, v)) u = Laplacian.laplacian (fun v => Φ z v) u :=
      (InnerProductSpace.laplacian_congr_nhds s2).eq_of_nhds
    rw [eF1, eF2, eL]
    -- the bound of the force term
    have hCK' := hCK
    simp only [hε] at hCK'
    have hforce : inner ℝ ((2 / (N : ℝ)) • I.K z) (gradient (fun v => Φ z v) u) ≤
        (-1) * (2 * I.c / N) / ‖z‖ ^ 3 * inner ℝ z (gradient (fun v => Φ z v) u)
          + 2 * CK * ‖gradient (fun v => Φ z v) u‖ := by
      have e : (2 / (N : ℝ)) • I.K z = ((-1) * (2 * I.c / N) / ‖z‖ ^ 3) • z +
          (2 / (N : ℝ)) • (I.K z - ((-1) * I.c / ‖z‖ ^ 3) • z) := by
        have h2 : (-1) * (2 * I.c / N) / ‖z‖ ^ 3 = 2 / (N : ℝ) * ((-1) * I.c / ‖z‖ ^ 3) := by ring
        rw [h2, mul_smul, ← smul_add, add_sub_cancel]
      rw [e, inner_add_left, real_inner_smul_left]
      refine add_le_add le_rfl ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2N : 2 / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      exact mul_le_mul h2N (hCK' z hz0 hz8) (norm_nonneg _) (by norm_num)
    have hp : pairOp (-1) (2 * I.c / N) I.σ Φ z u = inner ℝ u (gradient (fun x => Φ x u) z) +
        (-1) * (2 * I.c / N) / ‖z‖ ^ 3 * inner ℝ z (gradient (fun v => Φ z v) u)
          + 2 * I.σ * Laplacian.laplacian (fun v => Φ z v) u := rfl
    have hreal : inner ℝ u (gradient (fun x => Φ x u) z) + inner ℝ ((2 / (N : ℝ)) • I.K z)
        (gradient (fun v => Φ z v) u) + 2 * I.σ * Laplacian.laplacian (fun v => Φ z v) u ≤
        pairOp (-1) (2 * I.c / N) I.σ Φ z u + 2 * CK * ‖gradient (fun v => Φ z v) u‖ := by
      rw [hp]
      linarith [hforce]
    have hmem : (z, u) ∈ relS N M := ⟨hzr, hu'⟩
    have hop : opMaj I N M Φ (z, u) = ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ Φ z u) := by
      rw [opMaj_eq_relS hN hM I Φ, Set.indicator_of_mem hmem]
    have hg : gradMaj N M Φ (z, u) = ENNReal.ofReal ‖gradient (fun v => Φ z v) u‖ := by
      rw [gradMaj_eq_relS hN hM Φ, Set.indicator_of_mem hmem]
    calc ENNReal.ofReal (inner ℝ u (gradient (fun x => Φ x u) z) + inner ℝ ((2 / (N : ℝ)) • I.K z)
          (gradient (fun v => Φ z v) u) + 2 * I.σ * Laplacian.laplacian (fun v => Φ z v) u)
        ≤ ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ Φ z u + 2 * CK * ‖gradient (fun v => Φ z v) u‖) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ Φ z u) + ENNReal.ofReal (2 * CK * ‖gradient (fun v => Φ z v) u‖) :=
          ENNReal.ofReal_add_le
      _ = opMaj I N M Φ (z, u) + ENNReal.ofReal (2 * CK) * gradMaj N M Φ (z, u) := by
          rw [hop, hg, ← ENNReal.ofReal_mul (by linarith), mul_assoc]
      _ ≤ perSum I.geom (opMaj I N M Φ) (relOf w) + ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj N M Φ) (relOf w) :=
          add_le_add (term_le_perSum_fa I.geom _ hn _) (by gcongr; exact term_le_perSum_fa I.geom _ hn _)
  · -- far from the origin everything vanishes
    have s1 : (fun x => F (x, (relOf w).2)) =ᶠ[nhds (relOf w).1] fun _ => (0 : ℝ) := by
      have ho : IsOpen {x : Pos | 1 / 8 < Metric.infDist x I.geom.periods} :=
        isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
      filter_upwards [ho.mem_nhds h1] with x hx'
      exact perSum_eq_zero I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hx'
    have s2 : (fun v => F ((relOf w).1, v)) = fun _ => (0 : ℝ) :=
      funext fun v => perSum_eq_zero I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs h1
    rw [gradient_eq_fa s1, s2, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [gradient]

/-- The norm of a gradient is the norm of the derivative. -/
theorem norm_gradient_fa (f : Pos → ℝ) (x : Pos) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

/-- The gradient of a reflected function is bounded by the gradient of the function. -/
theorem norm_gradient_refl_fa (f : Pos → ℝ) (hf : Differentiable ℝ f) (c x : Pos) :
    ‖gradient (fun v => f (c - v)) x‖ ≤ ‖gradient f (c - x)‖ := by
  have hcomp : HasFDerivAt (fun v : Pos => c - v) (-ContinuousLinearMap.id ℝ Pos) x :=
    (hasFDerivAt_id x).const_sub c
  have hF : HasFDerivAt (fun v => f (c - v)) ((fderiv ℝ f (c - x)).comp (-ContinuousLinearMap.id ℝ Pos)) x :=
    (hf (c - x)).hasFDerivAt.comp x hcomp
  rw [norm_gradient_fa, norm_gradient_fa, hF.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [norm_neg]
  exact ContinuousLinearMap.norm_id_le

/-- The velocity gradient of the cut function on `relS` is the one of the angular function, as a majorant. -/
theorem gradMaj_eq_cut_fa {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) (Φ : Pos → Pos → ℝ) (z u : Pos)
    (hz : rStar N < ‖z‖) (hu : ‖u‖ < velU N M) :
    ENNReal.ofReal ‖gradient (fun v' => phiCut N M Φ z v') u‖ = gradMaj N M Φ (z, u) := by
  have hmem : (z, u) ∈ relS N M := ⟨hz, hu⟩
  have hG : gradient (fun v' => phiCut N M Φ z v') u = gradient (fun u' => Φ z u') u :=
    gradU_eq_relS (q := (z, u)) hN hM Φ hmem
  have hind : gradMaj N M Φ (z, u) = ENNReal.ofReal ‖gradient (fun u' => Φ z u') u‖ := by
    rw [gradMaj_eq_relS hN hM Φ]
    exact Set.indicator_of_mem hmem _
  exact (congrArg ENNReal.ofReal (congrArg norm hG)).trans hind.symm

/-- Velocity gradient in the first particle: the pair function is a shifted cut function near the origin. -/
theorem grad_i0_fa {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ)
    (w : Fin 2 → Phase) {n : Pos} (hn : n ∈ I.geom.periods)
    (hzr : rStar N < ‖(relOf w).1 - n‖) (hz8 : ‖(relOf w).1 - n‖ ≤ 1 / 8) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) :
    ENNReal.ofReal ‖gradient (fun v => psiPair I N M Φ (Function.update w 0 ((w 0).1, v))) (w 0).2‖ ≤
      perSum I.geom (gradMaj N M Φ) (relOf w) := by
  have hs : ∀ z u : Pos, 1 / 8 < ‖z‖ → (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (z, u) = 0 :=
    fun z u hz => phiCut_supp h z u hz
  have hrel : ∀ v, relOf (Function.update w 0 ((w 0).1, v)) = ((relOf w).1, v - (w 1).2) := by
    intro v
    simp [relOf]
  have hfun : (fun v => psiPair I N M Φ (Function.update w 0 ((w 0).1, v))) =
      fun v => phiCut N M Φ ((relOf w).1 - n) (v - (w 1).2) := by
    funext v
    show perSum I.geom (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (relOf (Function.update w 0 ((w 0).1, v))) = _
    rw [hrel v, perSum_eq I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hn
      (show ‖(relOf w).1 - n‖ < 1 / 2 by linarith)]
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => phiCut N M Φ q.1 q.2) := phiCut_contDiff hN hM h
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => ((relOf w).1 - n, v')) :=
    contDiff_const.prodMk contDiff_id
  have hfd : Differentiable ℝ (fun v' : Pos => phiCut N M Φ ((relOf w).1 - n) v') :=
    (hC.comp hD).differentiable (by simp)
  rw [hfun, gradient_sub_const (fun v' => phiCut N M Φ ((relOf w).1 - n) v') (w 1).2 (w 0).2]
  refine (le_of_eq ?_).trans (term_le_perSum_fa I.geom (gradMaj N M Φ) hn (relOf w))
  exact gradMaj_eq_cut_fa hN hM Φ ((relOf w).1 - n) (relOf w).2 hzr hu

/-- Velocity gradient in the second particle (the reflected variable). -/
theorem grad_i1_fa {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ)
    (w : Fin 2 → Phase) {n : Pos} (hn : n ∈ I.geom.periods)
    (hzr : rStar N < ‖(relOf w).1 - n‖) (hz8 : ‖(relOf w).1 - n‖ ≤ 1 / 8) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) :
    ENNReal.ofReal ‖gradient (fun v => psiPair I N M Φ (Function.update w 1 ((w 1).1, v))) (w 1).2‖ ≤
      perSum I.geom (gradMaj N M Φ) (relOf w) := by
  have hs : ∀ z u : Pos, 1 / 8 < ‖z‖ → (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (z, u) = 0 :=
    fun z u hz => phiCut_supp h z u hz
  have hrel : ∀ v, relOf (Function.update w 1 ((w 1).1, v)) = ((relOf w).1, (w 0).2 - v) := by
    intro v
    simp [relOf]
  have hfun : (fun v => psiPair I N M Φ (Function.update w 1 ((w 1).1, v))) =
      fun v => phiCut N M Φ ((relOf w).1 - n) ((w 0).2 - v) := by
    funext v
    show perSum I.geom (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (relOf (Function.update w 1 ((w 1).1, v))) = _
    rw [hrel v, perSum_eq I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hn
      (show ‖(relOf w).1 - n‖ < 1 / 2 by linarith)]
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => phiCut N M Φ q.1 q.2) := phiCut_contDiff hN hM h
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun v' : Pos => ((relOf w).1 - n, v')) :=
    contDiff_const.prodMk contDiff_id
  have hfd : Differentiable ℝ (fun v' : Pos => phiCut N M Φ ((relOf w).1 - n) v') :=
    (hC.comp hD).differentiable (by simp)
  rw [hfun]
  refine (ENNReal.ofReal_le_ofReal (norm_gradient_refl_fa _ hfd (w 0).2 (w 1).2)).trans ?_
  refine (le_of_eq ?_).trans (term_le_perSum_fa I.geom (gradMaj N M Φ) hn (relOf w))
  exact gradMaj_eq_cut_fa hN hM Φ ((relOf w).1 - n) (relOf w).2 hzr hu

/-- The velocity gradients of the test function, on the visited region. -/
theorem grad_pointwise {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase)
    (hr : rStar N < rd I.geom (w 0).1 (w 1).1) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) (i : Fin 2) :
    ENNReal.ofReal ‖gradient (fun v => psiPair I N M Φ (Function.update w i ((w i).1, v))) (w i).2‖ ≤
      perSum I.geom (gradMaj N M Φ) (relOf w) := by
  have hs : ∀ z u : Pos, 1 / 8 < ‖z‖ → (fun q' : Phase => phiCut N M Φ q'.1 q'.2) (z, u) = 0 :=
    fun z u hz => phiCut_supp h z u hz
  obtain ⟨n, hn, hd⟩ := nearest_period_fa I.geom (relOf w).1
  have hrd : rd I.geom (w 0).1 (w 1).1 = ‖(relOf w).1 - n‖ := hd
  rcases le_or_gt (Metric.infDist (relOf w).1 I.geom.periods) (1 / 8) with h1 | h1
  · have hzr : rStar N < ‖(relOf w).1 - n‖ := by rw [← hrd]; exact hr
    have hz8 : ‖(relOf w).1 - n‖ ≤ 1 / 8 := by rw [← hd]; exact h1
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact grad_i0_fa hN hM h w hn hzr hz8 hu
    · exact grad_i1_fa hN hM h w hn hzr hz8 hu
  · have hfst : ∀ v, (relOf (Function.update w i ((w i).1, v))).1 = (relOf w).1 := by
      intro v
      fin_cases i <;> simp [relOf]
    have hfun0 : (fun v => psiPair I N M Φ (Function.update w i ((w i).1, v))) = fun _ => (0 : ℝ) := by
      funext v
      have hz : 1 / 8 < Metric.infDist (relOf (Function.update w i ((w i).1, v))).1 I.geom.periods := by
        rw [hfst v]; exact h1
      exact perSum_eq_zero I.geom (h := fun q' : Phase => phiCut N M Φ q'.1 q'.2) hs hz
    rw [hfun0]
    simp [gradient]




end VPFPChaos.Stops

end
