module

public import ChaosF.Section3.Proofs.WsJump2

/-! # Part F, `sel:signed`: the interpolated kernel is an `AC` kernel (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ}

theorem ws_ramp_disj {T : ℝ} {J : Finset ℝ} {δ : ℝ} (hsm : ws_small T J δ) {τ τ' t : ℝ}
    (hτ : τ ∈ J) (hτ' : τ' ∈ J) (hne : τ ≠ τ') (h : t ∈ Set.Ico τ (τ + δ) ∧ t ∈ Set.Ico τ' (τ' + δ)) :
    False := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [h.1.2, h.2.1, hsm τ hτ, ws_gapR_le (T := T) (J := J) hτ' hlt]
  · linarith [h.1.1, h.2.2, hsm τ' hτ', ws_gapR_le (T := T) (J := J) hτ hlt]

theorem ws_RS_ramp {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ}
    (hsm : ws_small p.T J δ) (j : Fin n) {τ t : ℝ} (hτ : τ ∈ J) (ht : t ∈ Set.Ico τ (τ + δ)) :
    ws_RS p.T J K δ j t = AffineMap.lineMap (ws_Lft p.T J K j τ) (ws_Rgt p.T J K j τ δ) ((t - τ) / δ) := by
  unfold ws_RS
  rw [Finset.sum_eq_single τ, Set.indicator_of_mem ht]
  · abel
  · intro τ' hτ' hne
    apply Set.indicator_of_notMem
    intro ht'
    exact ws_ramp_disj hsm hτ hτ' (Ne.symm hne) ⟨ht, ht'⟩
  · intro h'
    exact absurd hτ h'

theorem ws_RS_off {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ} (j : Fin n) {t : ℝ}
    (h : ∀ τ ∈ J, t ∉ Set.Ico τ (τ + δ)) :
    ws_RS p.T J K δ j t = K (ws_gapL p.T J t) (ws_gapR p.T J t) j t := by
  unfold ws_RS
  rw [Finset.sum_eq_zero (fun τ hτ => Set.indicator_of_notMem (h τ hτ) _), add_zero]

theorem ws_RS_symm [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ) (hT : 0 < p.T)
    (hsm : ws_small p.T J δ) (j : Fin n) :
    ∀ t ∈ Icc 0 p.T, ∀ x y : Pos, inner ℝ (ws_RS p.T J K δ j t x) y = inner ℝ x (ws_RS p.T J K δ j t y) := by
  intro t ht x y
  have hJ : ∀ τ ∈ J, τ ∈ Set.Ioo 0 p.T := hPK.jumps
  by_cases h : ∃ τ ∈ J, t ∈ Set.Ico τ (τ + δ)
  · obtain ⟨τ, hτ, htτ⟩ := h
    have hτ' := hJ τ hτ
    obtain ⟨-, hL0, hLt, hLlt, hLd, -, hRt, hRT, hRgt, hRd⟩ :=
      ws_gap_props hJ ⟨hτ'.1.le, hτ'.2.le⟩
    have hLs : ∀ u v : Pos, inner ℝ (ws_Lft p.T J K j τ u) v = inner ℝ u (ws_Lft p.T J K j τ v) :=
      ws_piece_symm hPK hK hL0 (hLlt hτ'.1) hτ'.2.le hLd j τ ⟨hLt, le_rfl⟩
    have hRs : ∀ u v : Pos, inner ℝ (ws_Rgt p.T J K j τ δ u) v = inner ℝ u (ws_Rgt p.T J K j τ δ v) :=
      ws_piece_symm hPK hK hτ'.1.le (hRgt hτ'.2) hRT hRd j (τ + δ) ⟨by linarith, (hsm τ hτ).le⟩
    rw [ws_RS_ramp hsm j hτ htτ, AffineMap.lineMap_apply_module]
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hLs, hRs] <;> ring
  · push_neg at h
    rw [ws_RS_off j h]
    have htJ : t ∉ J := fun hJt => h t hJt ⟨le_rfl, by linarith [hδ]⟩
    obtain ⟨-, hL0, hLt, hLlt, hLd, -, hRt, hRT, hRgt, hRd⟩ := ws_gap_props hJ ht
    have hdis : Disjoint (Set.Ioo (ws_gapL p.T J t) (ws_gapR p.T J t)) (J : Set ℝ) := by
      rw [Set.disjoint_left]
      intro s hs hsJ
      rcases lt_trichotomy s t with hst | hst | hst
      · exact Set.disjoint_left.mp hLd ⟨hs.1, hst⟩ hsJ
      · exact htJ (hst ▸ Finset.mem_coe.mp hsJ)
      · exact Set.disjoint_left.mp hRd ⟨hst, hs.2⟩ hsJ
    have hlt : ws_gapL p.T J t < ws_gapR p.T J t := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · linarith [hRgt (by linarith)]
      · linarith [hLlt h0]
    exact ws_piece_symm hPK hK hL0 hlt hRT hdis j t ⟨hLt, hRt⟩ x y

theorem ws_RS_bound [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ) (hT : 0 < p.T)
    (hsm : ws_small p.T J δ) (j : Fin n) :
    ∀ t ∈ Icc 0 p.T, ‖ws_RS p.T J K δ j t‖ ≤ Cs := by
  intro t ht
  have hJ : ∀ τ ∈ J, τ ∈ Set.Ioo 0 p.T := hPK.jumps
  by_cases h : ∃ τ ∈ J, t ∈ Set.Ico τ (τ + δ)
  · obtain ⟨τ, hτ, htτ⟩ := h
    have hτ' := hJ τ hτ
    obtain ⟨-, hL0, hLt, hLlt, hLd, -, hRt, hRT, hRgt, hRd⟩ :=
      ws_gap_props hJ ⟨hτ'.1.le, hτ'.2.le⟩
    have hLb : ‖ws_Lft p.T J K j τ‖ ≤ Cs :=
      ws_piece_bound hPK hK hL0 (hLlt hτ'.1) hτ'.2.le hLd j τ ⟨hLt, le_rfl⟩
    have hRb : ‖ws_Rgt p.T J K j τ δ‖ ≤ Cs :=
      ws_piece_bound hPK hK hτ'.1.le (hRgt hτ'.2) hRT hRd j (τ + δ)
        ⟨by linarith, (hsm τ hτ).le⟩
    rw [ws_RS_ramp hsm j hτ htτ, AffineMap.lineMap_apply_module]
    have hc0 : 0 ≤ (t - τ) / δ := div_nonneg (by linarith [htτ.1]) hδ.le
    have hc1 : (t - τ) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [htτ.2])
    calc ‖(1 - (t - τ) / δ) • ws_Lft p.T J K j τ + ((t - τ) / δ) • ws_Rgt p.T J K j τ δ‖
        ≤ ‖(1 - (t - τ) / δ) • ws_Lft p.T J K j τ‖ + ‖((t - τ) / δ) • ws_Rgt p.T J K j τ δ‖ :=
          norm_add_le _ _
      _ = (1 - (t - τ) / δ) * ‖ws_Lft p.T J K j τ‖ + ((t - τ) / δ) * ‖ws_Rgt p.T J K j τ δ‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hc0]
      _ ≤ (1 - (t - τ) / δ) * Cs + ((t - τ) / δ) * Cs := by
          have h1 : 0 ≤ 1 - (t - τ) / δ := by linarith
          gcongr
      _ = Cs := by ring
  · push_neg at h
    rw [ws_RS_off j h]
    have htJ : t ∉ J := fun hJt => h t hJt ⟨le_rfl, by linarith [hδ]⟩
    obtain ⟨-, hL0, hLt, hLlt, hLd, -, hRt, hRT, hRgt, hRd⟩ := ws_gap_props hJ ht
    have hdis : Disjoint (Set.Ioo (ws_gapL p.T J t) (ws_gapR p.T J t)) (J : Set ℝ) := by
      rw [Set.disjoint_left]
      intro s hs hsJ
      rcases lt_trichotomy s t with hst | hst | hst
      · exact Set.disjoint_left.mp hLd ⟨hs.1, hst⟩ hsJ
      · exact htJ (hst ▸ Finset.mem_coe.mp hsJ)
      · exact Set.disjoint_left.mp hRd ⟨hst, hs.2⟩ hsJ
    have hlt : ws_gapL p.T J t < ws_gapR p.T J t := by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · linarith [hRgt (by linarith)]
      · linarith [hLlt h0]
    exact ws_piece_bound hPK hK hL0 hlt hRT hdis j t ⟨hLt, hRt⟩

/-- The nodes below a point are below the left gap end. -/
theorem ws_le_gapL' {T : ℝ} {J : Finset ℝ} {t u : ℝ} (hu : u ∈ ws_nodes T J) (hut : u < t) :
    u ≤ ws_gapL T J t := by
  unfold ws_gapL
  refine le_csSup ?_ (Or.inl ⟨Finset.mem_coe.mpr hu, hut⟩)
  exact (((Finset.finite_toSet _).inter_of_left _).union (Set.finite_singleton 0)).bddAbove

/-- The nodes above a point are above the right gap end. -/
theorem ws_gapR_le' {T : ℝ} {J : Finset ℝ} {t u : ℝ} (hu : u ∈ ws_nodes T J) (htu : t < u) :
    ws_gapR T J t ≤ u := by
  unfold ws_gapR
  refine csInf_le ?_ (Or.inl ⟨Finset.mem_coe.mpr hu, htu⟩)
  exact (((Finset.finite_toSet _).inter_of_left _).union (Set.finite_singleton T)).bddBelow

/-- The derivative of the affine ramp. -/
theorem ws_hasDeriv_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L R : E} {τ δ t : ℝ}
    (hδ : δ ≠ 0) :
    HasDerivAt (fun s : ℝ => AffineMap.lineMap L R ((s - τ) / δ)) (δ⁻¹ • (R - L)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s - τ) / δ) δ⁻¹ t := by
    have := ((hasDerivAt_id t).sub_const τ).div_const δ
    simpa [one_div] using this
  have h2 : ∀ c : ℝ, HasDerivAt (fun c : ℝ => AffineMap.lineMap L R c) (R - L) c := by
    intro c
    have hf : HasDerivAt (fun c : ℝ => (1 - c) • L + c • R) ((-1 : ℝ) • L + (1 : ℝ) • R) c :=
      (((hasDerivAt_id c).const_sub 1).smul_const L).add ((hasDerivAt_id c).smul_const R)
    have hfun : (fun c : ℝ => AffineMap.lineMap L R c) = fun c : ℝ => (1 - c) • L + c • R := by
      funext c
      exact AffineMap.lineMap_apply_module L R c
    rw [hfun]
    exact hf.congr_deriv (by module)
  have h3 := (h2 ((t - τ) / δ)).scomp t h1
  exact h3.congr_deriv (by module)

theorem ws_Rd_at_ramp {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ}
    {δ : ℝ} (hsm : ws_small p.T J δ) {τ t : ℝ} (hτ : τ ∈ J) (ht : t ∈ Set.Ioo τ (τ + δ)) (j : Fin n) :
    ws_Rd p.T J K Q δ j t = ‖ws_Rgt p.T J K j τ δ - ws_Lft p.T J K j τ‖ / δ := by
  unfold ws_Rd
  rw [Finset.sum_eq_single τ]
  · simp only [Set.indicator_of_mem ht]
    ring
  · intro τ' hτ' hne
    exact Set.indicator_of_notMem (s := Set.Ioo τ' (τ' + δ)) (fun ht' => ws_ramp_disj hsm hτ' hτ hne
      ⟨Set.Ioo_subset_Ico_self ht', Set.Ioo_subset_Ico_self ht⟩) _
  · intro h
    exact absurd hτ h

theorem ws_RS'_at_ramp {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op}
    {K' : ℝ → ℝ → Fin n → ℝ → ws_Op} {δ : ℝ} (hsm : ws_small p.T J δ) {τ t : ℝ} (hτ : τ ∈ J)
    (ht : t ∈ Set.Ioo τ (τ + δ)) (j : Fin n) :
    ws_RS' p.T J K K' δ j t = δ⁻¹ • (ws_Rgt p.T J K j τ δ - ws_Lft p.T J K j τ) := by
  unfold ws_RS'
  rw [Finset.sum_eq_single τ]
  · simp only [Set.indicator_of_mem (Set.Ioo_subset_Ico_self ht)]
    abel
  · intro τ' hτ' hne
    exact Set.indicator_of_notMem (s := Set.Ico τ' (τ' + δ)) (fun ht' => ws_ramp_disj hsm hτ' hτ hne
      ⟨ht', Set.Ioo_subset_Ico_self ht⟩) _
  · intro h
    exact absurd hτ h

/-- At a point of the interior of a ramp the kernel is affine: the derivative bound holds. -/
theorem ws_RS_pt_ramp [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ)
    (hsm : ws_small p.T J δ) (j : Fin n) {τ t : ℝ} (hτ : τ ∈ J) (ht : t ∈ Set.Ioo τ (τ + δ)) :
    HasDerivAt (ws_RS p.T J K δ j) (ws_RS' p.T J K K' δ j t) t ∧
      ‖ws_RS' p.T J K K' δ j t‖ ≤ ws_Rd p.T J K Q δ j t + Cs * ‖dimAccel p a t j‖ := by
  have hRSeq : ws_RS p.T J K δ j =ᶠ[𝓝 t] fun s : ℝ =>
      AffineMap.lineMap (ws_Lft p.T J K j τ) (ws_Rgt p.T J K j τ δ) ((s - τ) / δ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ws_RS_ramp hsm j hτ (Set.Ioo_subset_Ico_self hs)
  have hDRS := (ws_hasDeriv_lineMap (L := ws_Lft p.T J K j τ) (R := ws_Rgt p.T J K j τ δ)
    (τ := τ) (t := t) hδ.ne').congr_of_eventuallyEq hRSeq
  rw [ws_RS'_at_ramp hsm hτ ht j, ws_Rd_at_ramp hsm hτ ht j]
  refine ⟨hDRS, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]
  have : 0 ≤ Cs * ‖dimAccel p a t j‖ := mul_nonneg (hPK.nonneg) (norm_nonneg _)
  linarith

/-- Off the ramps and off the nodes, the kernel is a single `C¹` piece near the point. -/
theorem ws_RS_pt_off [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (j : Fin n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 p.T) (htn : t ∉ ws_nodes p.T J) (hoff : ∀ τ ∈ J, t ∉ Set.Icc τ (τ + δ)) :
    HasDerivAt (ws_RS p.T J K δ j) (ws_RS' p.T J K K' δ j t) t ∧
      ‖ws_RS' p.T J K K' δ j t‖ ≤ ws_Rd p.T J K Q δ j t + Cs * ‖dimAccel p a t j‖ := by
  have hJ := hPK.jumps
  have htI : t ∈ Icc 0 p.T := ⟨ht.1.le, ht.2.le⟩
  have hJt : t ∉ J := fun h => htn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  obtain ⟨hLn, hL0, hLt, hLlt, hLd, hRn, hRt, hRT, hRgt, hRd⟩ := ws_gap_props hJ htI
  have hxt : ws_gapL p.T J t < t := hLlt ht.1
  have hty : t < ws_gapR p.T J t := hRgt ht.2
  have hnt : ∀ u ∈ ws_nodes p.T J, u ∉ Set.Ioo (ws_gapL p.T J t) (ws_gapR p.T J t) := by
    intro u hu hu2
    rcases lt_trichotomy u t with h | h | h
    · linarith [ws_le_gapL' hu h, hu2.1]
    · exact htn (h ▸ hu)
    · linarith [ws_gapR_le' hu h, hu2.2]
  have hgapEq : ∀ s ∈ Set.Ioo (ws_gapL p.T J t) (ws_gapR p.T J t),
      ws_gapL p.T J s = ws_gapL p.T J t ∧ ws_gapR p.T J s = ws_gapR p.T J t :=
    fun s hs => ws_gap_eq hLn hRn hL0 hRT (hxt.trans hty) hnt hs
  have hfree : ∀ᶠ s in 𝓝 t, ∀ τ ∈ J, s ∉ Set.Icc τ (τ + δ) := by
    rw [Filter.eventually_all_finset]
    intro τ hτ
    exact isClosed_Icc.isOpen_compl.mem_nhds (hoff τ hτ)
  have hloc : ws_RS p.T J K δ j =ᶠ[𝓝 t] fun s =>
      K (ws_gapL p.T J t) (ws_gapR p.T J t) j s := by
    filter_upwards [hfree, Ioo_mem_nhds hxt hty] with s hs hsI
    rw [ws_RS_off (p := p) j (fun τ hτ h => hs τ hτ (Set.Ico_subset_Icc_self h)),
      (hgapEq s hsI).1, (hgapEq s hsI).2]
  have hdis : Disjoint (Set.Ioo (ws_gapL p.T J t) (ws_gapR p.T J t)) (J : Set ℝ) := by
    rw [Set.disjoint_left]
    intro s hs hsJ
    rcases lt_trichotomy s t with h | h | h
    · exact Set.disjoint_left.mp hLd ⟨hs.1, h⟩ hsJ
    · exact htn (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hsJ)))
    · exact Set.disjoint_left.mp hRd ⟨h, hs.2⟩ hsJ
  obtain ⟨hder, -, heq⟩ := hK (ws_gapL p.T J t) (ws_gapR p.T J t) hL0 (hxt.trans hty) hRT hdis j
  have hD : HasDerivAt (K (ws_gapL p.T J t) (ws_gapR p.T J t) j)
      (K' (ws_gapL p.T J t) (ws_gapR p.T J t) j t) t :=
    (hder t ⟨hLt, hRt⟩).hasDerivAt (Icc_mem_nhds hxt hty)
  have hDRS := hD.congr_of_eventuallyEq hloc
  have hDM : HasDerivAt (M j) (K' (ws_gapL p.T J t) (ws_gapR p.T J t) j t) t :=
    hD.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hxt hty) (fun s hs => (heq hs).symm))
  have hMd := hPK.deriv j t ht hJt
  have hu : K' (ws_gapL p.T J t) (ws_gapR p.T J t) j t = M' j t := hDM.unique hMd.1
  have hRS'eq : ws_RS' p.T J K K' δ j t = K' (ws_gapL p.T J t) (ws_gapR p.T J t) j t := by
    unfold ws_RS'
    rw [Finset.sum_eq_zero (fun τ hτ => Set.indicator_of_notMem (s := Set.Ico τ (τ + δ))
      (fun h => hoff τ hτ ⟨h.1, h.2.le⟩) _), add_zero]
  have hRd0 : ws_Rd p.T J K Q δ j t = Q j t := by
    unfold ws_Rd
    rw [Finset.sum_eq_zero (fun τ hτ => Set.indicator_of_notMem (s := Set.Ioo τ (τ + δ))
      (fun h => hoff τ hτ ⟨h.1.le, h.2.le⟩) _), add_zero]
  refine ⟨by rw [hRS'eq]; exact hDRS, ?_⟩
  rw [hRS'eq, hRd0, hu]
  exact hMd.2

theorem ws_RS_deriv [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ) (hT : 0 < p.T)
    (hsm : ws_small p.T J δ) (j : Fin n) :
    ∀ᵐ t, t ∈ Ioo 0 p.T → HasDerivAt (ws_RS p.T J K δ j) (ws_RS' p.T J K K' δ j t) t ∧
      ‖ws_RS' p.T J K K' δ j t‖ ≤ ws_Rd p.T J K Q δ j t + Cs * ‖dimAccel p a t j‖ := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∉ ((ws_nodes p.T J ∪ J.image (fun τ => τ + δ) : Finset ℝ) : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not, Set.setOf_mem_eq]
    exact (Finset.finite_toSet _).measure_zero _
  filter_upwards [hae] with t ht htI
  have htn : t ∉ ws_nodes p.T J := fun h => ht (Finset.mem_union_left _ (Finset.mem_coe.mpr h))
  by_cases hr : ∃ τ ∈ J, t ∈ Ioo τ (τ + δ)
  · obtain ⟨τ, hτ, hτt⟩ := hr
    exact ws_RS_pt_ramp hPK hK hδ hsm j hτ hτt
  · push_neg at hr
    refine ws_RS_pt_off hPK hK j htI htn ?_
    intro τ hτ ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact htn (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hτ))
    rcases eq_or_lt_of_le h2 with h' | h'
    · exact ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ, hτ, h'.symm⟩ |> fun x => Finset.mem_coe.mpr x))
    · exact hr τ hτ ⟨h, h'⟩

theorem ws_Rd_nonneg [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ)
    (hsm : ws_small p.T J δ) (j : Fin n) (t : ℝ) : 0 ≤ ws_Rd p.T J K Q δ j t := by
  have hQ := hPK.Q0 j t
  unfold ws_Rd
  by_cases h : ∃ τ ∈ J, t ∈ Set.Ioo τ (τ + δ)
  · obtain ⟨τ, hτ, ht⟩ := h
    rw [Finset.sum_eq_single τ]
    · rw [Set.indicator_of_mem ht]
      have h0 : 0 ≤ ‖ws_Rgt p.T J K j τ δ - ws_Lft p.T J K j τ‖ / δ :=
        div_nonneg (norm_nonneg _) hδ.le
      linarith
    · intro τ' hτ' hne
      apply Set.indicator_of_notMem
      intro ht'
      exact ws_ramp_disj hsm hτ hτ' (Ne.symm hne) ⟨Set.Ioo_subset_Ico_self ht, Set.Ioo_subset_Ico_self ht'⟩
    · intro h'
      exact absurd hτ h'
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · linarith
    · intro τ hτ
      exact Set.indicator_of_notMem (fun ht => h τ hτ ht) _

theorem ws_Rd_integrable [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ)
    (hsm : ws_small p.T J δ) (j : Fin n) : IntegrableOn (ws_Rd p.T J K Q δ j) (Icc 0 p.T) := by
  unfold ws_Rd
  refine (hPK.Qint j).add (integrable_finsetSum _ (fun τ _ => ?_))
  have h1 : IntegrableOn (fun s => ‖ws_Rgt p.T J K j τ δ - ws_Lft p.T J K j τ‖ / δ - Q j s)
      (Icc 0 p.T) := (continuousOn_const.integrableOn_Icc).sub (hPK.Qint j)
  exact h1.indicator measurableSet_Ioo

end ChaosF.Proofs
