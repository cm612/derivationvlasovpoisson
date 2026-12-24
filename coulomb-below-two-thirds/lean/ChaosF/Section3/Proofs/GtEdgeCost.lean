module

public import ChaosF.Section3.Proofs.GtEdge

/-! # Edge costs of the groups (`GtEdgeCost`)

The one-mark costs of the relations `Linked`, `D_c`, `D_m`, `D_s` of the groups (File 6 and the
chains of `GtEdge`): the Meet bound of `meet_probability` summed over the levels, and the cover of
`gl_cover` with the box bound `sp_box` for `Linked`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

/-! ### Costs of the edges through the Meet bound -/

/-- The edge relation `D_c`: Meet at the connecting scales. -/
def gt_RC (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) : Set (Phase × Phase) :=
  {p | Meet φ N t₀ (sc ebs N) (sc eU N) p.1 p.2}

/-- The edge relation `D_m`: Meet at some medium level. -/
def gt_RDm (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) : Set (Phase × Phase) :=
  {p | ∃ g, IsLevel N g ∧ Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2}

/-- The edge relation `D_s`: Meet at some secondary level. -/
def gt_RDs (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) : Set (Phase × Phase) :=
  {p | ∃ g, IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar ∧ Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) p.1 p.2}

/-- The one-mark cost of a Meet relation, with the exponent of `H r² V⁴`. -/
lemma gt_meet_cost (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ a b : ℝ, sc a N ≤ sc b N * sc eH N → sc b N ≤ 1 → ∀ z' : Phase,
        markLaw f t₀ {w | Meet φ N t₀ (sc a N) (sc b N) w z'} ≤ ENNReal.ofReal (C * sc (eH + 2 * a + 4 * b) N) := by
  obtain ⟨C, hC, N₀, hm⟩ := ChaosF.Proofs.meet_probability_proof T pad Cf cf
  refine ⟨C, hC, N₀, fun f hf φ hφ N hN hN2 t₀ ht a b hab hb z' => ?_⟩
  have h1 : 1 ≤ N := by omega
  have hpos : 0 < sc a N := gt_sc_pos a N h1
  have hbound := hm f hf φ hφ N hN t₀ ht (sc a N) (sc b N) hpos hb hab z'
  refine le_trans hbound (ENNReal.ofReal_le_ofReal ?_)
  have e1 : (sc a N) ^ 2 = sc (2 * a) N := by rw [gt_sc_nat_mul]; norm_num
  have e2 : (sc b N) ^ 4 = sc (4 * b) N := by rw [gt_sc_nat_mul]; norm_num
  rw [gt_sc_add (eH + 2 * a) (4 * b) N h1, gt_sc_add eH (2 * a) N h1, e1, e2]
  exact le_of_eq (by ring)

lemma gt_E_le (g g' : ℝ) (h : g ≤ g') : eH + 2 * eB g' + 4 * (eU - g' * eP) ≤
    eH + 2 * eB g + 4 * (eU - g * eP) := by
  unfold eB
  nlinarith [mul_nonneg (sub_nonneg.2 h) gt_eP_pos.le]

/-- The bound `eB g + ...`: the Meet hypothesis of a level. -/
lemma gt_level_hyp (N : ℕ) (hN : 1 ≤ N) (g : ℝ) (h0 : 0 ≤ g) (hE : g ≤ EStar) :
    sc (eB g) N ≤ sc (eU - g * eP) N * sc eH N ∧ sc (eU - g * eP) N ≤ 1 := by
  constructor
  · rw [← gt_sc_add (eU - g * eP) eH N hN]
    apply gt_sc_le _ _ N hN
    unfold eB
    have := mul_le_mul_of_nonneg_right hE gt_eP_pos.le
    linarith [gt_level_num]
  · apply gt_sc_le_one _ N hN
    have := mul_nonneg h0 gt_eP_pos.le
    linarith [gt_eU_nonpos]

lemma gt_levelFin_card (N : ℕ) (hN : 2 ≤ N) :
    ((gt_levelFin N).card : ℝ) ≤ ((6 + EStar * eP) / Real.log 2) * logScale N := by
  have hA : (({0, cStar, lStar, aStar, EStar} : Finset ℝ)).card ≤ 5 := Finset.card_le_five
  have hB : ((Finset.range (⌊EStar * eP * Real.log N / Real.log 2⌋₊ + 1)).image
      (fun l : ℕ => (l : ℝ) * Real.log 2 / (eP * Real.log N))).card ≤ ⌊EStar * eP * Real.log N / Real.log 2⌋₊ + 1 := by
    refine le_trans Finset.card_image_le ?_
    simp
  have hU : (gt_levelFin N).card ≤ 5 + (⌊EStar * eP * Real.log N / Real.log 2⌋₊ + 1) :=
    le_trans (Finset.card_union_le _ _) (by omega)
  have hlogN := gt_log_N_pos N hN
  have hM0 : 0 ≤ EStar * eP * Real.log N / Real.log 2 :=
    div_nonneg (mul_nonneg (mul_nonneg gt_EStar_pos.le gt_eP_pos.le) hlogN.le) gt_log_two_pos.le
  have hfl := Nat.floor_le hM0
  have hcardR : ((gt_levelFin N).card : ℝ) ≤ 6 + EStar * eP * Real.log N / Real.log 2 := by
    have : ((gt_levelFin N).card : ℝ) ≤ (5 + (⌊EStar * eP * Real.log N / Real.log 2⌋₊ + 1) : ℕ) := by
      exact_mod_cast hU
    push_cast at this
    linarith
  have hL2 : Real.log 2 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_le_log (by norm_num)
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hLN : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le two_pos hN))
    push_cast; linarith [(by exact_mod_cast (le_refl N) : (N : ℝ) ≤ N)]
  have hEe : 0 ≤ EStar * eP := (mul_pos gt_EStar_pos gt_eP_pos).le
  have hmain : 6 + EStar * eP * Real.log N / Real.log 2 ≤ ((6 + EStar * eP) / Real.log 2) * logScale N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ gt_log_two_pos]
    have hdiv : EStar * eP * Real.log N / Real.log 2 * Real.log 2 = EStar * eP * Real.log N :=
      div_mul_cancel₀ _ gt_log_two_pos.ne'
    nlinarith [mul_le_mul_of_nonneg_left hLN hEe]
  linarith

/-- The cost of `D_c`. -/
lemma gt_RC_cost (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ z : Phase, markLaw f t₀ {y | (z, y) ∈ gt_RC φ N t₀} ≤ ENNReal.ofReal (C * sc (eH + 2 * ebs + 4 * eU) N) := by
  obtain ⟨C, hC, N₀, hm⟩ := gt_meet_cost T pad Cf cf
  refine ⟨C, hC, N₀, fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have h1 : 1 ≤ N := by omega
  have hset : {y | (z, y) ∈ gt_RC φ N t₀} = {w | Meet φ N t₀ (sc ebs N) (sc eU N) w z} := by
    ext y
    exact gt_meet_comm φ N t₀ _ _ z y
  rw [hset]
  have hab : sc ebs N ≤ sc eU N * sc eH N := by
    rw [← gt_sc_add eU eH N h1]
    exact gt_sc_le _ _ N h1 gt_ebs_le
  exact hm f hf φ hφ N hN hN2 t₀ ht ebs eU hab (gt_sc_le_one _ N h1 gt_eU_nonpos) z

/-- The total cost of the level sets: `card Λ` terms, each at most the bound of the base exponent. -/
lemma gt_level_total (C CL L X : ℝ) (card : ℕ) (hC : 0 < C) (hX : 0 ≤ X) (hcard : (card : ℝ) ≤ CL * L) :
    ENNReal.ofReal ((card : ℝ) * (C * X)) ≤ ENNReal.ofReal (C * CL * L * X) := by
  apply ENNReal.ofReal_le_ofReal
  have hCX : 0 ≤ C * X := mul_nonneg hC.le hX
  calc (card : ℝ) * (C * X) ≤ (CL * L) * (C * X) := mul_le_mul_of_nonneg_right hcard hCX
    _ = C * CL * L * X := by ring

lemma gt_CL_pos : 0 < (6 + EStar * eP) / Real.log 2 := by
  apply div_pos _ gt_log_two_pos
  have := mul_pos gt_EStar_pos gt_eP_pos
  linarith

/-- The cost of `D_m`: a union over the `O(log N)` medium levels. -/
lemma gt_RDm_cost (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ z : Phase, markLaw f t₀ {y | (z, y) ∈ gt_RDm φ N t₀} ≤
        ENNReal.ofReal (C * logScale N * sc (eH + 2 * eb + 4 * eU) N) := by
  obtain ⟨C, hC, N₀, hm⟩ := gt_meet_cost T pad Cf cf
  refine ⟨C * ((6 + EStar * eP) / Real.log 2), mul_pos hC gt_CL_pos, N₀,
    fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have h1 : 1 ≤ N := by omega
  have hsub : {y | (z, y) ∈ gt_RDm φ N t₀} ⊆
      ⋃ g ∈ gt_levelFin N, {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} := by
    intro y hy
    simp only [gt_RDm, Set.mem_setOf_eq] at hy
    obtain ⟨g, hg, hM⟩ := hy
    exact Set.mem_iUnion₂.2 ⟨g, gt_isLevel_mem N hN2 g hg, (gt_meet_comm φ N t₀ _ _ z y).1 hM⟩
  have hbound : ∀ g ∈ gt_levelFin N, markLaw f t₀
      {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} ≤
        ENNReal.ofReal (C * sc (eH + 2 * eB g + 4 * (eU - g * eP)) N) := by
    intro g hg
    obtain ⟨hg0, hgE⟩ := gt_levelFin_bounds N hN2 g hg
    obtain ⟨hab, hb⟩ := gt_level_hyp N h1 g hg0 hgE
    exact hm f hf φ hφ N hN hN2 t₀ ht (eB g) (eU - g * eP) hab hb z
  have hE0 : eH + 2 * eB 0 + 4 * (eU - 0 * eP) = eH + 2 * eb + 4 * eU := by unfold eB; ring
  have hcard := gt_levelFin_card N hN2
  calc markLaw f t₀ {y | (z, y) ∈ gt_RDm φ N t₀}
      ≤ markLaw f t₀ (⋃ g ∈ gt_levelFin N, {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z}) :=
        measure_mono hsub
    _ ≤ ∑ g ∈ gt_levelFin N, markLaw f t₀ {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _g ∈ gt_levelFin N, ENNReal.ofReal (C * sc (eH + 2 * eB 0 + 4 * (eU - 0 * eP)) N) := by
        apply Finset.sum_le_sum
        intro g hg
        obtain ⟨hg0, _⟩ := gt_levelFin_bounds N hN2 g hg
        refine le_trans (hbound g hg) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
        exact gt_sc_le _ _ N h1 (gt_E_le 0 g hg0)
    _ = ENNReal.ofReal (((gt_levelFin N).card : ℝ) * (C * sc (eH + 2 * eb + 4 * eU) N)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          hE0]
    _ ≤ ENNReal.ofReal (C * ((6 + EStar * eP) / Real.log 2) * logScale N * sc (eH + 2 * eb + 4 * eU) N) :=
        gt_level_total C _ _ _ _ hC (gt_sc_pos _ N h1).le hcard

/-- The cost of `D_s`: a union over the levels in `[l_*, a_*]`. -/
lemma gt_RDs_cost (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ z : Phase, markLaw f t₀ {y | (z, y) ∈ gt_RDs φ N t₀} ≤
        ENNReal.ofReal (C * logScale N * sc (eH + 2 * eB lStar + 4 * (eU - lStar * eP)) N) := by
  obtain ⟨C, hC, N₀, hm⟩ := gt_meet_cost T pad Cf cf
  refine ⟨C * ((6 + EStar * eP) / Real.log 2), mul_pos hC gt_CL_pos, N₀,
    fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have h1 : 1 ≤ N := by omega
  have hsub : {y | (z, y) ∈ gt_RDs φ N t₀} ⊆
      ⋃ g ∈ (gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar),
        {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} := by
    intro y hy
    simp only [gt_RDs, Set.mem_setOf_eq] at hy
    obtain ⟨g, hg, hl1, hl2, hM⟩ := hy
    exact Set.mem_iUnion₂.2 ⟨g, Finset.mem_filter.2 ⟨gt_isLevel_mem N hN2 g hg, hl1, hl2⟩,
      (gt_meet_comm φ N t₀ _ _ z y).1 hM⟩
  have hbound : ∀ g ∈ (gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar), markLaw f t₀
      {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} ≤
        ENNReal.ofReal (C * sc (eH + 2 * eB lStar + 4 * (eU - lStar * eP)) N) := by
    intro g hg
    obtain ⟨hgL, _⟩ := Finset.mem_filter.1 hg
    obtain ⟨hg0, hgE⟩ := gt_levelFin_bounds N hN2 g hgL
    obtain ⟨hab, hb⟩ := gt_level_hyp N h1 g hg0 hgE
    have hl := (Finset.mem_filter.1 hg).2.1
    refine le_trans (hm f hf φ hφ N hN hN2 t₀ ht (eB g) (eU - g * eP) hab hb z)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))
    exact gt_sc_le _ _ N h1 (gt_E_le lStar g hl)
  have hcard : (((gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar)).card : ℝ) ≤
      ((6 + EStar * eP) / Real.log 2) * logScale N :=
    le_trans (by exact_mod_cast Finset.card_filter_le _ _) (gt_levelFin_card N hN2)
  calc markLaw f t₀ {y | (z, y) ∈ gt_RDs φ N t₀}
      ≤ markLaw f t₀ (⋃ g ∈ (gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar),
          {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z}) := measure_mono hsub
    _ ≤ ∑ g ∈ (gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar),
          markLaw f t₀ {w | Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) w z} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _g ∈ (gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar),
          ENNReal.ofReal (C * sc (eH + 2 * eB lStar + 4 * (eU - lStar * eP)) N) :=
        Finset.sum_le_sum hbound
    _ = ENNReal.ofReal ((((gt_levelFin N).filter (fun g => lStar ≤ g ∧ g ≤ aStar)).card : ℝ) *
          (C * sc (eH + 2 * eB lStar + 4 * (eU - lStar * eP)) N)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (C * ((6 + EStar * eP) / Real.log 2) * logScale N *
          sc (eH + 2 * eB lStar + 4 * (eU - lStar * eP)) N) :=
        gt_level_total C _ _ _ _ hC (gt_sc_pos _ N h1).le hcard

/-- A box of the reference differences gives the two norm bounds. -/
lemma gt_box_norm (a b : Phase) (ρ1 ρ2 : ℝ) (h : a - b ∈ Metric.closedBall (0 : Pos) ρ1 ×ˢ Metric.closedBall (0 : Pos) ρ2) :
    ‖a.1 - b.1‖ ≤ ρ1 ∧ ‖a.2 - b.2‖ ≤ ρ2 := by
  obtain ⟨h1, h2⟩ := Set.mem_prod.1 h
  rw [Metric.mem_closedBall, dist_zero_right, Prod.fst_sub] at h1
  rw [Metric.mem_closedBall, dist_zero_right, Prod.snd_sub] at h2
  exact ⟨h1, h2⟩

/-- **The cost of a link.** The one-mark probability of `Linked`, through the finite cover of
`gl_cover` by boxes and the box bound `sp_box`. -/
lemma gt_linked_cost (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ z : Phase, markLaw f t₀ {y | (z, y) ∈ {p : Phase × Phase | Linked φ N t₀ p.1 p.2}} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) := by
  obtain ⟨Cg, hCg, Ng, hgl⟩ := gl_cover T pad Cf cf
  have hneg : 0 < -eH := by unfold eH eta; norm_num
  obtain ⟨N1, hN1⟩ := sp_absorb (6 / pad) (-eH) hneg
  refine ⟨|Cf| * sp_C0 * sp_C0 * Cg + 1, by have := abs_nonneg Cf; have := sp_C0_nonneg; positivity,
    Ng + N1 + 2, fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  obtain ⟨ι, hfin, s, ρ1, ρ2, hs, hρ1, hρ2, hcov, hsum⟩ := hgl f hf φ hφ N (by omega) t₀ ht
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hCf : 0 < Cf := hf.C_pos
  have h1 : 1 ≤ N := by omega
  have hsmall : 3 * sc eH N ≤ pad / 2 := by
    have := sp_small_sc pad hpad N h1 (hN1 N (by omega))
    linarith
  have hset : {y | (z, y) ∈ {p : Phase × Phase | Linked φ N t₀ p.1 p.2}} = {y | Linked φ N t₀ y z} := by
    ext y
    exact gt_linked_comm φ N t₀ z y
  rw [hset]
  have hsub : {y | Linked φ N t₀ y z} ⊆ ⋃ k, {y | ‖(ref φ t₀ (s k) y).1 - (ref φ t₀ (s k) z).1‖ ≤ ρ1 k ∧
      ‖(ref φ t₀ (s k) y).2 - (ref φ t₀ (s k) z).2‖ ≤ ρ2 k} := by
    intro y hy
    obtain ⟨k, hk⟩ := hcov y z hy
    obtain ⟨h1', h2'⟩ := gt_box_norm _ _ _ _ hk
    exact Set.mem_iUnion.2 ⟨k, h1', h2'⟩
  have hbox : ∀ k, markLaw f t₀ {y | ‖(ref φ t₀ (s k) y).1 - (ref φ t₀ (s k) z).1‖ ≤ ρ1 k ∧
      ‖(ref φ t₀ (s k) y).2 - (ref φ t₀ (s k) z).2‖ ≤ ρ2 k} ≤
      ENNReal.ofReal (Cf * ((sp_C0 * ρ1 k ^ 3) * (sp_C0 * ρ2 k ^ 3))) := by
    intro k
    have hv : t₀ + s k ∈ Icc (-pad / 2) (T + pad / 2) :=
      ⟨by linarith [ht.1, (hs k).1], by linarith [ht.2, (hs k).2, hsmall]⟩
    exact sp_box T pad Cf cf f hf φ hφ hpad hT t₀ ht (s k) hv z (ρ1 k) (ρ2 k) (hρ1 k) (hρ2 k)
  have hsp0 : 0 ≤ sp_C0 := sp_C0_nonneg
  have hterm_nn : ∀ k, 0 ≤ Cf * ((sp_C0 * ρ1 k ^ 3) * (sp_C0 * ρ2 k ^ 3)) := fun k =>
    mul_nonneg hCf.le (mul_nonneg (mul_nonneg hsp0 (pow_nonneg (hρ1 k) 3))
      (mul_nonneg hsp0 (pow_nonneg (hρ2 k) 3)))
  have hE : 0 ≤ (N : ℝ) ^ (-1 - 1 / 25 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hexp : (-1 - 2 * (1 / 50 : ℝ)) = -1 - 1 / 25 := by norm_num
  rw [hexp] at hsum
  have hfac : ∑ k, Cf * ((sp_C0 * ρ1 k ^ 3) * (sp_C0 * ρ2 k ^ 3)) =
      (Cf * sp_C0 * sp_C0) * ∑ k, ρ1 k ^ 3 * ρ2 k ^ 3 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hK : 0 ≤ Cf * sp_C0 * sp_C0 := by positivity
  have hbound : (Cf * sp_C0 * sp_C0) * ∑ k, ρ1 k ^ 3 * ρ2 k ^ 3 ≤
      (|Cf| * sp_C0 * sp_C0 * Cg + 1) * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) := by
    have h1' : Cf * sp_C0 * sp_C0 ≤ |Cf| * sp_C0 * sp_C0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cf) hsp0) hsp0
    have h2 : (Cf * sp_C0 * sp_C0) * ∑ k, ρ1 k ^ 3 * ρ2 k ^ 3 ≤ (Cf * sp_C0 * sp_C0) * (Cg * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hK
    have h3 : (Cf * sp_C0 * sp_C0) * (Cg * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) ≤
        (|Cf| * sp_C0 * sp_C0) * (Cg * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) :=
      mul_le_mul_of_nonneg_right h1' (mul_nonneg hCg.le hE)
    have h4 : (|Cf| * sp_C0 * sp_C0 * Cg + 1) * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) =
        (|Cf| * sp_C0 * sp_C0) * (Cg * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) + (N : ℝ) ^ (-1 - 1 / 25 : ℝ) := by ring
    rw [h4]
    linarith
  calc markLaw f t₀ {y | Linked φ N t₀ y z}
      ≤ markLaw f t₀ (⋃ k, {y | ‖(ref φ t₀ (s k) y).1 - (ref φ t₀ (s k) z).1‖ ≤ ρ1 k ∧
          ‖(ref φ t₀ (s k) y).2 - (ref φ t₀ (s k) z).2‖ ≤ ρ2 k}) := measure_mono hsub
    _ ≤ ∑ k, markLaw f t₀ {y | ‖(ref φ t₀ (s k) y).1 - (ref φ t₀ (s k) z).1‖ ≤ ρ1 k ∧
          ‖(ref φ t₀ (s k) y).2 - (ref φ t₀ (s k) z).2‖ ≤ ρ2 k} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k, ENNReal.ofReal (Cf * ((sp_C0 * ρ1 k ^ 3) * (sp_C0 * ρ2 k ^ 3))) :=
        Finset.sum_le_sum (fun k _ => hbox k)
    _ = ENNReal.ofReal (∑ k, Cf * ((sp_C0 * ρ1 k ^ 3) * (sp_C0 * ρ2 k ^ 3))) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k _ => hterm_nn k)).symm
    _ = ENNReal.ofReal ((Cf * sp_C0 * sp_C0) * ∑ k, ρ1 k ^ 3 * ρ2 k ^ 3) := by rw [hfac]
    _ ≤ ENNReal.ofReal ((|Cf| * sp_C0 * sp_C0 * Cg + 1) * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)) :=
        ENNReal.ofReal_le_ofReal hbound



end ChaosF.Proofs
