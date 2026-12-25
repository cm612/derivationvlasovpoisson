module
public import RepulsiveChaos.Long.Group.Centres

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical


theorem tentHeight_pos {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (t : ℝ) (i : Fin n) :
    0 < tentHeight p a H s t i := by
  have hk : (1:ℝ) ≤ p.k := by
    have hv := ha.valid
    unfold StressParams.Valid at hv
    exact_mod_cast hv.2.1
  have hH0 : 0 < H := speed_pos hH
  have hsq := ((tent_height_facts p a ha H s hH hs i).2 t).1
  refine lt_of_lt_of_le ?_ hsq
  refine Real.sqrt_pos.2 (div_pos (tentEta_pos ha) (mul_pos (by linarith) (ell_pos ha H hH0)))

theorem centre_key_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (fam : CentreFamily n) (K : GroupKey) (q : Fin fam.count)
    (hq : centreKey p a H s (fam.centre q) = K) :
    K.scale = heightIndex (tentHeight p a H s (fam.centre q).time (fam.centre q).anchor) ∧
    K.cell = longCellIndex (heightUnit K.scale) (fam.centre q).time := by
  subst hq
  exact ⟨rfl, rfl⟩

/-- Height and cell of a centre of the group, in terms of the key. -/
theorem centre_tent_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (K : GroupKey)
    (q : Fin fam.count) (hq : centreKey p a H s (fam.centre q) = K) :
    heightUnit K.scale ≤ tentHeight p a H s (fam.centre q).time (fam.centre q).anchor ∧
    tentHeight p a H s (fam.centre q).time (fam.centre q).anchor < 2 * heightUnit K.scale ∧
    |(fam.centre q).time - longCellMid (heightUnit K.scale) K.cell| ≤ heightUnit K.scale / 100 := by
  obtain ⟨hsc, hcell⟩ := centre_key_facts p a H s fam K q hq
  have hpos := tentHeight_pos p a ha H s hH hs (fam.centre q).time (fam.centre q).anchor
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  refine ⟨?_, ?_, ?_⟩
  · exact inc_height_ge_unit hpos hsc.symm
  · have := norm_height_lt _ hpos.le
    rw [hsc]
    exact this
  · have h1 := inc_cell_close (heightUnit K.scale) (fam.centre q).time hU0 K.cell hcell.symm
    have h2 : cellLength (heightUnit K.scale) / 2 ≤ heightUnit K.scale / 100 := by
      unfold cellLength longTheta
      linarith
    exact h1.trans h2

theorem groupTentPoints_mem {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (fam : CentreFamily n) (K : GroupKey) (z : Fin n × ℝ)
    (hz : z ∈ groupTentPoints p a H s fam K) :
    ∃ q, q ∈ groupCentres p a H s fam K ∧ z.1 = (fam.centre q).anchor ∧
      (z.2 = (fam.centre q).time ∨ ∃ t, (fam.centre q).previous = some t ∧ z.2 = t) := by
  unfold groupTentPoints at hz
  simp only [Finset.mem_biUnion, Finset.mem_image] at hz
  obtain ⟨q, hq, w, hw, hwz⟩ := hz
  refine ⟨q, hq, ?_, ?_⟩
  · rw [← hwz]
  · rw [← hwz]
    cases hp : (fam.centre q).previous with
    | none =>
      left
      simp [centreTimes, hp] at hw
      exact hw
    | some t =>
      simp [centreTimes, hp] at hw
      rcases hw with hw | hw
      · left; exact hw
      · right; exact ⟨t, rfl, hw⟩

/-- (GT2) The recorded predecessor satisfies the chain recursion. -/
theorem centre_step_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (q : Fin fam.count) (t : ℝ)
    (ht : (fam.centre q).previous = some t) :
    0 ≤ (fam.centre q).time - t ∧
      (fam.centre q).time - t ≤ tentHeight p a H s t (fam.centre q).anchor / 64 := by
  obtain ⟨-, hpass, hchain⟩ := hfam
  obtain ⟨hlt, hret, hlong, hclean, -⟩ := hpass q
  obtain ⟨m, -, seq, -, hsame, hstart, -, hstep⟩ :=
    hchain (fam.centre q).anchor (fam.centre q).companion (fam.centre q).passage hlt hret hlong hclean
  obtain ⟨r, hr⟩ := (hsame q).1 ⟨rfl, rfl, rfl⟩
  subst hr
  have hr0 : r.val ≠ 0 := by
    intro h0
    have h1 := (hstart r h0).2
    rw [h1] at ht
    simp at ht
  obtain ⟨r0, hr0v⟩ : ∃ r0 : Fin m, r0.val = r.val - 1 := ⟨⟨r.val - 1, by omega⟩, rfl⟩
  obtain ⟨hlt2, hmin, hprev⟩ := hstep r0 r (by omega)
  rw [hprev] at ht
  have htt : t = (fam.centre (seq r0)).time := (Option.some.inj ht).symm
  have hmin' : (fam.centre (seq r)).time ≤ t + tentHeight p a H s t (fam.centre (seq r)).anchor / 64 := by
    rw [hmin, ← htt]
    exact min_le_right _ _
  constructor
  · linarith
  · linarith


/-- Tent point bounds: every tent point of a group is within `U/16` of the cell midpoint and has height in `[9U/10, 21U/10]`. -/
theorem group_tent_point_bounds {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (z : Fin n × ℝ)
    (hz : z ∈ groupTentPoints p a H s fam K) :
    |z.2 - longCellMid (heightUnit K.scale) K.cell| ≤ heightUnit K.scale / 16 ∧
      9 * heightUnit K.scale / 10 ≤ tentHeight p a H s z.2 z.1 ∧
      tentHeight p a H s z.2 z.1 ≤ 21 * heightUnit K.scale / 10 := by
  obtain ⟨q, hq, hz1, hz2⟩ := groupTentPoints_mem p a H s fam K z hz
  have hqK : centreKey p a H s (fam.centre q) = K := (Finset.mem_filter.1 hq).2
  obtain ⟨hcU, hcU2, hcc⟩ := centre_tent_facts p a ha H s hH hs fam K q hqK
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hcc' := abs_le.1 (hcc.trans (by linarith : heightUnit K.scale / 100 ≤ heightUnit K.scale / 16))
  rcases hz2 with h2 | ⟨t0, ht0, h2⟩
  · rw [hz1, h2]
    refine ⟨hcc.trans (by linarith), by linarith, by linarith⟩
  · rw [hz1, h2]
    obtain ⟨hstep0, hstep1⟩ := centre_step_bound p a H s rho fam hfam q t0 ht0
    have hf := (tent_height_facts p a ha H s hH hs (fam.centre q).anchor).1
    have hf0 : 0 ≤ tentHeight p a H s t0 (fam.centre q).anchor := (tentHeight_pos p a ha H s hH hs t0 _).le
    have hle : t0 ≤ (fam.centre q).time := by linarith
    obtain ⟨hr1, hr2⟩ := lip_height_ratio hf hf0 hle hstep1
    have hq1 := abs_le.1 hcc
    have hA : tentHeight p a H s t0 (fam.centre q).anchor ≤ 64 / 63 * tentHeight p a H s (fam.centre q).time (fam.centre q).anchor := by
      linarith [hr1]
    have hB : 64 / 65 * tentHeight p a H s (fam.centre q).time (fam.centre q).anchor ≤ tentHeight p a H s t0 (fam.centre q).anchor := by
      linarith [hr2]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩


/-- (GT4) Geometry of a group base: the base is the interval `[groupLo, groupHi]`, contains `[t-3U/4,t+3U/4]`,
lies in `[t-3U,t+3U]` and inside the prefix. Conjuncts 1-4 of `group_tent_facts`. -/
theorem group_base_geometry_core {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (hK : K ∈ groupKeys p a H s fam) :
    groupBase p a H s fam K = Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
    Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4)
      (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4) ⊆ groupBase p a H s fam K ∧
    groupBase p a H s fam K ⊆ Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale)
      (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale) ∧
    groupBase p a H s fam K ⊆ Icc 0 (H * s) := by
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  unfold groupKeys at hK
  obtain ⟨q0, -, hq0K⟩ := Finset.mem_image.1 hK
  have hz0 : ((fam.centre q0).anchor, (fam.centre q0).time) ∈ groupTentPoints p a H s fam K := by
    unfold groupTentPoints
    rw [Finset.mem_biUnion]
    refine ⟨q0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0K⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(fam.centre q0).time, ?_, rfl⟩
    unfold centreTimes
    cases (fam.centre q0).previous <;> simp
  have hS : (groupTentPoints p a H s fam K).Nonempty := ⟨_, hz0⟩
  have hb := fun z hz => group_tent_point_bounds p a ha H s rho hH hs fam hfam K z hz
  have hAB : longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 ≤
      longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 := by linarith
  have hA : ∀ k ∈ groupTentPoints p a H s fam K, k.2 - tentHeight p a H s k.2 k.1 ≤
      longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := hb k hk
    have := (abs_le.1 h1).2
    have := (abs_le.1 h1).1
    linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hB : ∀ k ∈ groupTentPoints p a H s fam K,
      longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 ≤
        k.2 + tentHeight p a H s k.2 k.1 := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := hb k hk
    linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hr : ∀ k ∈ groupTentPoints p a H s fam K, 0 ≤ tentHeight p a H s k.2 k.1 := by
    intro k hk
    obtain ⟨-, h2, -⟩ := hb k hk
    linarith
  have hbase : groupBase p a H s fam K = Icc (groupTentPoints p a H s fam K |>.inf' hS (fun k => k.2 - tentHeight p a H s k.2 k.1))
      ((groupTentPoints p a H s fam K).sup' hS (fun k => k.2 + tentHeight p a H s k.2 k.1)) :=
    union_Icc_eq (groupTentPoints p a H s fam K) hS (fun k => k.2) (fun k => tentHeight p a H s k.2 k.1) hAB hr hA hB
  have hle : (groupTentPoints p a H s fam K).inf' hS (fun k => k.2 - tentHeight p a H s k.2 k.1) ≤
      (groupTentPoints p a H s fam K).sup' hS (fun k => k.2 + tentHeight p a H s k.2 k.1) :=
    (Finset.inf'_le (fun k : Fin n × ℝ => k.2 - tentHeight p a H s k.2 k.1) hz0).trans ((hA _ hz0).trans (hAB.trans ((hB _ hz0).trans (Finset.le_sup' (fun k : Fin n × ℝ => k.2 + tentHeight p a H s k.2 k.1) hz0))))
  have hlo : groupLo p a H s fam K = (groupTentPoints p a H s fam K).inf' hS
      (fun k => k.2 - tentHeight p a H s k.2 k.1) := by
    unfold groupLo
    rw [hbase]
    exact csInf_Icc hle
  have hhi : groupHi p a H s fam K = (groupTentPoints p a H s fam K).sup' hS
      (fun k => k.2 + tentHeight p a H s k.2 k.1) := by
    unfold groupHi
    rw [hbase]
    exact csSup_Icc hle
  have h2 : Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4)
      (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4) ⊆ groupBase p a H s fam K := by
    rw [hbase]
    exact Set.Icc_subset_Icc ((Finset.inf'_le (fun k : Fin n × ℝ => k.2 - tentHeight p a H s k.2 k.1) hz0).trans (hA _ hz0))
      ((hB _ hz0).trans (Finset.le_sup' (fun k : Fin n × ℝ => k.2 + tentHeight p a H s k.2 k.1) hz0))
  have h3 : groupBase p a H s fam K ⊆ Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale)
      (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale) := by
    rw [hbase]
    refine Set.Icc_subset_Icc (Finset.le_inf' hS _ (fun k hk => ?_))
      (Finset.sup'_le hS _ (fun k hk => ?_))
    · obtain ⟨h1, -, h3'⟩ := hb k hk
      linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    · obtain ⟨h1, -, h3'⟩ := hb k hk
      linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have h4 : groupBase p a H s fam K ⊆ Icc 0 (H * s) := by
    obtain ⟨-, hret, hlong, hclean, hmem⟩ := hfam.2.1 q0
    have hcq0 := centre_key_facts p a H s fam K q0 hq0K
    have hE0 : longCellExtended (heightUnit K.scale) K.cell ⊆ Icc 0 (H * s) := by
      have h := (hclean.2 (fam.centre q0).time hmem).1
      rw [← hcq0.1, ← hcq0.2] at h
      exact h
    have hsub : Icc (longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale)
        (longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale) ⊆
        longCellExtended (heightUnit K.scale) K.cell := by
      intro x hx
      simp only [longCellExtended, longCellMid, cellLength, longTheta] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    exact fun x hx => hE0 (hsub (h3 hx))
  exact ⟨by rw [hbase, hlo, hhi], h2, h3, h4⟩


/-- Powers of the logarithm are eventually dominated by any positive power of `N`. -/
theorem log_pow_domination (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 64 * (logScale N) ^ 12 ≤ (N:ℝ) ^ Δ := by
  have hlit : (fun x : ℝ => Real.log x ^ (12:ℝ)) =o[atTop] (fun x : ℝ => x ^ Δ) :=
    isLittleO_log_rpow_rpow_atTop 12 hΔ
  have hb := hlit.bound (c := 1 / (64 * 4096)) (by norm_num)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hb
  refine ⟨⌈max x0 2⌉₊, fun N hN => ?_⟩
  have hN' : max x0 2 ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hx2 : (2:ℝ) ≤ N := le_trans (le_max_right _ _) hN'
  have hxx0 : x0 ≤ (N:ℝ) := le_trans (le_max_left _ _) hN'
  have hbN := hx0 (N:ℝ) hxx0
  have hNpos : (0:ℝ) < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hx2
  have hls : logScale N ≤ 2 * Real.log N := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hNpos.ne']
    linarith
  have hls0 : 0 ≤ logScale N := by
    unfold logScale
    exact Real.log_nonneg (by linarith)
  have hpow : (logScale N) ^ 12 ≤ (2 * Real.log N) ^ 12 :=
    pow_le_pow_left₀ hls0 hls 12
  have hNΔ : 0 ≤ (N:ℝ) ^ Δ := Real.rpow_nonneg hNpos.le _
  rw [Real.norm_of_nonneg hNΔ, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hbN
  have h12 : (Real.log N) ^ (12:ℝ) = (Real.log N) ^ (12:ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log N) 12
  rw [h12] at hbN
  have hL12 : (logScale N) ^ 12 ≤ 4096 * (Real.log N) ^ 12 := by
    calc (logScale N) ^ 12 ≤ (2 * Real.log N) ^ 12 := hpow
      _ = 4096 * (Real.log N) ^ 12 := by ring
  nlinarith [hL12, hbN]


theorem tentHeight_large_of {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (H s : ℝ)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (t : ℝ) (i : Fin n)
    (hN : 64 * (logScale p.N) ^ 12 ≤ (p.N:ℝ) ^ p.delta) :
    8 * (logScale p.N) ^ 2 ≤ tentHeight p a H s t i := by
  have hv := ha.valid
  have hvv := hv
  unfold StressParams.Valid at hvv
  obtain ⟨hN2, hk1, -, -, -, -, -, hlam, -, -, hkl⟩ := hvv
  have hH0 : 0 < H := speed_pos hH
  have hH1 : 1 ≤ H := by
    obtain ⟨j, -, h1, -⟩ := hH
    exact h1
  have hk : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
  have hNpos : (0:ℝ) < p.N := by
    have : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
    linarith
  have hL0 : 0 < logScale p.N := by
    unfold logScale
    apply Real.log_pos
    have : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
    linarith
  have hell0 : 0 < ell p H := ell_pos ha H hH0
  have hellk : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam.le (one_le_pow₀ hH1)
  have hq : 0 < (p.N:ℝ) ^ p.delta := Real.rpow_pos_of_pos hNpos _
  have hNd : (p.N:ℝ) ^ (-p.delta) = ((p.N:ℝ) ^ p.delta)⁻¹ := Real.rpow_neg hNpos.le _
  have hkell : (p.k:ℝ) * ell p H ≤ ((p.N:ℝ) ^ p.delta)⁻¹ := by
    rw [← hNd]
    calc (p.k:ℝ) * ell p H ≤ (p.k:ℝ) * p.lam := mul_le_mul_of_nonneg_left hellk (by linarith)
      _ ≤ (p.N:ℝ) ^ (-p.delta) := hkl
  have hkell0 : 0 < (p.k:ℝ) * ell p H := mul_pos (by linarith) hell0
  have hη : tentEta p = (logScale p.N) ^ (-8:ℝ) := rfl
  have hη' : (logScale p.N) ^ (-8:ℝ) = ((logScale p.N) ^ 8)⁻¹ := by
    rw [show (-8:ℝ) = -((8:ℕ):ℝ) by norm_num, Real.rpow_neg hL0.le, Real.rpow_natCast]
  have hsq := ((tent_height_facts p a ha H s hH hs i).2 t).1
  have hkey : (8 * (logScale p.N) ^ 2) ^ 2 ≤ tentEta p / ((p.k:ℝ) * ell p H) := by
    rw [hη, hη']
    set L := logScale p.N with hLdef
    set q := (p.N:ℝ) ^ p.delta with hqdef
    have h1 : q ≤ 1 / ((p.k:ℝ) * ell p H) := by
      have h0 := mul_le_mul_of_nonneg_left hkell hq.le
      rw [mul_inv_cancel₀ hq.ne'] at h0
      rw [le_div_iff₀ hkell0]
      linarith [h0, mul_comm q ((p.k:ℝ) * ell p H)]
    have hL8 : 0 < L ^ 8 := by positivity
    have h3 : (8 * L ^ 2) ^ 2 ≤ (L ^ 8)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ hL8]
      have e1 : (8 * L ^ 2) ^ 2 * L ^ 8 = 64 * L ^ 12 := by ring
      linarith [e1, hN]
    have hX0 : 0 ≤ (L ^ 8)⁻¹ := by positivity
    calc (8 * L ^ 2) ^ 2 ≤ (L ^ 8)⁻¹ * q := h3
      _ ≤ (L ^ 8)⁻¹ * (1 / ((p.k:ℝ) * ell p H)) := mul_le_mul_of_nonneg_left h1 hX0
      _ = (L ^ 8)⁻¹ / ((p.k:ℝ) * ell p H) := by ring
  have hsqrt : 8 * (logScale p.N) ^ 2 ≤ Real.sqrt (tentEta p / ((p.k:ℝ) * ell p H)) :=
    (Real.le_sqrt (by positivity) (div_nonneg (tentEta_pos ha).le hkell0.le)).2 hkey
  linarith


/-- (GT5) The inner interval contains `[t-U/2,t+U/2]` once `N ≥ N₀`. -/
theorem group_inner_contains (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧ rho ∈ Icc (1/2:ℝ) 1 ∧
      negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      Icc (t - U / 2) (t + U / 2) ⊆ groupInterior p a H s fam K := by
  obtain ⟨N₀, hN₀⟩ := log_pow_domination Delta hDelta
  refine ⟨N₀, fun {n} p a hfix hN full H s rho hL fam hfam K hK => ?_⟩
  obtain ⟨hsd, hfv, hspeed, hs, hrho, hNTB⟩ := hL
  have hdelta : p.delta = Delta := hfix.2.1
  have hbig : 64 * (logScale p.N) ^ 12 ≤ (p.N:ℝ) ^ p.delta := by
    rw [hdelta]
    exact hN₀ p.N hN
  have hq0 := hK
  unfold groupKeys at hq0
  obtain ⟨q0, -, hq0K⟩ := Finset.mem_image.1 hq0
  obtain ⟨hcU, hcU2, -⟩ := centre_tent_facts p a hsd H s hspeed hs fam K q0 hq0K
  have h8 := tentHeight_large_of p a hsd H s hspeed hs (fam.centre q0).time (fam.centre q0).anchor hbig
  obtain ⟨-, hsub, -, -⟩ := group_base_geometry_core p a hsd H s rho hspeed hs fam hfam K hK
  have hbase := (group_base_geometry_core p a hsd H s rho hspeed hs fam hfam K hK).1
  show Icc (longCellMid (heightUnit K.scale) K.cell - heightUnit K.scale / 2)
      (longCellMid (heightUnit K.scale) K.cell + heightUnit K.scale / 2) ⊆ groupInterior p a H s fam K
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hmemL := hsub ⟨le_refl _, by linarith⟩
  have hmemR := hsub ⟨by linarith, le_refl _⟩
  rw [hbase] at hmemL hmemR
  have hL2 : (logScale p.N) ^ 2 ≤ heightUnit K.scale / 4 := by linarith
  unfold groupInterior
  intro x hx
  constructor
  · linarith [hmemL.1, hx.1]
  · linarith [hmemR.2, hx.2]



/-- (GT7) Comparison of local counts: a pointwise comparison of the weights `(1+r)^{-3}`
(triangle inequality through `i`), then summation over all labels. -/
theorem localCount_comparison {n : ℕ} (a : StressPaths n) (H τ C0 : ℝ) (hC0 : 0 ≤ C0) (i j : Fin n)
    (hij : scaledR a H τ i j ≤ C0) :
    localCountM a H τ j ≤ (1 + C0) ^ 3 * (localCountM a H τ i + 1) := by
  have hg0 : ∀ l, 0 ≤ (1 + scaledR a H τ i l) ^ (-3:ℝ) := fun l =>
    Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i l]) _
  have hgi : (1 + scaledR a H τ i i) ^ (-3:ℝ) = 1 := by
    have : scaledR a H τ i i = 0 := by
      unfold scaledR relR relX
      simp
    rw [this, add_zero, Real.one_rpow]
  have hterm : ∀ l, j ≠ l → (1 + scaledR a H τ j l) ^ (-3:ℝ) ≤
      (1 + C0) ^ 3 * (1 + scaledR a H τ i l) ^ (-3:ℝ) := by
    intro l _
    have hA : 0 < 1 + scaledR a H τ j l := by linarith [scaledR_nonneg a H τ j l]
    have hB : 0 < 1 + scaledR a H τ i l := by linarith [scaledR_nonneg a H τ i l]
    have htri : 1 + scaledR a H τ i l ≤ (1 + C0) * (1 + scaledR a H τ j l) := by
      have h1 := lof_scaledR_tri a H τ i j l
      have h2 := scaledR_nonneg a H τ j l
      nlinarith
    have hB3 : (1 + scaledR a H τ i l) ^ 3 ≤ ((1 + C0) * (1 + scaledR a H τ j l)) ^ 3 :=
      pow_le_pow_left₀ hB.le htri 3
    rw [mul_pow] at hB3
    rw [rpow_neg3_eq _ hA, rpow_neg3_eq _ hB, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hB3]
  unfold localCountM
  calc ∑ l ∈ Finset.univ.filter (fun l => j ≠ l), (1 + scaledR a H τ j l) ^ (-3:ℝ)
      ≤ ∑ l ∈ Finset.univ.filter (fun l => j ≠ l), (1 + C0) ^ 3 * (1 + scaledR a H τ i l) ^ (-3:ℝ) :=
        Finset.sum_le_sum fun l hl => hterm l (Finset.mem_filter.1 hl).2
    _ ≤ ∑ l ∈ Finset.univ, (1 + C0) ^ 3 * (1 + scaledR a H τ i l) ^ (-3:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun l _ _ => mul_nonneg (by positivity) (hg0 l))
    _ = (1 + C0) ^ 3 * ∑ l ∈ Finset.univ, (1 + scaledR a H τ i l) ^ (-3:ℝ) := by
        rw [Finset.mul_sum]
    _ = (1 + C0) ^ 3 * (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), (1 + scaledR a H τ i l) ^ (-3:ℝ) + 1) := by
        congr 1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hgi]
        have hfil : Finset.univ.filter (fun l => i ≠ l) = Finset.univ.erase i := by
          ext l
          simp [eq_comm]
        rw [hfil]
        ring



/-- Optimisation of the AM-GM bound: if `L ≤ (l A + B/l)/2` for all `l > 0` then `L ≤ √A √B`. -/
theorem amgm_optimise (A B L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → L ≤ (l * A + l⁻¹ * B) / 2) : L ≤ Real.sqrt A * Real.sqrt B := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have := h 1 one_pos
      rw [← hB0, ← hA0] at this
      norm_num at this
      linarith
    · have := h (B / L) (div_pos hBpos hc)
      have e : (B / L)⁻¹ * B = L := by
        rw [inv_div]
        field_simp
      rw [← hA0, e] at this
      norm_num at this
      linarith
  · rcases eq_or_lt_of_le hB with hB0 | hBpos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hc
      push Not at hc
      have := h (L / A) (div_pos hc hApos)
      have e : L / A * A = L := by field_simp
      rw [← hB0, mul_zero, add_zero, e] at this
      linarith
    · have hsA := Real.sqrt_pos.2 hApos
      have hsB := Real.sqrt_pos.2 hBpos
      have := h (Real.sqrt B / Real.sqrt A) (div_pos hsB hsA)
      obtain ⟨a, ha⟩ : ∃ a, Real.sqrt A = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, Real.sqrt B = b := ⟨_, rfl⟩
      have hPA : a ^ 2 = A := by rw [← ha]; exact Real.sq_sqrt hA
      have hPB : b ^ 2 = B := by rw [← hb]; exact Real.sq_sqrt hB
      rw [ha, hb] at this ⊢
      rw [ha] at hsA
      rw [hb] at hsB
      subst hPA hPB
      have ha0 : a ≠ 0 := hsA.ne'
      have hb0 : b ≠ 0 := hsB.ne'
      have e : (b / a) * a ^ 2 + (b / a)⁻¹ * b ^ 2 = 2 * (a * b) := by
        field_simp
        ring
      linarith

/-- (GT10) Cauchy-Schwarz with a weight: `∫_I √(k M) ≤ √k (∫ d M)^{1/2} (∫_I d⁻¹)^{1/2}` on a set where `d > 0`. -/
theorem weighted_cs {I : Set ℝ} (hI : MeasurableSet I) (d M : ℝ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hd : ∀ u ∈ I, 0 < d u) (hM : ∀ u ∈ I, 0 ≤ M u) (hint : IntegrableOn (fun u => d u * M u) I)
    (hint' : IntegrableOn (fun u => (d u)⁻¹) I) :
    (∫ u in I, Real.sqrt (k * M u)) ≤
      Real.sqrt k * Real.sqrt (∫ u in I, d u * M u) * Real.sqrt (∫ u in I, (d u)⁻¹) := by
  simp only [Real.sqrt_mul hk]
  rw [integral_const_mul]
  have hA : 0 ≤ ∫ u in I, d u * M u :=
    setIntegral_nonneg hI (fun u hu => mul_nonneg (hd u hu).le (hM u hu))
  have hB : 0 ≤ ∫ u in I, (d u)⁻¹ :=
    setIntegral_nonneg hI (fun u hu => inv_nonneg.2 (hd u hu).le)
  have hmain : ∀ l : ℝ, 0 < l → (∫ u in I, Real.sqrt (M u)) ≤
      (l * (∫ u in I, d u * M u) + l⁻¹ * (∫ u in I, (d u)⁻¹)) / 2 := by
    intro l hl
    by_cases hsq : IntegrableOn (fun u => Real.sqrt (M u)) I
    · have hRint : IntegrableOn (fun u => (l * (d u * M u) + l⁻¹ * (d u)⁻¹) / 2) I :=
        (((hint.const_mul l).add (hint'.const_mul l⁻¹))).div_const 2
      have hpt : ∀ u ∈ I, Real.sqrt (M u) ≤ (l * (d u * M u) + l⁻¹ * (d u)⁻¹) / 2 := by
        intro u hu
        have hdu := hd u hu
        have hMu := hM u hu
        have hxy : (l * (d u * M u)) * (l⁻¹ * (d u)⁻¹) = M u := by
          field_simp
        have hx : 0 ≤ l * (d u * M u) := by positivity
        have hy : 0 ≤ l⁻¹ * (d u)⁻¹ := by positivity
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        nlinarith [sq_nonneg ((l * (d u * M u)) - (l⁻¹ * (d u)⁻¹))]
      have hle := setIntegral_mono_on hsq hRint hI hpt
      have e : ∫ u in I, (l * (d u * M u) + l⁻¹ * (d u)⁻¹) / 2
          = (l * (∫ u in I, d u * M u) + l⁻¹ * (∫ u in I, (d u)⁻¹)) / 2 := by
        rw [integral_div, integral_add (hint.const_mul l) (hint'.const_mul l⁻¹),
          integral_const_mul, integral_const_mul]
      linarith [hle, e]
    · rw [integral_undef hsq]
      have h1 := mul_nonneg hl.le hA
      have h2 := mul_nonneg (inv_nonneg.2 hl.le) hB
      linarith
  have hfinal := amgm_optimise _ _ _ hA hB hmain
  have hk' := Real.sqrt_nonneg k
  calc Real.sqrt k * ∫ u in I, Real.sqrt (M u)
      ≤ Real.sqrt k * (Real.sqrt (∫ u in I, d u * M u) * Real.sqrt (∫ u in I, (d u)⁻¹)) :=
        mul_le_mul_of_nonneg_left hfinal hk'
    _ = Real.sqrt k * Real.sqrt (∫ u in I, d u * M u) * Real.sqrt (∫ u in I, (d u)⁻¹) := by ring



/-- Integral of the reciprocal distance to the left endpoint on `[lo+L2, hi-L2]`. -/
theorem inv_left_integral {lo hi L2 : ℝ} (hL : 0 < L2) (hlen : lo + L2 ≤ hi - L2) :
    (∫ u in Icc (lo + L2) (hi - L2), (u - lo)⁻¹) = Real.log ((hi - lo - L2) / L2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlen]
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) lo]
  have h1 : lo + L2 - lo = L2 := by ring
  have h2 : hi - L2 - lo = hi - lo - L2 := by ring
  rw [h1, h2, integral_inv_of_pos hL (by linarith)]

/-- Integral of the reciprocal distance to the right endpoint on `[lo+L2, hi-L2]`. -/
theorem inv_right_integral {lo hi L2 : ℝ} (hL : 0 < L2) (hlen : lo + L2 ≤ hi - L2) :
    (∫ u in Icc (lo + L2) (hi - L2), (hi - u)⁻¹) = Real.log ((hi - lo - L2) / L2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlen]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) hi]
  have h1 : hi - (hi - L2) = L2 := by ring
  have h2 : hi - (lo + L2) = hi - lo - L2 := by ring
  rw [h1, h2, integral_inv_of_pos hL (by linarith)]

/-- (GT11) Logarithmic integral: for `L2 > 0`, `lo + L2 ≤ hi - L2`: `∫_{lo+L2}^{hi-L2} (min(u-lo, hi-u))⁻¹ ≤ 2 (log((hi-lo)/L2) + 1)`. -/
theorem inverse_depth_integral {lo hi L2 : ℝ} (hL : 0 < L2) (hlen : lo + L2 ≤ hi - L2) :
    (∫ u in Icc (lo + L2) (hi - L2), (min (u - lo) (hi - u))⁻¹) ≤ 2 * (Real.log ((hi - lo) / L2) + 1) := by
  have hpos : ∀ u ∈ Icc (lo + L2) (hi - L2), 0 < u - lo ∧ 0 < hi - u := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont1 : ContinuousOn (fun u : ℝ => (u - lo)⁻¹) (Icc (lo + L2) (hi - L2)) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun u hu => (hpos u hu).1.ne')
  have hcont2 : ContinuousOn (fun u : ℝ => (hi - u)⁻¹) (Icc (lo + L2) (hi - L2)) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) (fun u hu => (hpos u hu).2.ne')
  have hcont3 : ContinuousOn (fun u : ℝ => (min (u - lo) (hi - u))⁻¹) (Icc (lo + L2) (hi - L2)) :=
    (((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).continuousOn.inv₀
      (fun u hu => (lt_min (hpos u hu).1 (hpos u hu).2).ne'))
  have hI1 := hcont1.integrableOn_Icc (μ := volume)
  have hI2 := hcont2.integrableOn_Icc (μ := volume)
  have hI3 := hcont3.integrableOn_Icc (μ := volume)
  have hpt : ∀ u ∈ Icc (lo + L2) (hi - L2),
      (min (u - lo) (hi - u))⁻¹ ≤ (u - lo)⁻¹ + (hi - u)⁻¹ := by
    intro u hu
    have h1 := inv_nonneg.2 (hpos u hu).1.le
    have h2 := inv_nonneg.2 (hpos u hu).2.le
    rcases min_cases (u - lo) (hi - u) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hL1 := inv_left_integral hL hlen
  have hL2 := inv_right_integral hL hlen
  have hle : Real.log ((hi - lo - L2) / L2) ≤ Real.log ((hi - lo) / L2) := by
    apply Real.log_le_log
    · have : 0 < hi - lo - L2 := by linarith
      positivity
    · apply div_le_div_of_nonneg_right _ hL.le
      linarith
  calc (∫ u in Icc (lo + L2) (hi - L2), (min (u - lo) (hi - u))⁻¹)
      ≤ ∫ u in Icc (lo + L2) (hi - L2), ((u - lo)⁻¹ + (hi - u)⁻¹) :=
        setIntegral_mono_on hI3 (hI1.add hI2) measurableSet_Icc hpt
    _ = (∫ u in Icc (lo + L2) (hi - L2), (u - lo)⁻¹) + ∫ u in Icc (lo + L2) (hi - L2), (hi - u)⁻¹ :=
        integral_add hI1 hI2
    _ ≤ 2 * (Real.log ((hi - lo) / L2) + 1) := by
        rw [hL1, hL2]
        linarith


end RepulsiveChaos
