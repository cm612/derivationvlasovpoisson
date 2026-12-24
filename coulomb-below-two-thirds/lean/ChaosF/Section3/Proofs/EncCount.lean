module

public import ChaosF.Section3.Proofs.EncCountC
public import ChaosF.Section3.Proofs.ParamsAdmissible
public import ChaosF.Section3.Proofs.EncTest2
public import ChaosF.Section3.Proofs.EncTest3
public import ChaosF.Section3.Proofs.ConcFinal

/-! # Part F, Section 3: the count of the encounter entries (prefix `ec_`)

`ec_count`: the number of entries by the encounter rule before a prefix is at most a constant times the sparse part of the force integral
`sparseSum` at the radius `logScale N * Rflat N`, plus a constant times the exterior impulse `extB` divided by `sc eWr N`.
The integral of the sum of the test functions over the encounter entries is at least their number (`ec_ga_one`), and is at most the
pointwise bound `ec_point` integrated over `[0,t]`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma ec_mem_A (D : Block N) (H : Entries N) (n α : ℕ) :
    α ∈ (Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α) ↔
      α < n ∧ α < H.len ∧ H.ByEncounter D α := by
  simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  tauto

/-- **Count of the encounter entries (`ec_count`).** For a prefix `(n,t)` of a history, the number of the entries before `n` made by the
encounter rule is at most `48 (L₂ + 2L)` times the sparse integral at the radius `logScale N · Rflat N`, plus `2L / W_r` times the exterior impulse. -/
theorem ec_count {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {Cf cf C c : ℝ} {m : ℕ} (hC : ChaosData T pad Cf cf f) (hRB : H.RegularBounds D f C c m) (hN : 2 ≤ N)
    (hN0 : 16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100)
    (hN1 : 10 * sc ehe N ≤ sc eH N * sc eWr N / 100)
    {cA C₁ : ℝ} {mA : ℕ} (hA : D.par.Admissible N cA C₁ mA) (hL3 : 3 ≤ logScale N ^ 2)
    (hR : 2 * sc eWr N ≤ logScale N ^ 1 * D.par.Rflat N)
    {n : ℕ} {t : ℝ} (hP : H.Prefix D n t) :
    (((Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α)).card : ℝ) ≤
      48 * (L2 + 2 * L) * Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ 1 * D.par.Rflat N) +
        2 * L / sc eWr N * H.extB D t := by
  classical
  have hPc : H.Current D n t := hP.1
  obtain ⟨hn, ht0, htf, hlt, hnt⟩ := hPc
  set 𝒜 := (Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α) with h𝒜def
  set R := logScale N ^ 1 * D.par.Rflat N with hRdef
  have hmemA : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ H.ByEncounter D α := fun α hα => (ec_mem_A D H n α).1 hα
  obtain ⟨jj, hjj⟩ := ec_choose_jj hH hN 𝒜 (fun α hα => ⟨(hmemA α hα).2.1, (hmemA α hα).2.2⟩)
  have hI : ∀ α ∈ 𝒜, IntervalIntegrable (ec_ga D H jj α) volume 0 t := fun α _ =>
    ec_ga_int D H hD hN jj α ht0 htf
  have hsumI : IntervalIntegrable (fun u => ∑ α ∈ 𝒜, ec_ga D H jj α u) volume 0 t := by
    have h := IntervalIntegrable.sum 𝒜 (f := fun α u => ec_ga D H jj α u) hI
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  -- the count is at most the integral of the sum of the integrands
  have hcard : (𝒜.card : ℝ) ≤ ∫ u in (0 : ℝ)..t, ∑ α ∈ 𝒜, ec_ga D H jj α u := by
    calc (𝒜.card : ℝ) = ∑ α ∈ 𝒜, (1 : ℝ) := by simp
      _ ≤ ∑ α ∈ 𝒜, ∫ u in (0 : ℝ)..t, ec_ga D H jj α u := by
          refine Finset.sum_le_sum fun α hα => ?_
          obtain ⟨hαn, hαl, -⟩ := hmemA α hα
          obtain ⟨hj, hr, -⟩ := hjj α hα
          exact ec_ga_one hH hD hpad hC hRB hN hN0 hN1 hαl hj hr ht0 htf (hlt α hαn)
      _ = ∫ u in (0 : ℝ)..t, ∑ α ∈ 𝒜, ec_ga D H jj α u := (intervalIntegral.integral_finsetSum hI).symm
  -- the pointwise bound before the time `t`
  have hpt : ∀ u, 0 ≤ u → u < t → ∑ α ∈ 𝒜, ec_ga D H jj α u ≤
      48 * (L2 + 2 * L) * ec_Xs D H n R u + 2 * L / sc eWr N *
        ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j := by
    intro u hu0 hut
    have hcur : H.cur D u ⊆ H.before D n := ec_cur_sub hH hP.1 hut
    have hsplit : ∑ α ∈ 𝒜, ec_ga D H jj α u =
        ∑ α ∈ 𝒜.filter (fun α => u < H.time α), ∑ i ∈ H.cur D u, ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u := by
      calc ∑ α ∈ 𝒜, ec_ga D H jj α u
          = ∑ α ∈ 𝒜, (if u < H.time α then ∑ i ∈ H.cur D u, ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u else 0) := by
            refine Finset.sum_congr rfl fun α hα => ?_
            obtain ⟨-, hαl, -⟩ := hmemA α hα
            unfold ec_ga
            by_cases h : u < H.time α
            · rw [if_pos h, if_pos h]
              unfold ec_Ia
              rw [ec_cur_eq hH hD hαl hu0 h]
            · rw [if_neg h, if_neg h]
        _ = _ := (Finset.sum_filter _ _).symm
    have h𝒜'' : ∀ α ∈ 𝒜.filter (fun α => u < H.time α), α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ D.grp (H.rep α) ∧
        ¬ H.Marked D α (H.time α) (jj α) := by
      intro α hα
      obtain ⟨hα1, hα2⟩ := Finset.mem_filter.1 hα
      obtain ⟨hαn, hαl, -⟩ := hmemA α hα1
      obtain ⟨hj, -, hm⟩ := hjj α hα1
      exact ⟨hαn, hαl, hα2, hj, hm⟩
    have key := ec_point hL0 hL20 hL hL2 hH hD hN hL3 hA hu0 (𝒜.filter (fun α => u < H.time α)) jj h𝒜'' hR hcur
    rw [hsplit]
    rw [ec_T_sum_eq] at key
    exact key
  -- the integrals over `[0,t]`
  have hX : IntervalIntegrable (fun u => ec_Xs D H n R u) volume 0 t := by
    have hsys := rsa_isSystem D hD hN (H.before D n) ht0 htf
    have hsm := sm_D hD.cut D.par (H.before D n) (H.entry D) D.γ (rsa_ext D (H.before D n)) t cA C₁ mA hA hN hL3 ht0
      (le_trans htf hD.range.2) hsys R
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 hsm
  have hY : IntervalIntegrable (fun u => ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j)
      volume 0 t := ec_Y_int D H hD hN ⟨ht0, htf⟩
  have hmain : ∫ u in (0 : ℝ)..t, ∑ α ∈ 𝒜, ec_ga D H jj α u ≤
      ∫ u in (0 : ℝ)..t, (48 * (L2 + 2 * L) * ec_Xs D H n R u + 2 * L / sc eWr N *
        ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j) := by
    apply intervalIntegral.integral_mono_ae_restrict ht0 hsumI ((hX.const_mul _).add (hY.const_mul _))
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({t} : Set ℝ) :=
      Set.Countable.ae_notMem (Set.countable_singleton _) volume
    filter_upwards [hae] with u hu hmem
    exact hpt u hmem.1 (lt_of_le_of_ne hmem.2 (fun h => hu (h ▸ Set.mem_singleton _)))
  calc (𝒜.card : ℝ) ≤ ∫ u in (0 : ℝ)..t, ∑ α ∈ 𝒜, ec_ga D H jj α u := hcard
    _ ≤ _ := hmain
    _ = 48 * (L2 + 2 * L) * Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t R +
          2 * L / sc eWr N * H.extB D t := by
        rw [intervalIntegral.integral_add ((hX.const_mul _)) (hY.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rfl

/-! ## The number of entries by the encounter rule: the scales and the final statement -/

lemma ec_sc_pos (e : ℝ) (N : ℕ) (hN : 0 < N) : 0 < sc e N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) e

lemma ec_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := Real.rpow_nonneg (Nat.cast_nonneg N) e

lemma ec_sc_split (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) : sc a N = sc b N * sc (a - b) N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold sc
  rw [← Real.rpow_add hNpos]
  congr 1
  ring

lemma ec_sc_add (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) : sc (a + b) N = sc a N * sc b N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold sc
  rw [Real.rpow_add hNpos]

lemma ec_pad_large (pad : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 0 < pad → 2 * sc eH N < pad := by
  by_cases hp : 0 < pad
  · obtain ⟨N₁, hN₁⟩ := cc_small_neg (-eH) (pad / 4) (by norm_num [eH, eta]) (by linarith)
    refine ⟨N₁, fun N hN _ => ?_⟩
    have h := hN₁ N hN
    rw [neg_neg] at h
    have h2 : sc eH N = (N : ℝ) ^ eH := rfl
    rw [h2]
    linarith
  · exact ⟨0, fun N _ hp' => absurd hp' hp⟩

lemma ec_N0_large (Cf : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
    16 * sc eds N + 8 * |Cf| * sc eH N ≤ sc eWr N / 100 := by
  obtain ⟨N₁, hN₁⟩ := cc_small_neg (eWr - eds) (1 / 3200) (by norm_num [eWr, eds, eta]) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := cc_small_neg (eWr - eH) (1 / (1600 * (|Cf| + 1)))
    (by norm_num [eWr, eH, eta]) (by positivity)
  refine ⟨max N₁ N₂, fun N hN hN2 => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN' : 1 ≤ N := by omega
  have hA : 0 < sc eWr N := ec_sc_pos _ N (by omega)
  have hd := ec_sc_split eds eWr N hN'
  have hh := ec_sc_split eH eWr N hN'
  have ha1 : sc (eds - eWr) N ≤ 1 / 3200 := by
    have e : sc (eds - eWr) N = (N : ℝ) ^ (-(eWr - eds)) := by unfold sc; congr 1; ring
    rw [e]; exact hN₁ N hN1
  have ha0 : 0 ≤ sc (eds - eWr) N := ec_sc_nonneg _ N
  have hb1 : sc (eH - eWr) N ≤ 1 / (1600 * (|Cf| + 1)) := by
    have e : sc (eH - eWr) N = (N : ℝ) ^ (-(eWr - eH)) := by unfold sc; congr 1; ring
    rw [e]; exact hN₂ N hN2'
  have h8 : 8 * |Cf| * (1 / (1600 * (|Cf| + 1))) ≤ 1 / 200 := by
    have hc : |Cf| / (|Cf| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [abs_nonneg Cf]
    have e : 8 * |Cf| * (1 / (1600 * (|Cf| + 1))) = (|Cf| / (|Cf| + 1)) * (1 / 200) := by
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_left (by norm_num) hc
  have hB' : 8 * |Cf| * sc (eH - eWr) N ≤ 1 / 200 :=
    le_trans (mul_le_mul_of_nonneg_left hb1 (by positivity)) h8
  rw [hd, hh]
  have hA16 : 16 * (sc eWr N * sc (eds - eWr) N) ≤ sc eWr N / 200 := by
    have := mul_le_mul_of_nonneg_left ha1 hA.le
    linarith
  have hB : 8 * |Cf| * (sc eWr N * sc (eH - eWr) N) ≤ sc eWr N / 200 := by
    calc 8 * |Cf| * (sc eWr N * sc (eH - eWr) N) = sc eWr N * (8 * |Cf| * sc (eH - eWr) N) := by ring
      _ ≤ sc eWr N * (1 / 200) := mul_le_mul_of_nonneg_left hB' hA.le
      _ = sc eWr N / 200 := by ring
  linarith

lemma ec_N1_large : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
    10 * sc ehe N ≤ sc eH N * sc eWr N / 100 := by
  obtain ⟨N₁, hN₁⟩ := cc_small_neg (eH + eWr - ehe) (1 / 1000)
    (by norm_num [eH, eWr, ehe, eh0, aStar, eP, eta]) (by norm_num)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hN' : 1 ≤ N := by omega
  have hsp := ec_sc_split ehe (eH + eWr) N hN'
  have hadd := ec_sc_add eH eWr N hN'
  have hd : sc (ehe - (eH + eWr)) N ≤ 1 / 1000 := by
    have e : sc (ehe - (eH + eWr)) N = (N : ℝ) ^ (-(eH + eWr - ehe)) := by unfold sc; congr 1; ring
    rw [e]; exact hN₁ N hN
  have hB : 0 ≤ sc eH N * sc eWr N := mul_nonneg (ec_sc_nonneg _ N) (ec_sc_nonneg _ N)
  rw [hsp, hadd]
  nlinarith [mul_nonneg hB (sub_nonneg.2 hd)]

lemma ec_W_large : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → 2 * sc eWr N ≤ sc eW N := by
  obtain ⟨N₁, hN₁⟩ := cc_pow_eventually (eW - eWr) 2 (by norm_num [eW, eWr, eta])
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hsp := ec_sc_split eW eWr N (by omega)
  have h : (2 : ℝ) ≤ (N : ℝ) ^ (eW - eWr) := hN₁ N hN
  have hpos : 0 < sc eWr N := ec_sc_pos _ N (by omega)
  have h' : 2 ≤ sc (eW - eWr) N := h
  rw [hsp]
  nlinarith [mul_le_mul_of_nonneg_left h' hpos.le]

lemma ec_logScale_two {N : ℕ} (hN : 4 ≤ N) : 2 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  rw [he]
  nlinarith [Real.exp_pos 1]

lemma ec_Rflat_ge (β k : ℝ) (N : ℕ) (hN : 1 ≤ N) : sc eW N ≤ (params β N k).Rflat N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hW : 0 ≤ sc eW N := ec_sc_nonneg _ N
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (-(6 * eta) / 4) * (N : ℝ) ^ (6 * eta) := by
    rw [← Real.rpow_add hNpos]
    apply Real.one_le_rpow hN1
    norm_num [eta]
  show sc eW N ≤ (N : ℝ) ^ (-(6 * eta) / 4) * ((N : ℝ) ^ (6 * eta) * sc eW N)
  calc sc eW N = 1 * sc eW N := (one_mul _).symm
    _ ≤ ((N : ℝ) ^ (-(6 * eta) / 4) * (N : ℝ) ^ (6 * eta)) * sc eW N := mul_le_mul_of_nonneg_right h1 hW
    _ = (N : ℝ) ^ (-(6 * eta) / 4) * ((N : ℝ) ^ (6 * eta) * sc eW N) := by ring

/-- The number of entries of the encounter rule in the first `n` entries is at most `m₀` times the number of their indices. -/
lemma ec_entered_card {D : Block N} {H : Entries N} (hH : H.IsHistory D) {m₀ : ℕ}
    (hsize : ∀ i, i ∉ D.O → (D.grp i).card ≤ m₀) (n : ℕ) :
    ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤
      (m₀ : ℝ) * (((Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α)).card : ℝ) := by
  classical
  have h1 : (H.enteredBy D (H.ByEncounter D) n).card ≤
      ∑ i ∈ (Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α), (D.grp (H.rep i)).card := by
    unfold Entries.enteredBy
    exact Finset.card_biUnion_le
  have h2 : ∑ i ∈ (Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α), (D.grp (H.rep i)).card ≤
      ∑ i ∈ (Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α), m₀ := by
    refine Finset.sum_le_sum fun i hi => hsize (H.rep i) ?_
    have hil : i < H.len := (lt_min_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).2
    intro hO
    exact hH.new i hil (Finset.mem_union_left _ hO)
  have h3 : (H.enteredBy D (H.ByEncounter D) n).card ≤
      m₀ * ((Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α)).card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  exact_mod_cast h3

/-- **Entries by the encounter rule** (`encounter_entries_of`, the statement of `encounter_entries` of Mixed.lean with the
sparse estimate `hS` as an explicit hypothesis): the labels entered by the encounter rule before a prefix are `o(k)`. -/
theorem encounter_entries_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) (hS : SparseMarkedStmt) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ((H.enteredBy D (H.ByEncounter D) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨cs, hcs, N₀s, hsN⟩ := hS ζ hζ T pad Cf cf m₀ m₁ 1 K CR hK hCR
  obtain ⟨Cr, cr, hCr, hcr, mr, N₀r, hRBall⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨cA, hcA, mA, N₀A, hAd⟩ := params_admissible_proof CR hCR
  obtain ⟨L, L2, hL0, hL, hL20, hL2⟩ := ec_smooth_bounds_gen ec_theta_contDiff ec_theta_compact
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min cs (1 / 20) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact lt_min hcs (by norm_num)
  have ha1 : a ≤ cs := by rw [ha_def]; exact min_le_left _ _
  have ha2 : a ≤ 1 / 20 := by rw [ha_def]; exact min_le_right _ _
  obtain ⟨N₁pad, hN₁pad⟩ := ec_pad_large pad
  obtain ⟨N₁eds, hN₁eds⟩ := ec_N0_large Cf
  obtain ⟨N₁ehe, hN₁ehe⟩ := ec_N1_large
  obtain ⟨N₁W, hN₁W⟩ := ec_W_large
  have hK1 : 0 ≤ (m₀ : ℝ) * (48 * (L2 + 2 * L) + 4 * L * Cr) := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL0) hCr.le
    linarith
  obtain ⟨N₁K, hN₁K⟩ := cc_pow_eventually (a / 2) ((m₀ : ℝ) * (48 * (L2 + 2 * L) + 4 * L * Cr)) (half_pos ha)
  refine ⟨a / 2, half_pos ha, N₀s + N₀r + N₀A + N₁K + N₁pad + N₁eds + N₁ehe + N₁W + 4, ?_⟩
  intro f N hN hN2 D hz hD H hH n t hP
  have hNs : N₀s ≤ N := by omega
  have hNr : N₀r ≤ N := by omega
  have hNA : N₀A ≤ N := by omega
  have hNK : N₁K ≤ N := by omega
  have hNpad : N₁pad ≤ N := by omega
  have hNeds : N₁eds ≤ N := by omega
  have hNehe : N₁ehe ≤ N := by omega
  have hNW : N₁W ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hPhys := hD.physical
  have hC : ChaosData T pad Cf cf f := hD.data
  have hpadpos : 0 < pad := hC.pad_pos
  have hpad : D.tf < pad := lt_of_le_of_lt hPhys.range.2 (hN₁pad N hNpad hpadpos)
  have hlik : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hk0 : 0 ≤ D.k := le_trans hlik.le hD.k_low
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hRB := hRBall f hC N hNr hN2 D hPhys hD.m₀_eq hD.k_low hD.k_up hD.ref hD.force H hH
  have hA : D.par.Admissible N cA CR mA := (hAd N hNA hN2 D.β hPhys.beta D.k hD.k_low hD.k_up).1
  have hL3 : 3 ≤ logScale N ^ 2 := by
    have h2 := ec_logScale_two hN4
    nlinarith
  have hR : 2 * sc eWr N ≤ logScale N ^ 1 * D.par.Rflat N := by
    rw [pow_one]
    have h1 := hN₁W N hNW hN2
    have h2 := ec_Rflat_ge D.β D.k N (by omega)
    have h4 : 0 ≤ D.par.Rflat N := le_trans (ec_sc_nonneg _ N) h2
    have h3 : 1 ≤ logScale N := by linarith [ec_logScale_two hN4]
    calc 2 * sc eWr N ≤ sc eW N := h1
      _ ≤ D.par.Rflat N := h2
      _ ≤ logScale N * D.par.Rflat N := le_mul_of_one_le_left h4 h3
  have hN0 := hN₁eds N hNeds hN2
  have hN1 := hN₁ehe N hNehe hN2
  -- the count of the encounter entries
  have hcount := ec_count hL0 hL20 hL hL2 hH hPhys hpad hC hRB hN2 hN0 hN1 hA hL3 hR hP
  obtain ⟨hsp, -⟩ := hsN f N hNs hN2 D hz hD H hH n t hP
  -- the exterior impulse
  have hEx := hRB.exterior n t hP.1 hP.2.1
  have hextB : 0 ≤ H.extB D t := by
    unfold Entries.extB
    exact intervalIntegral.integral_nonneg hP.1.2.1 fun u _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j
  have hE : H.extB D t ≤ Cr * (2 * (D.k * sc eH N)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (show D.k * sc eH N + H.Y D t ≤ 2 * (D.k * sc eH N) by linarith [hP.2.2]) hCr.le
    have hextU : 0 ≤ H.extU D n t := by
      unfold Entries.extU
      exact intervalIntegral.integral_nonneg hP.1.2.1 fun u _ =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j
    linarith
  have hL2' : 0 ≤ 2 * L / sc eWr N := div_nonneg (by linarith) (ec_sc_nonneg _ N)
  have hW : 0 < sc eWr N := ec_sc_pos _ N (by omega)
  -- the exterior term is `o(k)`
  have hext' : 2 * L / sc eWr N * H.extB D t ≤ 4 * L * Cr * D.k * (N : ℝ) ^ (-a) := by
    have h1 := mul_le_mul_of_nonneg_left hE hL2'
    have h2 : 2 * L / sc eWr N * (Cr * (2 * (D.k * sc eH N))) = 4 * L * Cr * D.k * sc (eH - eWr) N := by
      rw [ec_sc_split eH eWr N (by omega)]
      field_simp
      ring
    have h3a : sc (eH - eWr) N ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num [eH, eWr, eta])
    have h3b : (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ (N : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have h3 : sc (eH - eWr) N ≤ (N : ℝ) ^ (-a) := h3a.trans h3b
    have hc4 : 0 ≤ 4 * L * Cr * D.k := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) hCr.le) hk0
    calc 2 * L / sc eWr N * H.extB D t ≤ 2 * L / sc eWr N * (Cr * (2 * (D.k * sc eH N))) := h1
      _ = 4 * L * Cr * D.k * sc (eH - eWr) N := h2
      _ ≤ 4 * L * Cr * D.k * (N : ℝ) ^ (-a) := mul_le_mul_of_nonneg_left h3 hc4
  -- the sparse term is `o(k)`
  have hsp' : Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t (logScale N ^ 1 * D.par.Rflat N) ≤
      (N : ℝ) ^ (-a) * D.k := by
    refine hsp.trans (mul_le_mul_of_nonneg_right ?_ hk0)
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hcard : (((Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α)).card : ℝ) ≤
      (48 * (L2 + 2 * L) + 4 * L * Cr) * ((N : ℝ) ^ (-a) * D.k) := by
    have h48 : 48 * (L2 + 2 * L) * Sparse.sparseSum D.ζ D.par (H.before D n) (H.entry D) D.γ t
        (logScale N ^ 1 * D.par.Rflat N) ≤ 48 * (L2 + 2 * L) * ((N : ℝ) ^ (-a) * D.k) :=
      mul_le_mul_of_nonneg_left hsp' (by linarith)
    nlinarith
  -- the entries of the encounter rule
  have hent := ec_entered_card hH hD.ref.size n
  have hq : 0 < (N : ℝ) ^ (-(a / 2)) := Real.rpow_pos_of_pos hNpos _
  have hqq : (N : ℝ) ^ (-a) = (N : ℝ) ^ (-(a / 2)) * (N : ℝ) ^ (-(a / 2)) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hKq : ((m₀ : ℝ) * (48 * (L2 + 2 * L) + 4 * L * Cr)) * (N : ℝ) ^ (-(a / 2)) ≤ 1 := by
    have h1 : (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (-(a / 2)) = 1 := by
      rw [← Real.rpow_add hNpos]
      norm_num
    calc ((m₀ : ℝ) * (48 * (L2 + 2 * L) + 4 * L * Cr)) * (N : ℝ) ^ (-(a / 2))
        ≤ (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (-(a / 2)) := mul_le_mul_of_nonneg_right (hN₁K N hNK) hq.le
      _ = 1 := h1
  calc ((H.enteredBy D (H.ByEncounter D) n).card : ℝ)
      ≤ (m₀ : ℝ) * (((Finset.range (min n H.len)).filter (fun α => H.ByEncounter D α)).card : ℝ) := hent
    _ ≤ (m₀ : ℝ) * ((48 * (L2 + 2 * L) + 4 * L * Cr) * ((N : ℝ) ^ (-a) * D.k)) :=
        mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
    _ = (((m₀ : ℝ) * (48 * (L2 + 2 * L) + 4 * L * Cr)) * (N : ℝ) ^ (-(a / 2))) *
          ((N : ℝ) ^ (-(a / 2)) * D.k) := by rw [hqq]; ring
    _ ≤ 1 * ((N : ℝ) ^ (-(a / 2)) * D.k) :=
        mul_le_mul_of_nonneg_right hKq (mul_nonneg hq.le hk0)
    _ = (N : ℝ) ^ (-(a / 2)) * D.k := one_mul _

end ChaosF.Proofs
