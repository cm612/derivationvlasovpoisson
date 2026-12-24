module
public import RepulsiveChaos.Blocks.Pair
public import RepulsiveChaos.Blocks.Partner

/-! Summation over speed bins for the crossing impulse and work (RC6 pieces). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Generic summation: a per-label bound by bin and tail terms sums to bin counts times bin constants. -/
lemma sum_bins_le {N : ℕ} (M : ℕ) (g : Fin N → ℝ) (B : ℕ → ℝ) (C : ℕ → Finset (Fin N)) (T' : ℝ)
    (T : Finset (Fin N))
    (hcover : ∀ j, g j ≤ (∑ m ∈ Finset.range M, if j ∈ C m then B m else 0) + (if j ∈ T then T' else 0)) :
    ∑ j, g j ≤ (∑ m ∈ Finset.range M, ((C m).card : ℝ) * B m) + (T.card : ℝ) * T' := by
  have hsum_ite : ∀ (D : Finset (Fin N)) (c : ℝ), ∑ j, (if j ∈ D then c else 0) = (D.card : ℝ) * c := by
    intro D c
    rw [← Finset.sum_filter]
    have hD : Finset.univ.filter (fun j => j ∈ D) = D := by ext; simp
    rw [hD, Finset.sum_const, nsmul_eq_mul]
  calc ∑ j, g j ≤ ∑ j, ((∑ m ∈ Finset.range M, if j ∈ C m then B m else 0) + (if j ∈ T then T' else 0)) :=
        Finset.sum_le_sum (fun j _ => hcover j)
    _ = (∑ m ∈ Finset.range M, ∑ j, if j ∈ C m then B m else 0) + ∑ j, (if j ∈ T then T' else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = (∑ m ∈ Finset.range M, ((C m).card : ℝ) * B m) + (T.card : ℝ) * T' := by
        rw [hsum_ite T T']
        congr 1
        exact Finset.sum_congr rfl (fun m _ => hsum_ite (C m) (B m))

/-- Dyadic covering: a speed in `[W, 2^M W)` lies in some bin `[2^m W, 2^(m+1) W)`, `m < M`. -/
lemma bin_cover (W s : ℝ) (hW : 0 < W) (M : ℕ) (h1 : W ≤ s) (h2 : s < (2:ℝ)^M * W) :
    ∃ m, m < M ∧ (2:ℝ)^m * W ≤ s ∧ s < (2:ℝ)^(m+1) * W := by
  induction M with
  | zero => norm_num at h2; linarith
  | succ n ih =>
    by_cases hs : s < (2:ℝ)^n * W
    · obtain ⟨m, hm, h⟩ := ih hs
      exact ⟨m, by omega, h⟩
    · push_neg at hs
      refine ⟨n, Nat.lt_succ_self n, hs, ?_⟩
      have e : (2:ℝ)^(n+1) * W = 2 * ((2:ℝ)^n * W) := by ring
      have e2 : (2:ℝ)^(n+1) = 2 * (2:ℝ)^n := by ring
      rw [e2] at h2 ⊢
      linarith

/-- The both-inactive pair force is integrable on any window starting at `a ≥ 0`. -/
lemma pair_ind_integrable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN1 : 1 ≤ N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i j : Fin N) (a v : ℝ) (ha0 : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a v) := by
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hFm : Measurable (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    physicalPairForce_measurable b hN1 hσ0 hσ1 i j
  have hFb : ∀ u, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j ∧
      physicalPairForce b.δ b.σ (blockPath b u) i j ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    fun u => physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (by unfold charge; positivity) (Real.rpow_nonneg hε.le _)
  have hSm : MeasurableSet {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u} :=
    (measurableSet_mem_blockActive b es i).compl.inter (measurableSet_mem_blockActive b es j).compl
  have hPm : Measurable (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) :=
    Measurable.ite hSm hFm measurable_const
  have hPb : ∀ u, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ∧
      (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) := by
    intro u
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u
    · rw [if_pos hc]; exact hFb u
    · rw [if_neg hc]; exact ⟨le_refl _, hK0⟩
  exact (integrableOn_of_meas_bdd hPm (fun u => (hPb u).1) (fun u => (hPb u).2) v).mono_set
    (Icc_subset_Icc ha0 le_rfl)

/-- (impulse, one label) The per-label impulse of a label `j` against `i`, restricted to bins.
For each `j`, the integral is at most the bin constant of its speed bin (if it is a candidate),
or the tail constant `8 s²/N` (if its speed is at least `2^Mb W ≥ N`). -/
lemma impulse_cover_j {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (hN : 2 ≤ N) (i : Fin N) (a v : ℝ)
    (ha : a ∈ Icc 0 b.len) (hav : a ≤ v) (hv : v ≤ b.len)
    (hWs : 8 * (b.C₀ * blockH N) ≤ bumpW b.δ N)
    (hRC1 : ∀ u ∈ Icc 0 b.len, ∀ i j : Fin N, i ∉ blockActive b es u → j ∉ blockActive b es u →
      ¬ sameLaunchGroup b.δ (blockInitial b) i j → pairDist (blockPath b u) i j ≤ groupRadius N →
      bumpW b.δ N < pairSpeed (blockInitial b) i j)
    (Mb : ℕ) (hM : (N:ℝ) ≤ (2:ℝ)^Mb * bumpW b.δ N)
    (C : ℕ → Finset (Fin N)) (T : Finset (Fin N))
    (hC : ∀ m k, k ∈ C m ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^m * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        pairSpeed (blockInitial b) i k < 2*((2:ℝ)^m * bumpW b.δ N) ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N))
    (hT : ∀ k, k ∈ T ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N))
    (j : Fin N) :
    (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤
      (∑ m ∈ Finset.range Mb, if j ∈ C m then 8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N) else 0) +
        (if j ∈ T then 8*(scatterS b.δ N)^2/(N:ℝ) else 0) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hs0 : 0 ≤ (scatterS b.δ N)^2 := sq_nonneg _
  have hB : ∀ U : ℝ, 0 < U → 0 ≤ 8*(scatterS b.δ N)^2/U :=
    fun U hU => div_nonneg (mul_nonneg (by norm_num) hs0) hU.le
  have hRHS0 : 0 ≤ (∑ m ∈ Finset.range Mb, if j ∈ C m then 8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N) else 0) +
        (if j ∈ T then 8*(scatterS b.δ N)^2/(N:ℝ) else 0) := by
    refine add_nonneg (Finset.sum_nonneg (fun m _ => ?_)) ?_
    · split_ifs
      · exact hB _ (mul_pos (pow_pos two_pos m) hW)
      · exact le_refl _
    · split_ifs
      · exact hB _ hNpos
      · exact le_refl _
  -- pair bound for a bin constant `U` with `W ≤ U ≤ speed`
  have hpair : ∀ U : ℝ, 0 < U → bumpW b.δ N ≤ U → U ≤ pairSpeed (blockInitial b) i j →
      (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ 8*(scatterS b.δ N)^2/U := by
    intro U hU hWU hUs
    have hsmallU : 8 * (b.C₀ * blockH N) ≤ U := le_trans hWs hWU
    have hint := pair_ind_integrable b es hN1 hσ0 hσ1 i j a v ha.1
    have hnn : ∀ u : ℝ, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := by
      intro u
      by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N
      · rw [if_pos hc]; exact physicalPairForce_nonneg _ _ _ _ _
      · rw [if_neg hc]
    have hle : ∀ u : ℝ, (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := by
      intro u
      by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N
      · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1⟩]
      · rw [if_neg hc]
        by_cases hS : i ∉ blockActive b es u ∧ j ∉ blockActive b es u
        · rw [if_pos hS]; exact physicalPairForce_nonneg _ _ _ _ _
        · rw [if_neg hS]
    have hstep1 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤
        ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hint (Filter.Eventually.of_forall hle)
    exact hstep1.trans (pair_window_impulse b es hg hes hlen hσ0 hσ1 hN i j a v U ha hav hv hU hUs hsmallU)
  have hsumnn : 0 ≤ (∑ m ∈ Finset.range Mb, if j ∈ C m then 8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N) else 0) :=
    Finset.sum_nonneg (fun m _ => by
      split_ifs
      · exact hB _ (mul_pos (pow_pos two_pos m) hW)
      · exact le_refl _)
  by_cases hsl : sameLaunchGroup b.δ (blockInitial b) i j
  · have h0 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
        (fun u _ => if_neg (fun h => h.2.2.1 hsl))]
      simp
    rw [h0]; exact hRHS0
  · by_cases hex : ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N
    · obtain ⟨u0, hu0, hcond⟩ := hex
      have hsW : bumpW b.δ N < pairSpeed (blockInitial b) i j :=
        hRC1 u0 ⟨le_trans ha.1 hu0.1, le_trans hu0.2 hv⟩ i j hcond.1 hcond.2.1 hsl hcond.2.2
      by_cases hTb : (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i j
      · have hTmem : j ∈ T := (hT j).2 ⟨hsl, hTb, u0, hu0, hcond⟩
        have hspos : 0 < pairSpeed (blockInitial b) i j := by linarith
        have hb := hpair (pairSpeed (blockInitial b) i j) hspos hsW.le le_rfl
        have hNs : (N:ℝ) ≤ pairSpeed (blockInitial b) i j := le_trans hM hTb
        have hdiv : 8*(scatterS b.δ N)^2/pairSpeed (blockInitial b) i j ≤ 8*(scatterS b.δ N)^2/(N:ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hs0) hNpos hNs
        have hR1 : (if j ∈ T then 8*(scatterS b.δ N)^2/(N:ℝ) else 0) = 8*(scatterS b.δ N)^2/(N:ℝ) :=
          if_pos hTmem
        linarith
      · push_neg at hTb
        obtain ⟨m, hm, hmlo, hmhi⟩ := bin_cover (bumpW b.δ N) (pairSpeed (blockInitial b) i j) hW Mb
          hsW.le hTb
        have hUm : 0 < (2:ℝ)^m * bumpW b.δ N := mul_pos (pow_pos two_pos m) hW
        have hWm : bumpW b.δ N ≤ (2:ℝ)^m * bumpW b.δ N :=
          le_mul_of_one_le_left hW.le (one_le_pow₀ (by norm_num))
        have hmhi' : pairSpeed (blockInitial b) i j < 2*((2:ℝ)^m * bumpW b.δ N) := by
          have e : (2:ℝ)^(m+1) * bumpW b.δ N = 2*((2:ℝ)^m * bumpW b.δ N) := by ring
          linarith [hmhi, e]
        have hjC : j ∈ C m := (hC m j).2 ⟨hsl, hmlo, hmhi', u0, hu0, hcond⟩
        have hb := hpair ((2:ℝ)^m * bumpW b.δ N) hUm hWm hmlo
        have h1 := Finset.single_le_sum (f := fun m' => if j ∈ C m' then
          8*(scatterS b.δ N)^2/((2:ℝ)^m' * bumpW b.δ N) else 0)
          (fun m' _ => by
            split_ifs
            · exact hB _ (mul_pos (pow_pos two_pos m') hW)
            · exact le_refl _) (Finset.mem_range.2 hm)
        rw [if_pos hjC] at h1
        have hR2 : 0 ≤ (if j ∈ T then 8*(scatterS b.δ N)^2/(N:ℝ) else 0) := by
          split_ifs
          · exact hB _ hNpos
          · exact le_refl _
        linarith
    · have h0 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
          (fun u hu => if_neg (fun h => hex ⟨u, hu, h.1, h.2.1, h.2.2.2⟩))]
        simp
      rw [h0]; exact hRHS0

/-- The per-label indicator with the launch-group and distance conditions is integrable on a window. -/
lemma cross_ind_integrable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN1 : 1 ≤ N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i j : Fin N) (a v : ℝ) (ha0 : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a v) := by
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hFm : Measurable (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    physicalPairForce_measurable b hN1 hσ0 hσ1 i j
  have hFb : ∀ u, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j ∧
      physicalPairForce b.δ b.σ (blockPath b u) i j ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    fun u => physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (by unfold charge; positivity) (Real.rpow_nonneg hε.le _)
  have hset : MeasurableSet {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N} :=
    (measurableSet_mem_blockActive b es i).compl.inter
      ((measurableSet_mem_blockActive b es j).compl.inter
        ((MeasurableSet.const _).inter (measurableSet_le (measurable_pairDist b hN1 hσ0 hσ1 i j) measurable_const)))
  have hPm : Measurable (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
      physicalPairForce b.δ b.σ (blockPath b u) i j else 0) :=
    Measurable.ite hset hFm measurable_const
  have hPb : ∀ u, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ∧
      (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) := by
    intro u
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N
    · rw [if_pos hc]; exact hFb u
    · rw [if_neg hc]; exact ⟨le_refl _, hK0⟩
  exact (integrableOn_of_meas_bdd hPm (fun u => (hPb u).1) (fun u => (hPb u).2) v).mono_set
    (Icc_subset_Icc ha0 le_rfl)

/-- The crossing impulse of label `i` is at most the sum over labels `j` of the per-pair
indicator integrals (the active-`i` part is zero; the sum over the filter is a sum of indicators). -/
lemma regular_impulse_le_sum {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN1 : 1 ≤ N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i : Fin N) (a v : ℝ) (ha0 : 0 ≤ a) :
    regularCrossImpulse b es a v i ≤ ∑ j : Fin N, ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0 := by
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hHnn : ∀ u j, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := by
    intro u j
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N
    · rw [if_pos hc]; exact physicalPairForce_nonneg _ _ _ _ _
    · simp only [if_neg hc, le_refl]
  have hint : ∀ j : Fin N, IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) (Icc a v) :=
    fun j => cross_ind_integrable b es hN1 hσ0 hσ1 i j a v ha0
  have hpt : ∀ u : ℝ, (if i ∈ blockActive b es u then (0:ℝ) else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j) ≤
      ∑ j : Fin N, (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0) := by
    intro u
    by_cases hi : i ∈ blockActive b es u
    · rw [if_pos hi]
      exact Finset.sum_nonneg (fun j _ => hHnn u j)
    · rw [if_neg hi, Finset.sum_filter]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hc : j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
          pairDist (blockPath b u) i j ≤ groupRadius N
      · rw [if_pos hc, if_pos ⟨hi, hc⟩]
      · rw [if_neg hc]
        exact hHnn u j
  have hLnn : ∀ u : ℝ, 0 ≤ (if i ∈ blockActive b es u then (0:ℝ) else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j) := by
    intro u
    split_ifs
    · exact le_refl _
    · exact Finset.sum_nonneg (fun j _ => physicalPairForce_nonneg _ _ _ _ _)
  unfold regularCrossImpulse
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hLnn)
    (integrable_finsetSum _ (fun j _ => hint j)) (Filter.Eventually.of_forall hpt)

/-- (impulse, RC6 sum over bins) The crossing impulse of label `i` on `[a,v]` is at most the sum over
the finitely many speed bins `U_m = 2^m W`, `m < Mb`, of (count bound) × (pair bound), plus the tail
`8 s²` (labels of speed at least `2^Mb W ≥ N`, each contributing at most `8 s²/N`). -/
theorem impulse_bins_bound {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (hN : 2 ≤ N) (i : Fin N) (a v : ℝ)
    (ha : a ∈ Icc 0 b.len) (hav : a ≤ v) (hv : v ≤ b.len)
    (hWs : 8 * (b.C₀ * blockH N) ≤ bumpW b.δ N)
    (hRC1 : ∀ u ∈ Icc 0 b.len, ∀ i j : Fin N, i ∉ blockActive b es u → j ∉ blockActive b es u →
      ¬ sameLaunchGroup b.δ (blockInitial b) i j → pairDist (blockPath b u) i j ≤ groupRadius N →
      bumpW b.δ N < pairSpeed (blockInitial b) i j)
    (Mb : ℕ) (hM : (N:ℝ) ≤ (2:ℝ)^Mb * bumpW b.δ N)
    (C : ℕ → Finset (Fin N)) (T : Finset (Fin N))
    (hC : ∀ m k, k ∈ C m ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^m * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        pairSpeed (blockInitial b) i k < 2*((2:ℝ)^m * bumpW b.δ N) ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N))
    (hT : ∀ k, k ∈ T ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N))
    (CR : ℝ) (hCR : 0 ≤ CR)
    (hcount : ∀ m ∈ Finset.range Mb, ((C m).card : ℝ) ≤
      CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N)) :
    regularCrossImpulse b es a v i ≤
      (∑ m ∈ Finset.range Mb, CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N) *
        (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N))) + 8*(scatterS b.δ N)^2 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hs0 : 0 ≤ (scatterS b.δ N)^2 := sq_nonneg _
  have hB : ∀ m : ℕ, 0 ≤ 8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N) := fun m =>
    div_nonneg (mul_nonneg (by norm_num) hs0) (mul_pos (pow_pos two_pos m) hW).le
  have h1 := regular_impulse_le_sum b es hN1 hσ0 hσ1 i a v ha.1
  have h2 := sum_bins_le Mb (fun j => ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i j else 0)
      (fun m => 8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) C (8*(scatterS b.δ N)^2/(N:ℝ)) T
      (fun j => impulse_cover_j b es hg hes hlen hσ0 hσ1 hN i a v ha hav hv hWs hRC1 Mb hM C T hC hT j)
  have h3 : (∑ m ∈ Finset.range Mb, ((C m).card : ℝ) * (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N))) ≤
      ∑ m ∈ Finset.range Mb, CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N) *
        (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) :=
    Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (hcount m hm) (hB m))
  have hTN : ((T.card : ℕ) : ℝ) ≤ (N:ℝ) := by
    have := Finset.card_le_univ T
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : ((T.card : ℕ) : ℝ) * (8*(scatterS b.δ N)^2/(N:ℝ)) ≤ 8*(scatterS b.δ N)^2 := by
    calc ((T.card : ℕ) : ℝ) * (8*(scatterS b.δ N)^2/(N:ℝ)) ≤ (N:ℝ) * (8*(scatterS b.δ N)^2/(N:ℝ)) :=
          mul_le_mul_of_nonneg_right hTN (div_nonneg (mul_nonneg (by norm_num) hs0) hNpos.le)
      _ = 8*(scatterS b.δ N)^2 := by field_simp
  linarith [h1, h2, h3, h4]

end RepulsiveChaos
