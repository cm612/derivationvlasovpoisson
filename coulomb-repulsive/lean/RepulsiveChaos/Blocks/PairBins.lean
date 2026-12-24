module
public import RepulsiveChaos.Blocks.Pair
public import RepulsiveChaos.Blocks.Partner
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Infra.Flow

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

/-- The work integrand's absolute inner product is continuous on a window inside the block. -/
lemma work_K_contOn {N : ℕ} {T pad C c : ℝ} (b : PhysicalBlock N) (hf : RepulsiveData T pad C c b.f)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N) (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i j : Fin N)
    (a v : ℝ) (hsub : Icc a v ⊆ Icc 0 b.len) (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    ContinuousOn (fun u : ℝ => |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|) (Icc a v) := by
  have hcont : Continuous (blockPath b) := (blockPath_regular b hg).1
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hcf : Continuous (coreForce (coreRadius b.δ N) b.σ) := (coreForce_bound hε hσ0 hσ1).1
  have hpi : ∀ k : Fin N, Continuous (fun u => blockPath b u k) := fun k => (continuous_apply k).comp hcont
  have hpos : ∀ k : Fin N, Continuous (fun u => (blockPath b u k).1) := fun k => continuous_fst.comp (hpi k)
  have hdiff : Continuous (fun u : ℝ => (blockPath b u i).1 - (blockPath b u j).1) := (hpos i).sub (hpos j)
  have hFc : Continuous (fun u : ℝ => charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u j).1)) :=
    (continuous_const_smul (charge N)).comp (hcf.comp hdiff)
  have hF : ContinuousOn (fun u : ℝ => charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u j).1)) (Icc a v) := hFc.continuousOn
  have hSc : ∀ k : Fin N, ContinuousOn (fun u : ℝ => score b.f (b.t₀ + u) (blockPath b u k)) (Icc a v) := by
    intro k
    have hmap : Continuous (fun u : ℝ => (b.t₀ + u, blockPath b u k)) :=
      (continuous_const.add continuous_id).prodMk (hpi k)
    have hmaps : MapsTo (fun u : ℝ => (b.t₀ + u, blockPath b u k)) (Icc a v)
        (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun u hu => ⟨ht u (hsub hu), mem_univ _⟩
    have hc := ContinuousOn.comp (g := fun p : ℝ × Phase => score b.f p.1 p.2)
      (f := fun u : ℝ => (b.t₀ + u, blockPath b u k)) (tp_score_continuousOn hf) hmap.continuousOn hmaps
    exact hc
  have hin : ContinuousOn (fun u : ℝ => inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u j).1))
      (score b.f (b.t₀ + u) (blockPath b u i) - score b.f (b.t₀ + u) (blockPath b u j))) (Icc a v) :=
    ContinuousOn.inner hF ((hSc i).sub (hSc j))
  exact continuous_abs.comp_continuousOn hin

/-- The work integrand restricted to one label `j` (with the launch-group and distance conditions)
is integrable on a window inside the block. -/
lemma work_ind_integrable {N : ℕ} {T pad C c : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hf : RepulsiveData T pad C c b.f) (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i j : Fin N) (a v : ℝ) (hsub : Icc a v ⊆ Icc 0 b.len)
    (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) (Icc a v) := by
  have hK : IntegrableOn (fun u : ℝ => |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|) (Icc a v) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (work_K_contOn b hf hg hN1 hσ0 hσ1 i j a v hsub ht)
  have hset : MeasurableSet {u : ℝ | i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N} :=
    (measurableSet_mem_blockActive b es i).compl.inter
      ((measurableSet_mem_blockActive b es j).compl.inter
        ((MeasurableSet.const _).inter (measurableSet_le (measurable_pairDist b hN1 hσ0 hσ1 i j) measurable_const)))
  refine (hK.indicator hset).congr_fun ?_ measurableSet_Icc
  intro u _
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

/-- (work, sum over labels) The crossing work of label `i` is at most the sum over labels `j` of the
per-pair work integrals. -/
lemma regular_work_le_sum {N : ℕ} {T pad C c : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hf : RepulsiveData T pad C c b.f) (hg : b.initial ∈ goodInitial b.δ b.σ) (hN1 : 1 ≤ N)
    (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i : Fin N) (a v : ℝ) (hsub : Icc a v ⊆ Icc 0 b.len)
    (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    regularCrossWork b es a v i ≤ ∑ j : Fin N, ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0 := by
  have hint : ∀ j : Fin N, IntegrableOn (fun u : ℝ => if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) (Icc a v) :=
    fun j => work_ind_integrable b es hf hg hN1 hσ0 hσ1 i j a v hsub ht
  have hHnn : ∀ u j, 0 ≤ (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) := by
    intro u j
    by_cases hc : i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N
    · rw [if_pos hc]; exact abs_nonneg _
    · rw [if_neg hc]
  have hpt : ∀ u : ℝ, (if i ∈ blockActive b es u then (0:ℝ) else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|) ≤
      ∑ j : Fin N, (if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) := by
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
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|) := by
    intro u
    split_ifs
    · exact le_refl _
    · exact Finset.sum_nonneg (fun j _ => abs_nonneg _)
  unfold regularCrossWork
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hLnn)
    (integrable_finsetSum _ (fun j _ => hint j)) (Filter.Eventually.of_forall hpt)

/-- (work, one label) Per-label work bound: the work of label `j` against `i` is at most the bin
constant of its speed bin (if it is a candidate), or the tail constant `C4 · 8 s²/N`. -/
lemma work_cover_j {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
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
    (C4 : ℝ) (hC4 : 0 ≤ C4) (T0 pad0 : ℝ)
    (hsc : ∀ t ∈ paddedWindow T0 pad0, ∀ z z' : Phase,
      ‖score b.f t z - score b.f t z'‖ ≤ C4 * min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖))
    (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T0 pad0) (j : Fin N) :
    (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) ≤
      (∑ m ∈ Finset.range Mb, if j ∈ C m then
          C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
            (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) else 0) +
        (if j ∈ T then C4 * (8*(scatterS b.δ N)^2/(N:ℝ)) else 0) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hs0 : 0 ≤ (scatterS b.δ N)^2 := sq_nonneg _
  have hGnn : 0 ≤ groupRadius N := by
    unfold groupRadius logScale spacingD
    have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hterm : ∀ U X : ℝ, 0 < U → 0 ≤ X →
      0 ≤ C4 * min 1 (groupRadius N + X + U/4) * (8*(scatterS b.δ N)^2/U) := fun U X hU hX =>
    mul_nonneg (mul_nonneg hC4 (le_min zero_le_one (by linarith))) (div_nonneg (mul_nonneg (by norm_num) hs0) hU.le)
  have hbin_nn : ∀ m : ℕ, 0 ≤ (if j ∈ C m then
      C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
        (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) else 0) := by
    intro m
    split_ifs
    · exact hterm _ _ (mul_pos (pow_pos two_pos m) hW)
        (mul_nonneg (by norm_num) (mul_pos (pow_pos two_pos m) hW).le)
    · exact le_refl _
  have hRHS0 : 0 ≤ (∑ m ∈ Finset.range Mb, if j ∈ C m then
          C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
            (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) else 0) +
        (if j ∈ T then C4 * (8*(scatterS b.δ N)^2/(N:ℝ)) else 0) := by
    refine add_nonneg (Finset.sum_nonneg (fun m _ => hbin_nn m)) ?_
    split_ifs
    · exact mul_nonneg hC4 (div_nonneg (mul_nonneg (by norm_num) hs0) hNpos.le)
    · exact le_refl _
  have hpW : ∀ U X : ℝ, 0 < U → bumpW b.δ N ≤ U → U ≤ pairSpeed (blockInitial b) i j →
      pairSpeed (blockInitial b) i j ≤ X →
      (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          pairDist (blockPath b u) i j ≤ groupRadius N then
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) ≤
        C4 * min 1 (groupRadius N + X + U/4) * (8*(scatterS b.δ N)^2/U) := fun U X hU hWU hUs hsX =>
    pair_window_work b es hg hes hlen hσ0 hσ1 hN i j a v U X C4 T0 pad0 ha hav hv hU hUs hsX
      (le_trans hWs hWU) hC4 hsc ht
  by_cases hsl : sameLaunchGroup b.δ (blockInitial b) i j
  · have h0 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
        (fun u _ => if_neg (fun h => h.2.2.1 hsl))]
      simp
    rw [h0]; exact hRHS0
  · have heq : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) =
        ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          pairDist (blockPath b u) i j ≤ groupRadius N then
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      simp only [hsl, not_false_eq_true, true_and]
    rw [heq]
    by_cases hex : ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N
    · obtain ⟨u0, hu0, hcond⟩ := hex
      have hsW : bumpW b.δ N < pairSpeed (blockInitial b) i j :=
        hRC1 u0 ⟨le_trans ha.1 hu0.1, le_trans hu0.2 hv⟩ i j hcond.1 hcond.2.1 hsl hcond.2.2
      by_cases hTb : (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i j
      · have hTmem : j ∈ T := (hT j).2 ⟨hsl, hTb, u0, hu0, hcond⟩
        have hUpos : 0 < (2:ℝ)^Mb * bumpW b.δ N := mul_pos (pow_pos two_pos Mb) hW
        have hb := hpW ((2:ℝ)^Mb * bumpW b.δ N) (pairSpeed (blockInitial b) i j) hUpos
          (le_mul_of_one_le_left hW.le (one_le_pow₀ (by norm_num))) hTb le_rfl
        have hmin : C4 * min 1 (groupRadius N + pairSpeed (blockInitial b) i j + (2:ℝ)^Mb * bumpW b.δ N / 4) *
            (8*(scatterS b.δ N)^2/((2:ℝ)^Mb * bumpW b.δ N)) ≤ C4 * (8*(scatterS b.δ N)^2/(N:ℝ)) := by
          calc C4 * min 1 (groupRadius N + pairSpeed (blockInitial b) i j + (2:ℝ)^Mb * bumpW b.δ N / 4) *
                (8*(scatterS b.δ N)^2/((2:ℝ)^Mb * bumpW b.δ N))
              ≤ C4 * 1 * (8*(scatterS b.δ N)^2/((2:ℝ)^Mb * bumpW b.δ N)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hC4)
                  (div_nonneg (mul_nonneg (by norm_num) hs0) hUpos.le)
            _ ≤ C4 * (8*(scatterS b.δ N)^2/(N:ℝ)) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hs0) hNpos hM) hC4
        rw [if_pos hTmem]
        have hsumnn : 0 ≤ ∑ m ∈ Finset.range Mb, if j ∈ C m then
            C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
              (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) else 0 :=
          Finset.sum_nonneg (fun m _ => hbin_nn m)
        linarith [hb, hmin, hsumnn]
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
        have hb := hpW ((2:ℝ)^m * bumpW b.δ N) (2*((2:ℝ)^m * bumpW b.δ N)) hUm hWm hmlo hmhi'.le
        have h1 := Finset.single_le_sum (f := fun m' => if j ∈ C m' then
          C4 * min 1 (groupRadius N + 2*((2:ℝ)^m' * bumpW b.δ N) + (2:ℝ)^m' * bumpW b.δ N / 4) *
            (8*(scatterS b.δ N)^2/((2:ℝ)^m' * bumpW b.δ N)) else 0)
          (fun m' _ => hbin_nn m') (Finset.mem_range.2 hm)
        rw [if_pos hjC] at h1
        have hR2 : 0 ≤ (if j ∈ T then C4 * (8*(scatterS b.δ N)^2/(N:ℝ)) else 0) := by
          split_ifs
          · exact mul_nonneg hC4 (div_nonneg (mul_nonneg (by norm_num) hs0) hNpos.le)
          · exact le_refl _
        linarith [hb, h1, hR2]
    · have h0 : (∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
          pairDist (blockPath b u) i j ≤ groupRadius N then
          |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
          (fun u hu => if_neg (fun h => hex ⟨u, hu, h.1, h.2.1, h.2.2⟩))]
        simp
      rw [h0]; exact hRHS0

/-- (work, sum over bins) The crossing work of label `i` on `[a,v]` is at most the sum over the speed
bins `U_m = 2^m W`, `m < Mb`, of (count bound) × (per-pair work bound), plus `C4 · 8 s²`. -/
theorem work_bins_bound {N : ℕ} {T0 pad0 Cd cd : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hf : RepulsiveData T0 pad0 Cd cd b.f) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hes : EntryTraceValid b es) (hlen : b.len ≤ blockH N)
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
    (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hsc : ∀ t ∈ paddedWindow T0 pad0, ∀ z z' : Phase,
      ‖score b.f t z - score b.f t z'‖ ≤ C4 * min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖))
    (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T0 pad0)
    (CR : ℝ) (hCR : 0 ≤ CR)
    (hcount : ∀ m ∈ Finset.range Mb, ((C m).card : ℝ) ≤
      CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N)) :
    regularCrossWork b es a v i ≤
      (∑ m ∈ Finset.range Mb, CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N) *
        (C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
          (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)))) + C4 * (8*(scatterS b.δ N)^2) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hs0 : 0 ≤ (scatterS b.δ N)^2 := sq_nonneg _
  have hGnn : 0 ≤ groupRadius N := by
    unfold groupRadius logScale spacingD
    have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hsub : Icc a v ⊆ Icc 0 b.len := fun u hu => ⟨le_trans ha.1 hu.1, le_trans hu.2 hv⟩
  have hBnn : ∀ m : ℕ, 0 ≤ C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
      (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)) := by
    intro m
    have hU := mul_pos (pow_pos two_pos m) hW
    exact mul_nonneg (mul_nonneg hC4 (le_min zero_le_one (by linarith)))
      (div_nonneg (mul_nonneg (by norm_num) hs0) hU.le)
  have h1 := regular_work_le_sum b es hf hg hN1 hσ0 hσ1 i a v hsub ht
  have h2 := sum_bins_le Mb (fun j => ∫ u in Icc a v, if i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
        |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
          (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))| else 0)
      (fun m => C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
        (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N))) C (C4 * (8*(scatterS b.δ N)^2/(N:ℝ))) T
      (fun j => work_cover_j b es hg hes hlen hσ0 hσ1 hN i a v ha hav hv hWs hRC1 Mb hM C T hC hT
        C4 hC4 T0 pad0 hsc ht j)
  have h3 : (∑ m ∈ Finset.range Mb, ((C m).card : ℝ) *
      (C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
        (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N)))) ≤
      ∑ m ∈ Finset.range Mb, CR * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N) *
        (C4 * min 1 (groupRadius N + 2*((2:ℝ)^m * bumpW b.δ N) + (2:ℝ)^m * bumpW b.δ N / 4) *
          (8*(scatterS b.δ N)^2/((2:ℝ)^m * bumpW b.δ N))) :=
    Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (hcount m hm) (hBnn m))
  have hTN : ((T.card : ℕ) : ℝ) ≤ (N:ℝ) := by
    have := Finset.card_le_univ T
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h4 : ((T.card : ℕ) : ℝ) * (C4 * (8*(scatterS b.δ N)^2/(N:ℝ))) ≤ C4 * (8*(scatterS b.δ N)^2) := by
    calc ((T.card : ℕ) : ℝ) * (C4 * (8*(scatterS b.δ N)^2/(N:ℝ)))
        ≤ (N:ℝ) * (C4 * (8*(scatterS b.δ N)^2/(N:ℝ))) :=
          mul_le_mul_of_nonneg_right hTN (mul_nonneg hC4 (div_nonneg (mul_nonneg (by norm_num) hs0) hNpos.le))
      _ = C4 * (8*(scatterS b.δ N)^2) := by field_simp
  refine le_trans h1 (le_trans h2 ?_)
  linarith [h3, h4]

/-- Geometric bin sum: `∑_{m<M} 1/(2^m W) ≤ 2/W`. -/
lemma geom_inv_bin (W : ℝ) (hW : 0 < W) (Mb : ℕ) :
    ∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m * W) ≤ 2/W := by
  have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1/2:ℝ)^m = 2 - 2*(1/2)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hterm : ∀ m : ℕ, 1/((2:ℝ)^m * W) = (1/2:ℝ)^m * (1/W) := by
    intro m
    rw [div_pow, one_pow]
    field_simp
  rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_mul, hgeom]
  have h0 : (0:ℝ) ≤ (1/2)^Mb := by positivity
  have h1 : (2 - 2*(1/2:ℝ)^Mb) * (1/W) ≤ 2 * (1/W) :=
    mul_le_mul_of_nonneg_right (by linarith) (one_div_pos.mpr hW).le
  calc (2 - 2*(1/2:ℝ)^Mb) * (1/W) ≤ 2 * (1/W) := h1
    _ = 2/W := by ring

/-- Impulse bin arithmetic: the bin sum plus the tail is at most `(48 C_R + 8) L⁴ s² (W⁻¹ + (v-a)/G)`. -/
theorem impulse_arith (CR W G L s2 vma : ℝ) (Mb : ℕ) (hW : 0 < W) (hWle : W ≤ 1) (hG : 0 < G)
    (hL : 1 ≤ L) (hMb : (Mb:ℝ) ≤ 6*L) (hCR : 0 ≤ CR) (hs : 0 ≤ s2) (hva : 0 ≤ vma) :
    (∑ m ∈ Finset.range Mb, CR*L^3*(1+vma*((2:ℝ)^m*W)/G)*(8*s2/((2:ℝ)^m*W))) + 8*s2 ≤
      (48*CR+8)*L^4*s2*(W⁻¹+vma/G) := by
  have hU : ∀ m : ℕ, 0 < (2:ℝ)^m * W := fun m => mul_pos (pow_pos two_pos m) hW
  have hterm : ∀ m : ℕ, CR*L^3*(1+vma*((2:ℝ)^m*W)/G)*(8*s2/((2:ℝ)^m*W)) =
      (8*CR*L^3*s2) * (1/((2:ℝ)^m*W) + vma/G) := by
    intro m
    have hne := (hU m).ne'
    have hGne : G ≠ 0 := hG.ne'
    field_simp
  have hsum_eq : (∑ m ∈ Finset.range Mb, CR*L^3*(1+vma*((2:ℝ)^m*W)/G)*(8*s2/((2:ℝ)^m*W))) =
      8*CR*L^3*s2 * ((∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W)) + (Mb:ℝ)*(vma/G)) := by
    rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq]
  have hX : ∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W) ≤ 2/W := geom_inv_bin W hW Mb
  have hMv : (Mb:ℝ)*(vma/G) ≤ 6*L*(vma/G) := mul_le_mul_of_nonneg_right hMb (div_nonneg hva hG.le)
  have hinner : (∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W)) + (Mb:ℝ)*(vma/G) ≤ 2/W + 6*L*(vma/G) :=
    add_le_add hX hMv
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hpref : 0 ≤ 8*CR*L^3*s2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR) (pow_nonneg hL0 3)) hs
  have step1 : 8*CR*L^3*s2 * ((∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W)) + (Mb:ℝ)*(vma/G)) ≤
      8*CR*L^3*s2*(2/W + 6*L*(vma/G)) := mul_le_mul_of_nonneg_left hinner hpref
  have hWi : 1 ≤ W⁻¹ := by
    rw [← one_div, le_div_iff₀ hW]; linarith
  have hL3 : L^3 ≤ L^4 := by
    have h3 := pow_nonneg hL0 3
    calc L^3 = L^3 * 1 := (mul_one _).symm
      _ ≤ L^3 * L := mul_le_mul_of_nonneg_left hL h3
      _ = L^4 := by ring
  have hL4 : 1 ≤ L^4 := one_le_pow₀ hL
  have hLW : 1 ≤ L^4 * W⁻¹ := by nlinarith
  have hy : 0 ≤ vma/G := div_nonneg hva hG.le
  have ha1 : 0 ≤ CR*s2*W⁻¹*(L^4-L^3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCR hs) (by linarith)) (by linarith)
  have ha2 : 0 ≤ CR*s2*W⁻¹*L^4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hCR hs) (by linarith)) (by linarith)
  have hb1 : 0 ≤ s2*(L^4*W⁻¹-1) := mul_nonneg hs (by linarith)
  have hc1 : 0 ≤ L^4*s2*(vma/G) := mul_nonneg (mul_nonneg (by linarith) hs) hy
  have key : (48*CR+8)*L^4*s2*(W⁻¹+vma/G) = 8*CR*L^3*s2*(2/W + 6*L*(vma/G)) + 8*s2 +
      (16*(CR*s2*W⁻¹*(L^4-L^3)) + 32*(CR*s2*W⁻¹*L^4) + 8*(s2*(L^4*W⁻¹-1)) + 8*(L^4*s2*(vma/G))) := by
    field_simp
    ring
  rw [key]
  linarith [step1, ha1, ha2, hb1, hc1]

/-- Work bin arithmetic for one bin: the bin term is at most `8 C4 C_R s² L³ (G/U + 9/4 + vma/G)`. -/
lemma work_bin_term (CR C4 G U L s2 vma : ℝ) (hU : 0 < U) (hG : 0 < G) (hL : 0 ≤ L)
    (hCR : 0 ≤ CR) (hC4 : 0 ≤ C4) (hs : 0 ≤ s2) (hva : 0 ≤ vma) :
    CR*L^3*(1+vma*U/G)*(C4*min 1 (G+2*U+U/4)*(8*s2/U)) ≤
      8*CR*C4*s2*L^3*(G/U + 9/4 + vma/G) := by
  have hK : 0 ≤ 8*CR*C4*s2*L^3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR) hC4) hs) (pow_nonneg hL 3)
  have hmm1 : min 1 (G+2*U+U/4) ≤ 1 := min_le_left _ _
  have hmm0 : 0 ≤ min 1 (G+2*U+U/4) := le_min zero_le_one (by linarith)
  have e1 : CR*L^3*(1+vma*U/G)*(C4*min 1 (G+2*U+U/4)*(8*s2/U)) =
      8*CR*C4*s2*L^3*(min 1 (G+2*U+U/4)/U + min 1 (G+2*U+U/4)*(vma/G)) := by
    field_simp
  have e2 : min 1 (G+2*U+U/4)/U ≤ G/U + 9/4 := by
    have h := div_le_div_of_nonneg_right (min_le_right 1 (G+2*U+U/4)) hU.le
    have e : (G+2*U+U/4)/U = G/U + 9/4 := by field_simp; ring
    linarith
  have e3 : min 1 (G+2*U+U/4)*(vma/G) ≤ vma/G :=
    mul_le_of_le_one_left (div_nonneg hva hG.le) hmm1
  rw [e1]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/-- Work bin arithmetic: the bin sum plus the tail is at most `(128 C_R + 8) C4 L⁴ s² (1 + (v-a)/G)`. -/
theorem work_arith (CR C4 W G L s2 vma : ℝ) (Mb : ℕ) (hW : 0 < W) (hWle : W ≤ 1) (hG : 0 < G)
    (hGW : G ≤ W) (hL : 1 ≤ L) (hMb : (Mb:ℝ) ≤ 6*L) (hCR : 0 ≤ CR) (hC4 : 0 ≤ C4) (hs : 0 ≤ s2)
    (hva : 0 ≤ vma) :
    (∑ m ∈ Finset.range Mb, CR*L^3*(1+vma*((2:ℝ)^m*W)/G)*
        (C4*min 1 (G+2*((2:ℝ)^m*W)+((2:ℝ)^m*W)/4)*(8*s2/((2:ℝ)^m*W)))) + C4*(8*s2) ≤
      (128*CR+8)*C4*L^4*s2*(1+vma/G) := by
  have hU : ∀ m : ℕ, 0 < (2:ℝ)^m * W := fun m => mul_pos (pow_pos two_pos m) hW
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hbin := fun m : ℕ => work_bin_term CR C4 G ((2:ℝ)^m*W) L s2 vma (hU m) hG hL0 hCR hC4 hs hva
  have hsumle := Finset.sum_le_sum (fun m (_ : m ∈ Finset.range Mb) => hbin m)
  have hGs : ∑ m ∈ Finset.range Mb, G/((2:ℝ)^m*W) ≤ 2 := by
    have e : ∑ m ∈ Finset.range Mb, G/((2:ℝ)^m*W) = G * ∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [e]
    have hgW : G/W ≤ 1 := (div_le_one hW).2 hGW
    calc G * ∑ m ∈ Finset.range Mb, 1/((2:ℝ)^m*W) ≤ G * (2/W) :=
          mul_le_mul_of_nonneg_left (geom_inv_bin W hW Mb) hG.le
      _ = 2*(G/W) := by ring
      _ ≤ 2 := by linarith
  have hsplit : ∑ m ∈ Finset.range Mb, (G/((2:ℝ)^m*W) + 9/4 + vma/G) =
      (∑ m ∈ Finset.range Mb, G/((2:ℝ)^m*W)) + (Mb:ℝ)*(9/4 + vma/G) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hK : 0 ≤ 8*CR*C4*s2*L^3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR) hC4) hs) (pow_nonneg hL0 3)
  have hMb2 : (Mb:ℝ)*(9/4 + vma/G) ≤ 6*L*(9/4 + vma/G) :=
    mul_le_mul_of_nonneg_right hMb (by linarith [div_nonneg hva hG.le])
  have hA : (∑ m ∈ Finset.range Mb, CR*L^3*(1+vma*((2:ℝ)^m*W)/G)*
        (C4*min 1 (G+2*((2:ℝ)^m*W)+((2:ℝ)^m*W)/4)*(8*s2/((2:ℝ)^m*W)))) ≤
      8*CR*C4*s2*L^3*(2 + 6*L*(9/4 + vma/G)) := by
    refine le_trans hsumle ?_
    have hs2 : ∑ m ∈ Finset.range Mb, (G/((2:ℝ)^m*W) + 9/4 + vma/G) ≤ 2 + 6*L*(9/4 + vma/G) := by
      rw [hsplit]; linarith
    calc ∑ m ∈ Finset.range Mb, 8*CR*C4*s2*L^3*(G/((2:ℝ)^m*W) + 9/4 + vma/G)
        = 8*CR*C4*s2*L^3*(∑ m ∈ Finset.range Mb, (G/((2:ℝ)^m*W) + 9/4 + vma/G)) := by
          rw [Finset.mul_sum]
      _ ≤ 8*CR*C4*s2*L^3*(2 + 6*L*(9/4 + vma/G)) := mul_le_mul_of_nonneg_left hs2 hK
  have hB : 8*CR*C4*s2*L^3*(2 + 6*L*(9/4 + vma/G)) ≤ 128*CR*C4*s2*L^4*(1+vma/G) := by
    have hin : 2 + 6*L*(9/4 + vma/G) ≤ 16*L*(1+vma/G) := by
      have hy : 0 ≤ L*(vma/G) := mul_nonneg hL0 (div_nonneg hva hG.le)
      nlinarith
    have e : 128*CR*C4*s2*L^4*(1+vma/G) = 8*CR*C4*s2*L^3*(16*L*(1+vma/G)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hin hK
  have hC : C4*(8*s2) ≤ 8*C4*s2*L^4*(1+vma/G) := by
    have hL4 : 1 ≤ L^4 := one_le_pow₀ hL
    have hy1 : 1 ≤ 1 + vma/G := by linarith [div_nonneg hva hG.le]
    have hCs : 0 ≤ C4*s2 := mul_nonneg hC4 hs
    have h8 : C4*(8*s2) = 8*(C4*s2) := by ring
    have hpos : 0 ≤ 8*(C4*s2) := by linarith
    calc C4*(8*s2) = 8*(C4*s2) := h8
      _ ≤ 8*(C4*s2)*L^4*(1+vma/G) := by
          have : 8*(C4*s2) ≤ 8*(C4*s2)*L^4 := le_mul_of_one_le_right hpos hL4
          have := mul_le_mul_of_nonneg_right this (by linarith : (0:ℝ) ≤ 1 + vma/G)
          have hy1' : 8*(C4*s2)*1 ≤ 8*(C4*s2)*(1+vma/G) := mul_le_mul_of_nonneg_left hy1 hpos
          nlinarith
      _ = 8*C4*s2*L^4*(1+vma/G) := by ring
  have hid : (128*CR+8)*C4*L^4*s2*(1+vma/G) = 128*CR*C4*s2*L^4*(1+vma/G) + 8*C4*s2*L^4*(1+vma/G) := by
    ring
  linarith [hA, hB, hC, hid]

end RepulsiveChaos
