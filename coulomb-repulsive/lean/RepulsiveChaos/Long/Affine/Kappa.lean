module
public import RepulsiveChaos.Long.Affine.Energy
public import RepulsiveChaos.Long.Group.Tent

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- `logScale N ≥ 1` for `N ≥ 2`. -/
theorem one_le_logScale_of {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_three
  linarith

/-- Every group of a valid family has height unit at least one (large `N`). -/
theorem group_unit_ge_one {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (K : GroupKey) (hK : K ∈ groupKeys p a H s fam)
    (hbig : 64 * (logScale p.N) ^ 12 ≤ (p.N:ℝ) ^ p.delta) :
    1 ≤ heightUnit K.scale := by
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hK
  obtain ⟨h1, h2, -⟩ := centre_tent_facts p a ha H s hH hs fam K q hq
  have h8 := tentHeight_large_of p a ha H s hH hs (fam.centre q).time (fam.centre q).anchor hbig
  have hL1 := one_le_logScale_of ha.valid.1
  have hL2 : 1 ≤ (logScale p.N) ^ 2 := one_le_pow₀ hL1
  linarith

/-- The cells of a group at scale `j` lie in `[0, H s / cellLength]`. -/
theorem group_cell_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) (hU : 1 ≤ heightUnit K.scale) :
    0 ≤ K.cell ∧ ((K.cell:ℝ) + 1) * cellLength (heightUnit K.scale) ≤ H * s := by
  have hcell := group_cell_extended p a ha H s rho fam hfam K hK
  have hUpos : 0 < heightUnit K.scale := by linarith
  have hL : 0 < cellLength (heightUnit K.scale) := by
    unfold cellLength longTheta; positivity
  have hr : ((K.cell:ℝ) + 1) * cellLength (heightUnit K.scale) + 3 * heightUnit K.scale ∈
      Icc (0:ℝ) (H * s) := by
    apply hcell
    unfold longCellExtended
    exact right_mem_Icc.mpr (by nlinarith)
  have hl : (K.cell:ℝ) * cellLength (heightUnit K.scale) - 3 * heightUnit K.scale ∈
      Icc (0:ℝ) (H * s) := by
    apply hcell
    unfold longCellExtended
    exact left_mem_Icc.mpr (by nlinarith)
  have hc0 : (0:ℝ) ≤ K.cell := by
    by_contra h
    push_neg at h
    nlinarith [hl.1]
  refine ⟨?_, ?_⟩
  · exact_mod_cast hc0
  · linarith [hr.2]

/-- Elementary budget: `κ H T ≤ 8` and `κ ≤ 1` for `κ = N^{-10(D+1)}`. -/
theorem kappa_budget (N D H T : ℝ) (hN : 1 ≤ N) (hD : 0 < D) (hH0 : 0 ≤ H) (hT0 : 0 ≤ T)
    (hHb : H ≤ 8 * N ^ D) (hTb : T ≤ N ^ D) :
    N ^ (-10 * (D + 1)) ≤ 1 ∧ N ^ (-10 * (D + 1)) * (H * T) ≤ 8 := by
  have hN0 : 0 < N := by linarith
  have hexp : -10 * (D + 1) ≤ 0 := by linarith
  have h1 : N ^ (-10 * (D + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN hexp
  have hNDn : 0 ≤ N ^ D := Real.rpow_nonneg hN0.le D
  have hHT : H * T ≤ 8 * N ^ D * N ^ D :=
    mul_le_mul hHb hTb hT0 (by linarith)
  have hk : 0 ≤ N ^ (-10 * (D + 1)) := Real.rpow_nonneg hN0.le _
  have h2 : N ^ (-10 * (D + 1)) * (H * T) ≤ N ^ (-10 * (D + 1)) * (8 * N ^ D * N ^ D) :=
    mul_le_mul_of_nonneg_left hHT hk
  have e : N ^ (-10 * (D + 1)) * (8 * N ^ D * N ^ D)
      = 8 * N ^ ((-10 * (D + 1)) + (D + D)) := by
    rw [Real.rpow_add hN0 (-10 * (D + 1)) (D + D), Real.rpow_add hN0 D D]; ring
  have hexp2 : (-10 * (D + 1)) + (D + D) ≤ 0 := by linarith
  have h3 : N ^ ((-10 * (D + 1)) + (D + D)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN hexp2
  exact ⟨h1, by nlinarith⟩

/-- AC6: the kappa terms of the group costs at one scale, summed over groups and frames,
are bounded by `C k`. -/
theorem group_kappa_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ (F : Finset Frame) (j : ℤ),
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ F,
        groupChi p a H s fam K b * (((groupLabels p a H s fam K).card : ℝ) *
          (metricKappa p / heightUnit K.scale))) ≤ C * p.k := by
  obtain ⟨C5, hC5, N5, h5⟩ := group_chi_frame_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Co, hCo, No, hov⟩ := group_overlap_assembly D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨NL, hNL⟩ := log_pow_domination Delta hDelta
  refine ⟨C5 * Co * 102401, mul_pos (mul_pos hC5 hCo) (by norm_num), max (max N5 No) NL, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam F j
  have hN5 : N5 ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNo : No ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNL' : NL ≤ p.N := le_trans (le_max_right _ _) hN
  have hL' := hL
  unfold LongData at hL'
  obtain ⟨hsd, -, hspeed, hs, -, -⟩ := hL'
  have hspeed2 := hspeed
  have hbig : 64 * (logScale p.N) ^ 12 ≤ (p.N:ℝ) ^ p.delta := by
    rw [hfix.2.1]; exact hNL p.N hNL'
  have hvv := hsd.valid
  unfold StressParams.Valid at hvv
  obtain ⟨hN2, hk1, hT0, -, -, -, -, -, -, hkT, -⟩ := hvv
  have hD' : p.D = D := hfix.1
  rw [hD'] at hkT
  obtain ⟨jH, hHj, hH1, hH8⟩ := hspeed
  rw [hD'] at hH8
  have hN1 : (1:ℝ) ≤ p.N := by
    have : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
    linarith
  have hk1' : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
  have hT_le : p.T ≤ (p.N:ℝ) ^ D := by linarith
  have hHpos : 0 < H := by rw [hHj]; positivity
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ p.T := hs.2
  have hNpos : (0:ℝ) ≤ p.N := by linarith
  obtain ⟨hκ1, hκH⟩ := kappa_budget (p.N:ℝ) D H p.T hN1 hD hHpos.le hT0 hH8 hT_le
  have hκeq : metricKappa p = (p.N:ℝ) ^ (-10 * (D + 1)) := by
    unfold metricKappa; rw [hD']
  have hκ0 : 0 ≤ metricKappa p := by
    rw [hκeq]; exact Real.rpow_nonneg hNpos _
  obtain ⟨S, hS⟩ : ∃ S, S = (groupKeys p a H s fam).filter (fun K => K.scale = j) := ⟨_, rfl⟩
  rw [← hS]
  rcases Finset.eq_empty_or_nonempty S with hSe | ⟨K0, hK0⟩
  · rw [hSe]
    simp only [Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC5.le hCo.le) (by norm_num)) (Nat.cast_nonneg _)
  have hUj : ∀ K ∈ S, heightUnit K.scale = heightUnit j := fun K hK => by
    rw [hS] at hK; rw [(Finset.mem_filter.mp hK).2]
  have hU1 : 1 ≤ heightUnit j := by
    rw [← hUj K0 hK0]
    rw [hS] at hK0
    exact group_unit_ge_one p a hsd H s hspeed2 hs fam K0 (Finset.mem_filter.mp hK0).1 hbig
  obtain ⟨M, hMdef⟩ : ∃ M : ℤ, M = ⌊12800 * (H * s)⌋ := ⟨_, rfl⟩
  have hM0 : (0:ℤ) ≤ M := by
    rw [hMdef]; exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (mul_nonneg hHpos.le hs0))
  have hMle : (M:ℝ) ≤ 12800 * (H * s) := by
    rw [hMdef]; exact Int.floor_le _
  have hcardI : (((Finset.Icc (0:ℤ) M).card : ℕ) : ℝ) = (M:ℝ) + 1 := by
    rw [Int.card_Icc]
    have h0 : (0:ℤ) ≤ M + 1 - 0 := by omega
    have h1 : (((M + 1 - 0).toNat : ℕ) : ℤ) = M + 1 - 0 := Int.toNat_of_nonneg h0
    have h2 : ((((M + 1 - 0).toNat : ℕ) : ℤ) : ℝ) = (M:ℝ) + 1 := by rw [h1]; push_cast; ring
    exact_mod_cast h2
  -- Step 1: factor the kappa term out of the sum over frames
  have step1 : ∑ K ∈ S, ∑ b ∈ F, groupChi p a H s fam K b *
      (((groupLabels p a H s fam K).card : ℝ) * (metricKappa p / heightUnit K.scale))
      = (metricKappa p / heightUnit j) * ∑ K ∈ S,
          (((groupLabels p a H s fam K).card : ℝ) * ∑ b ∈ F, groupChi p a H s fam K b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun K hK => ?_)
    rw [hUj K hK]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  -- Step 2: frame sums bounded by C5
  have step2 : ∑ K ∈ S, (((groupLabels p a H s fam K).card : ℝ) * ∑ b ∈ F, groupChi p a H s fam K b)
      ≤ C5 * ∑ K ∈ S, ((groupLabels p a H s fam K).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun K hK => ?_)
    have hKk : K ∈ groupKeys p a H s fam := (Finset.mem_filter.mp (by rw [← hS]; exact hK)).1
    have hb := h5 p a hfix hN5 full H s rho hL fam hfam K hKk F
    have := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (groupLabels p a H s fam K).card)
    linarith [mul_comm C5 ((groupLabels p a H s fam K).card : ℝ)]
  -- Step 3: counting the labels of groups at scale j
  have hcount : ∀ i : Fin n, ((S.filter (fun K => i ∈ groupLabels p a H s fam K)).card : ℝ)
      ≤ ((M:ℝ) + 1) * Co := by
    intro i
    have hsub : S.filter (fun K => i ∈ groupLabels p a H s fam K) ⊆
        (Finset.Icc (0:ℤ) M).biUnion (fun c => (groupKeys p a H s fam).filter (fun K =>
          K.scale = j ∧ K.cell = c ∧ i ∈ groupLabels p a H s fam K)) := by
      intro K hK
      obtain ⟨hKS, hKi⟩ := Finset.mem_filter.mp hK
      have hKF : K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j) := by
        rw [← hS]; exact hKS
      have hKk : K ∈ groupKeys p a H s fam := (Finset.mem_filter.mp hKF).1
      have hKs : K.scale = j := (Finset.mem_filter.mp hKF).2
      have hUK : 1 ≤ heightUnit K.scale := by rw [hUj K hKS]; exact hU1
      obtain ⟨hc0, hcle⟩ := group_cell_bound p a hsd H s rho fam hfam K hKk hUK
      rw [Finset.mem_biUnion]
      refine ⟨K.cell, ?_, Finset.mem_filter.mpr ⟨hKk, hKs, rfl, hKi⟩⟩
      rw [Finset.mem_Icc]
      refine ⟨hc0, ?_⟩
      rw [hMdef]
      refine Int.le_floor.mpr ?_
      have hLb : 1 / 12800 ≤ cellLength (heightUnit K.scale) := by
        unfold cellLength longTheta; linarith
      have hcpos : (0:ℝ) ≤ (K.cell:ℝ) + 1 := by
        have : (0:ℝ) ≤ K.cell := by exact_mod_cast hc0
        linarith
      have h2 := mul_le_mul_of_nonneg_left hLb hcpos
      linarith
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    push_cast
    refine (Finset.sum_le_sum fun c _ => hov p a hfix hNo full H s rho hL fam hfam j c i).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcardI]
  -- sum over groups of label counts
  have hsw : ∑ K ∈ S, (((groupLabels p a H s fam K).card : ℕ) : ℝ)
      = ∑ i : Fin n, ((S.filter (fun K => i ∈ groupLabels p a H s fam K)).card : ℝ) := by
    have hnat : ∑ K ∈ S, (groupLabels p a H s fam K).card
        = ∑ i : Fin n, (S.filter (fun K => i ∈ groupLabels p a H s fam K)).card := by
      calc ∑ K ∈ S, (groupLabels p a H s fam K).card
          = ∑ K ∈ S, ∑ i : Fin n, (if i ∈ groupLabels p a H s fam K then 1 else 0) := by
            refine Finset.sum_congr rfl (fun K _ => ?_)
            rw [Finset.sum_boole]
            congr 1
            ext i
            simp
        _ = ∑ i : Fin n, ∑ K ∈ S, (if i ∈ groupLabels p a H s fam K then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, (S.filter (fun K => i ∈ groupLabels p a H s fam K)).card := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [Finset.sum_boole]
    rw [← Nat.cast_sum, hnat]
    push_cast
    rfl
  have hsumR : ∑ K ∈ S, ((groupLabels p a H s fam K).card : ℝ)
      ≤ (n:ℝ) * (((M:ℝ) + 1) * Co) := by
    have : ∑ K ∈ S, ((groupLabels p a H s fam K).card : ℝ)
        = ∑ i : Fin n, ((S.filter (fun K => i ∈ groupLabels p a H s fam K)).card : ℝ) := by
      rw [← hsw]
    rw [this]
    calc ∑ i : Fin n, ((S.filter (fun K => i ∈ groupLabels p a H s fam K)).card : ℝ)
        ≤ ∑ _i : Fin n, (((M:ℝ) + 1) * Co) := Finset.sum_le_sum (fun i _ => hcount i)
      _ = (n:ℝ) * (((M:ℝ) + 1) * Co) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- numerical bound on kappa times the cell count
  have hHs : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hsT hHpos.le
  have hκR : metricKappa p * (12800 * (H * s) + 1) ≤ 102401 := by
    rw [hκeq]
    have h1 : (p.N:ℝ) ^ (-10 * (D + 1)) * (H * p.T) ≤ 8 := hκH
    have h2 : (p.N:ℝ) ^ (-10 * (D + 1)) * (H * s) ≤ (p.N:ℝ) ^ (-10 * (D + 1)) * (H * p.T) :=
      mul_le_mul_of_nonneg_left hHs (Real.rpow_nonneg hNpos _)
    nlinarith
  have hnk : (n:ℝ) ≤ (p.k:ℝ) := by exact_mod_cast hsd.count
  have hX : ∑ K ∈ S, (((groupLabels p a H s fam K).card : ℝ) * ∑ b ∈ F, groupChi p a H s fam K b)
      ≤ C5 * ((n:ℝ) * (((M:ℝ) + 1) * Co)) :=
    step2.trans (mul_le_mul_of_nonneg_left hsumR hC5.le)
  have hMR : (M:ℝ) + 1 ≤ 12800 * (H * s) + 1 := by linarith
  have hY : C5 * ((n:ℝ) * (((M:ℝ) + 1) * Co)) ≤ C5 * ((n:ℝ) * ((12800 * (H * s) + 1) * Co)) := by
    apply mul_le_mul_of_nonneg_left _ hC5.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hMR hCo.le
  have hY0 : 0 ≤ C5 * ((n:ℝ) * ((12800 * (H * s) + 1) * Co)) := by
    have : 0 ≤ 12800 * (H * s) + 1 := by nlinarith [mul_nonneg hHpos.le hs0]
    positivity
  have hdivκ : 0 ≤ metricKappa p / heightUnit j := div_nonneg hκ0 (by linarith)
  rw [step1]
  calc (metricKappa p / heightUnit j) * ∑ K ∈ S,
          (((groupLabels p a H s fam K).card : ℝ) * ∑ b ∈ F, groupChi p a H s fam K b)
      ≤ (metricKappa p / heightUnit j) * (C5 * ((n:ℝ) * ((12800 * (H * s) + 1) * Co))) :=
        mul_le_mul_of_nonneg_left (hX.trans hY) hdivκ
    _ ≤ metricKappa p * (C5 * ((n:ℝ) * ((12800 * (H * s) + 1) * Co))) :=
        mul_le_mul_of_nonneg_right (div_le_self hκ0 hU1) hY0
    _ = (C5 * Co) * ((n:ℝ) * (metricKappa p * (12800 * (H * s) + 1))) := by ring
    _ ≤ (C5 * Co) * ((n:ℝ) * 102401) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκR (Nat.cast_nonneg _))
          (mul_nonneg hC5.le hCo.le)
    _ ≤ (C5 * Co * 102401) * (p.k:ℝ) := by
        have h := mul_le_mul_of_nonneg_left hnk (mul_nonneg hC5.le hCo.le)
        nlinarith

end RepulsiveChaos
