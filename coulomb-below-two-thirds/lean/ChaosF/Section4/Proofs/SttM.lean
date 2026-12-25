module

public import ChaosF.Section4.Proofs.SttMA
public import ChaosF.Section4.Proofs.FdiffInnerTests
public import ChaosF.Section4.Proofs.FdiffNearPosBound
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.FrameNearTested
public import ChaosF.Section4.Proofs.PriceImpulseMean
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.FdiffInnerGrid

/-! # `signed_to_triple`: the mean share `stt_MeanPiece` (P3)

The mean term `stt_tMean` is bounded on every list by the mean-share bound `|w| ≤ 2 Cf q h²` (`fdiff_mean_share`),
the shared kernel bound `stt_Hbound_int`, the dwell bound `ratio_pair_dwell` for the near pairs and the far rows of
`fdiff_inner_tests` for the far pairs. No pruning is needed. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

/-- The algebra of a near pair: `K X ≤ c h² L⁴ b²/u` from `X ≤ 16 b/r`, `q = b r u` and `u ≤ 2L²`. -/
theorem stt_near_alg (K X b r u q h c L : ℝ) (hc : 0 ≤ c) (hK : K = c * (2 * q * h ^ 2))
    (hX : X ≤ 16 * (b / r)) (hr : 0 < r) (hu : 0 < u) (hu2 : u ≤ 2 * L ^ 2) (hq : q = b * (r * u)) (hK0 : 0 ≤ K) :
    K * X ≤ (128 * c * h ^ 2 * L ^ 4) * (b ^ 2 / u) := by
  have hqb : q * b / r = b ^ 2 * u := by
    rw [hq]; field_simp
  have e1 : K * (16 * (b / r)) = 32 * c * h ^ 2 * (q * b / r) := by rw [hK]; ring
  have e2 : b ^ 2 * u ≤ 4 * L ^ 4 * (b ^ 2 / u) := by
    have e : b ^ 2 * u = (b ^ 2 / u) * u ^ 2 := by field_simp
    have h4 : u ^ 2 ≤ 4 * L ^ 4 := by
      calc u ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hu.le hu2 2
        _ = 4 * L ^ 4 := by ring
    rw [e]
    calc (b ^ 2 / u) * u ^ 2 ≤ (b ^ 2 / u) * (4 * L ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (div_nonneg (sq_nonneg _) hu.le)
      _ = 4 * L ^ 4 * (b ^ 2 / u) := by ring
  have hc2 : 0 ≤ 32 * c * h ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)
  calc K * X ≤ K * (16 * (b / r)) := mul_le_mul_of_nonneg_left hX hK0
    _ = 32 * c * h ^ 2 * (b ^ 2 * u) := by rw [e1, hqb]
    _ ≤ 32 * c * h ^ 2 * (4 * L ^ 4 * (b ^ 2 / u)) := mul_le_mul_of_nonneg_left e2 hc2
    _ = (128 * c * h ^ 2 * L ^ 4) * (b ^ 2 / u) := by ring

/-- **P3**, the mean share: deterministic, with the far rows of `fdiff_inner_tests`. -/
theorem stt_meanPiece (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    stt_MeanPiece χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE hET _ _ _ => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE _ _ _ _ => (hCf hE.data.C_pos).elim⟩⟩
  obtain ⟨C₁, C₂, hC₁, hC₂, k₁, k₂, N₁, hTest⟩ := fdiff_inner_tests χ hχ T pad Cf cf a ha Cl ml
  obtain ⟨n_dw, hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨C_H, hC_H, n_H, hH⟩ := stt_Hbound_int χ hχ pad Cf cf
  obtain ⟨n_part, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 4 + ml + k₁ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = C_H * Cf * (128 * (|Cl| + 1) + 2 * (C₁ + 1)) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact mul_nonneg (mul_nonneg hC_H.le hCf.le) (by linarith [abs_nonneg Cl])
  obtain ⟨n_pol, hpol⟩ := RepulsiveChaos.polylog_le_rpow (1 / 10 : ℝ) G (by norm_num) e hG0
  refine ⟨|Cl| + 1, by positivity, ml, 16, fun C' m' => ⟨1 / 10, by norm_num,
    max (max n_dw n_H) (max (max N₁ n_pol) (max n_part 2)), fun E hE hET N hN hN2 => ?_⟩⟩
  have hN_dw : n_dw ≤ N := by omega
  have hN_H : n_H ≤ N := by omega
  have hN_1 : N₁ ≤ N := by omega
  have hN_pol : n_pol ≤ N := by omega
  have hN_part : n_part ≤ N := by omega
  have hTE := hTest E hE hET N hN_1 hN2
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  obtain ⟨hε, _, _⟩ := price_core_range E hE hN2
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hqN : charge N * N = 1 := by unfold charge; field_simp
  have hNη : 0 ≤ powScale 1 N := by unfold powScale; positivity
  refine frame_tested_map hTE (fun te hte Z hZ hAll => ?_)
  have hte' : te ∈ obsMesh T N := hET ▸ hte
  intro R hR j hj I S₀ S hl
  have hlen := (hpart N hN_part).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.start
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.order
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.stop
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hI : I.Inner := ⟨rfl, rfl⟩
  have hh : 0 < I.h := by change 0 < scH N; unfold scH powScale; positivity
  have hd : 0 < I.d := by change 0 < scd N; unfold scd powScale; positivity
  have hdp : 0 < dPlus I.h N := by
    unfold dPlus; exact Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hdh : dPlus I.h N ≤ I.h := by
    change dPlus (scH N) N ≤ scH N
    have h4 : (N:ℝ) * scH N = (N:ℝ) ^ (1 + (-260880) * eta) := by
      rw [Real.rpow_add hn, Real.rpow_one]; unfold scH powScale; norm_num
    unfold dPlus
    rw [h4, ← Real.rpow_mul hn.le]
    unfold scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpS : powScale 1 N = (N:ℝ) ^ eta := by unfold powScale; simp
  have hIh : I.h = scH N := rfl
  refine ⟨S, subset_refl _, stt_isList_mono I Z (by
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cl]) (pow_nonneg (show (0:ℝ) ≤ logScale N by linarith) _))
    (by change 0 ≤ likelihoodScale N + ((I.touched Z).card : ℝ); exact add_nonneg (Real.rpow_nonneg hn.le _) (Nat.cast_nonneg _)) hl.target,
    fun back S' hS' _ => ?_⟩
  have hS₀' : S' ⊆ S₀ := hS'.trans hl.sub
  have hP := (hl.prices back).1
  set Y : Config N := Z (I.from' back) with hY
  have hspeed : ∀ i ∈ S₀, ‖(Y i).2‖ ≤ logScale N ^ 2 := fun i hi => hP.speed i hi
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C_H * powScale 1 N * (2 * Cf * charge N * I.h ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg hC_H.le hNη) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf.le) hq) (sq_nonneg _))
  have hpu_nn : ∀ i j, 0 ≤ I.pu E back (Y i) (Y j) := fun i j => by
    unfold Step.pu; exact le_max_of_le_left (norm_nonneg _)
  have hBn : ∀ i j, 0 ≤ I.Bker E back (dPlus I.h N) (Y i) (Y j) := fun i j => by
    unfold Step.Bker
    exact mul_nonneg (div_nonneg hq hh.le)
      (intervalIntegral.integral_nonneg ht'.order fun u _ => inv_nonneg.2 (pow_nonneg (le_trans hdp.le (le_max_left _ _)) 3))
  obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i j, F i j = K * ∫ t in I.a..I.b,
      charge N / (max (E.ε N) ‖(I.path E back t (Y i)).1 - (I.path E back t (Y j)).1‖) ^ 3 :=
    ⟨fun i j => K * ∫ t in I.a..I.b, charge N / (max (E.ε N) ‖(I.path E back t (Y i)).1 - (I.path E back t (Y j)).1‖) ^ 3,
      fun _ _ => rfl⟩
  -- the mean share of each pair
  have hpair : ∀ i j : Fin N, |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
      (I.path E back t (Y i)) (I.path E back t (Y j)) (stt_duh I back (stt_Fmean E Z I back i) t)| ≤ F i j := by
    intro i j
    have hFc : ContinuousOn (stt_Fmean E Z I back i) (Icc I.a I.b) :=
      (show ContinuousOn (fun _ : ℝ => ((N:ℝ) - 1)⁻¹) (Icc I.a I.b) from continuousOn_const).smul
        (pointwise_field_cont hE I ht' back Z i)
    have hw := stt_duh_cont I ht' back (stt_Fmean E Z I back i) hFc
    have hb := hH E hE N hN_H I ht' Z back i j (stt_duh I back (stt_Fmean E Z I back i)) hw
      (fun _ => 2 * Cf * charge N * I.h ^ 2) continuousOn_const
      (fun t ht₁ => fdiff_mean_share I E Z hE ht' hN2 hh back t ht₁ i)
    beta_reduce at hb
    rw [intervalIntegral.integral_const_mul] at hb
    rw [hF, hK]
    refine hb.trans_eq ?_
    ring
  have hmain : |stt_tMean χ N E Z I back S'| ≤ ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j := by
    simp only [stt_tMean, stt_sumH]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hpair i j))
  have hsplit : ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j =
      ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Y i) (Y j)), F i j +
      ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Y i) (Y j)), F i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  -- the near pairs
  have hnearpt : ∀ i ∈ S₀, ∀ j ∈ S₀, I.near E back (Y i) (Y j) → F i j ≤
      (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
        (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) := by
    intro i hi j hj hn
    have hn' : I.pr E back (Y i) (Y j) ≤ dPlus I.h N := hn
    have hD : ∫ v in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.path E back v (Y i)).1 - (I.path E back v (Y j)).1‖) ^ 2 ≤
        16 * I.pb E back (Y i) (Y j) :=
      (hdwell N hN_dw hN2 I (Or.inl hI) E hE ht' back (Y i) (Y j) (hspeed i hi) (hspeed j hj)).1
    have hX := stt_near_X I E back (Y i) (Y j) ht' hε hq
      (stt_dist_cont hE I ht' Z back i j (E.ε N)) hD
    have hr : 0 < I.pr E back (Y i) (Y j) := lt_of_lt_of_le hε (stt_pr_bounds I E back (Y i) (Y j) hε ht'.order).1
    have hu_def : I.pu E back (Y i) (Y j) = max ‖(Y i).2 - (Y j).2‖ (I.pr E back (Y i) (Y j) / I.h) := rfl
    have hu_pos : 0 < I.pu E back (Y i) (Y j) := by
      rw [hu_def]; exact lt_of_lt_of_le (div_pos hr hh) (le_max_right _ _)
    have hu_le : I.pu E back (Y i) (Y j) ≤ 2 * logScale N ^ 2 := by
      rw [hu_def]
      refine max_le ?_ ?_
      · calc ‖(Y i).2 - (Y j).2‖ ≤ ‖(Y i).2‖ + ‖(Y j).2‖ := norm_sub_le _ _
          _ ≤ 2 * logScale N ^ 2 := by linarith [hspeed i hi, hspeed j hj]
      · have h1 : I.pr E back (Y i) (Y j) / I.h ≤ 1 := (div_le_one hh).2 (hn'.trans hdh)
        nlinarith
    have hqe : charge N = I.pb E back (Y i) (Y j) * (I.pr E back (Y i) (Y j) * I.pu E back (Y i) (Y j)) := by
      have := hr.ne'
      have := hu_pos.ne'
      unfold Step.pb
      field_simp
    rw [hF]
    have key := stt_near_alg K _ (I.pb E back (Y i) (Y j)) (I.pr E back (Y i) (Y j)) (I.pu E back (Y i) (Y j))
      (charge N) (I.h) (C_H * powScale 1 N * Cf) (logScale N) (mul_nonneg (mul_nonneg hC_H.le hNη) hCf.le)
      (by rw [hK]; ring) hX hr hu_pos hu_le hqe hK0
    exact key
  have hNpart : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Y i) (Y j)), F i j ≤
      (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) * ((|Cl| + 1) * logScale N ^ ml * I.h) := by
    have hc₁ : 0 ≤ 128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC_H.le hNη) hCf.le)) (sq_nonneg _))
        (pow_nonneg (show (0:ℝ) ≤ logScale N by linarith) _)
    have hg : ∀ i j, 0 ≤ (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
        (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) := fun i j =>
      mul_nonneg hc₁ (div_nonneg (sq_nonneg _) (hpu_nn i j))
    have h1 : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Y i) (Y j)), F i j ≤
        ∑ i ∈ S₀, ∑ j ∈ (S₀.erase i).filter (fun j => I.near E back (Y i) (Y j)),
          (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
            (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) := by
      have hpw : ∀ i ∈ S', ∀ j ∈ (S'.erase i).filter (fun j => I.near E back (Y i) (Y j)),
          F i j ≤ (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
            (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) := by
        intro i hi j hj
        obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        exact hnearpt i (hS₀' hi) j (hS₀' (mem_of_mem_erase hj1)) hj2
      have hsub : ∀ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Y i) (Y j)), F i j ≤
          ∑ j ∈ (S₀.erase i).filter (fun j => I.near E back (Y i) (Y j)),
            (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
              (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) := by
        intro i hi
        refine (sum_le_sum (hpw i hi)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (erase_subset_erase i hS₀')) fun j _ _ => hg i j
      exact (sum_le_sum hsub).trans (sum_le_sum_of_subset_of_nonneg hS₀' fun i _ _ => sum_nonneg fun j _ => hg i j)
    have h2 : ∑ i ∈ S₀, ∑ j ∈ (S₀.erase i).filter (fun j => I.near E back (Y i) (Y j)),
          (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
            (I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j)) =
        (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) *
          ∑ i ∈ S₀, ∑ j ∈ (S₀.erase i).filter (fun j => I.near E back (Y i) (Y j)),
            I.pb E back (Y i) (Y j) ^ 2 / I.pu E back (Y i) (Y j) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have h3 : Cl * logScale N ^ ml * I.h ≤ (|Cl| + 1) * logScale N ^ ml * I.h := by
      have := mul_le_mul_of_nonneg_right (show Cl ≤ |Cl| + 1 by linarith [le_abs_self Cl])
        (show 0 ≤ logScale N ^ ml * I.h from mul_nonneg (pow_nonneg (show (0:ℝ) ≤ logScale N by linarith) _) hh.le)
      linarith
    have h4 := hP.sum₁
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ (128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4) * ((Cl * logScale N ^ ml) * I.h) :=
          mul_le_mul_of_nonneg_left h4 hc₁
      _ ≤ _ := by
          have h5 := mul_le_mul_of_nonneg_left h3 hc₁
          linarith
  -- the far pairs
  have hFfpt : ∀ i ∈ S₀, ∀ j ∈ S₀, ¬ I.near E back (Y i) (Y j) →
      F i j ≤ (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) := by
    intro i hi j hj hn
    have hn' : ¬ (I.pr E back (Y i) (Y j) ≤ dPlus I.h N) := hn
    have hlt : dPlus I.h N < I.pr E back (Y i) (Y j) := not_le.1 hn'
    have hX := stt_far_X I E back (Y i) (Y j) ht' hε hq hh hdp hlt
      (stt_dist_cont hE I ht' Z back i j (E.ε N)) (stt_dist_cont hE I ht' Z back i j (dPlus I.h N))
    rw [hF]
    exact (mul_le_mul_of_nonneg_left hX hK0).trans_eq (by ring)
  have hnnF : ∀ i j, 0 ≤ (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) := fun i j =>
    mul_nonneg (mul_nonneg hK0 hh.le) (hBn i j)
  have hFfar : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Y i) (Y j)), F i j ≤
      ∑ i ∈ S₀, ∑ j ∈ S₀.erase i, (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) := by
    have hpw : ∀ i ∈ S', ∀ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Y i) (Y j)),
        F i j ≤ (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) := by
      intro i hi j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      exact hFfpt i (hS₀' hi) j (hS₀' (mem_of_mem_erase hj1)) hj2
    have hsub : ∀ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Y i) (Y j)), F i j ≤
        ∑ j ∈ S₀.erase i, (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) := by
      intro i hi
      refine (sum_le_sum (hpw i hi)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset_erase i hS₀'))
        fun j _ _ => hnnF i j
    exact (sum_le_sum hsub).trans (sum_le_sum_of_subset_of_nonneg hS₀' fun i _ _ => sum_nonneg fun j _ => hnnF i j)
  -- the far rows and the Cauchy-Schwarz bound
  have hrowc := stt_row_cond I E hE ht' hh hd back Z S₀ (Cl * logScale N ^ ml)
    (fun i hi => (hl.source.rows i hi).2 back)
  have hFT := (hAll R j hj back).1 S₀ hrowc
  have hcardS : (S₀.card : ℝ) ≤ N := by
    have : S₀.card ≤ N := by simpa using Finset.card_le_univ S₀
    exact_mod_cast this
  have hX0 : ∑ i ∈ S₀, ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j) ≤
      (N:ℝ) * (C₁ * logScale N ^ k₁ + 1) := by
    have hCS := sq_sum_le_card_mul_sum_sq (s := S₀)
      (f := fun i => ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j))
    have hsq : (∑ i ∈ S₀, ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j)) ^ 2 ≤
        (N:ℝ) ^ 2 * (C₁ * logScale N ^ k₁) := by
      calc (∑ i ∈ S₀, ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j)) ^ 2
          ≤ (S₀.card : ℝ) * ∑ i ∈ S₀, (∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j)) ^ 2 := hCS
        _ ≤ (N:ℝ) * (C₁ * logScale N ^ k₁ * N) :=
          mul_le_mul hcardS hFT (sum_nonneg fun i _ => sq_nonneg _)
            hn.le
        _ = (N:ℝ) ^ 2 * (C₁ * logScale N ^ k₁) := by ring
    exact stt_sq_aux (sum_nonneg fun i _ => sum_nonneg fun j _ => hBn i j) hn.le
      (mul_nonneg hC₁.le (pow_nonneg (show (0:ℝ) ≤ logScale N by linarith) _)) hsq
  have hFfar' : ∑ i ∈ S₀, ∑ j ∈ S₀.erase i, (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) ≤
      (K * I.h) * ((N:ℝ) * (C₁ * logScale N ^ k₁ + 1)) := by
    have e : ∑ i ∈ S₀, ∑ j ∈ S₀.erase i, (K * I.h) * I.Bker E back (dPlus I.h N) (Y i) (Y j) =
        (K * I.h) * ∑ i ∈ S₀, ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Y i) (Y j) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [e]
    exact mul_le_mul_of_nonneg_left hX0 (mul_nonneg hK0 hh.le)
  have hE1 : 128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4 * ((|Cl| + 1) * logScale N ^ ml * I.h) +
      (K * I.h) * ((N:ℝ) * (C₁ * logScale N ^ k₁ + 1)) =
      C_H * Cf * powScale 1 N * I.h ^ 3 *
        (128 * (|Cl| + 1) * (logScale N ^ 4 * logScale N ^ ml) + 2 * (C₁ * logScale N ^ k₁ + 1)) := by
    rw [hK]
    linear_combination (2 * C_H * powScale 1 N * Cf * I.h ^ 3 * (C₁ * logScale N ^ k₁ + 1)) * hqN
  have hL4 : logScale N ^ 4 * logScale N ^ ml ≤ logScale N ^ e := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
  have hLk : logScale N ^ k₁ ≤ logScale N ^ e := pow_le_pow_right₀ hL (by omega)
  have hL1 : 1 ≤ logScale N ^ e := one_le_pow₀ hL
  have hbr : 128 * (|Cl| + 1) * (logScale N ^ 4 * logScale N ^ ml) + 2 * (C₁ * logScale N ^ k₁ + 1) ≤
      (128 * (|Cl| + 1) + 2 * (C₁ + 1)) * logScale N ^ e := by
    nlinarith [mul_le_mul_of_nonneg_left hL4 (show (0:ℝ) ≤ 128 * (|Cl| + 1) by positivity),
      mul_le_mul_of_nonneg_left hLk hC₁.le]
  have hpos : 0 ≤ C_H * Cf * powScale 1 N * I.h ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_H.le hCf.le) hNη) (pow_nonneg hh.le 3)
  have hpolyN := hpol N hN_pol
  calc |stt_tMean χ N E Z I back S'| ≤ ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j := hmain
    _ = _ := hsplit
    _ ≤ 128 * (C_H * powScale 1 N * Cf) * I.h ^ 2 * logScale N ^ 4 * ((|Cl| + 1) * logScale N ^ ml * I.h) +
        (K * I.h) * ((N:ℝ) * (C₁ * logScale N ^ k₁ + 1)) :=
      add_le_add hNpart (hFfar.trans hFfar')
    _ = C_H * Cf * powScale 1 N * I.h ^ 3 *
        (128 * (|Cl| + 1) * (logScale N ^ 4 * logScale N ^ ml) + 2 * (C₁ * logScale N ^ k₁ + 1)) := hE1
    _ ≤ C_H * Cf * powScale 1 N * I.h ^ 3 * ((128 * (|Cl| + 1) + 2 * (C₁ + 1)) * logScale N ^ e) :=
      mul_le_mul_of_nonneg_left hbr hpos
    _ = (G * logScale N ^ e) * (powScale 1 N * I.h ^ 3) := by rw [hG]; ring
    _ ≤ (N:ℝ) ^ (1 / 10 : ℝ) * (powScale 1 N * I.h ^ 3) :=
      mul_le_mul_of_nonneg_right hpolyN (mul_nonneg hNη (pow_nonneg hh.le 3))
    _ = (N:ℝ) ^ (1 / 10 : ℝ) * (N:ℝ) ^ eta * (scH N) ^ 3 := by rw [hpS, hIh]; ring
    _ ≤ (N:ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * scH N) := stt_numerics hN2

end ChaosF.Proofs
