module

public import ChaosF.Section4.Proofs.SttSA
public import ChaosF.Section4.Proofs.SttFg

/-! # `signed_to_triple`: the repeated source `stt_SrcPiece` (P4)

The source term `stt_tSrc` is bounded on every sublist by the shared kernel bound `stt_Hbound_int`:
near pairs by the dwell bound `ratio_pair_dwell`, far pairs by the product test `stt_FarPrices.src`
(the field `src` of `stt_FarTest`). The kernel is bounded by `stt_K_le` at the actual distances, which are
within half of the reference distances by `InnerLists.relative`. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

/-- **P4**, the repeated source, from the far-pair test `stt_FarTest`. -/
theorem stt_srcPiece_of_far (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst)
    (hfar : stt_FarTest χ T pad Cf cf r) : stt_SrcPiece χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE hET _ _ _ => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE _ _ _ _ => (hCf hE.data.C_pos).elim⟩⟩
  obtain ⟨C_t, hC_t, m_t, mt_t, N_t, hTest⟩ := hfar a ha Cl ml m₁
  obtain ⟨n_dw, hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨C_H, hC_H, n_H, hH⟩ := stt_Hbound_int χ hχ pad Cf cf
  obtain ⟨n_part, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n_rel, hrel_small⟩ := fdiff_reg_small |Cl| (abs_nonneg Cl) ml
  obtain ⟨n_pol, hpol⟩ := RepulsiveChaos.polylog_le_rpow (1 / 100 : ℝ)
    (C_H * (57344 * (|Cl| + 1) + 32 * C_t)) (by norm_num) (ml + m_t + 1)
    (mul_nonneg hC_H.le (add_nonneg (mul_nonneg (by norm_num) (by linarith [abs_nonneg Cl]))
      (mul_nonneg (by norm_num) hC_t.le)))
  refine ⟨C_t, hC_t, m_t, mt_t, fun C' m' => ⟨1 / 20, by norm_num,
    max (max N_t n_dw) (max (max n_H n_part) (max n_rel (max n_pol 2))), fun E hE hET N hN hN2 => ?_⟩⟩
  have hN_t : N_t ≤ N := by omega
  have hN_dw : n_dw ≤ N := by omega
  have hN_H : n_H ≤ N := by omega
  have hN_part : n_part ≤ N := by omega
  have hN_rel : n_rel ≤ N := by omega
  have hN_pol : n_pol ≤ N := by omega
  have hTE := hTest E hE hET N hN_t hN2
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  obtain ⟨hε, _, _⟩ := price_core_range E hE hN2
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hNη : 0 ≤ powScale 1 N := by unfold powScale; positivity
  have hpolyN := hpol N hN_pol
  have hpS : powScale 1 N = (N:ℝ) ^ eta := by unfold powScale; simp
  have hΛ : Cl * logScale N ^ ml * powScale (-20700) N ≤ 1 / 2 := by
    have hrelN := (hrel_small N hN_rel hN2).2
    have hLm : 0 ≤ logScale N ^ ml := pow_nonneg (by linarith) _
    have hpw : 0 ≤ powScale (-20700) N := by unfold powScale; positivity
    calc Cl * logScale N ^ ml * powScale (-20700) N
        ≤ |Cl| * logScale N ^ ml * powScale (-20700) N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cl) hLm) hpw
      _ ≤ 1 / 2 := hrelN
  refine frame_tested_map hTE (fun te hte Z hZ hAll => ?_)
  have hte' : te ∈ obsMesh T N := hET ▸ hte
  intro R hR j hj I S₀ S hl
  obtain ⟨S₁, hS₁S, hS₁, hFP⟩ := hAll R hR j hj S₀ S hl
  -- the time data of the step (as in `stt_meanPiece`)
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
  have hIh : I.h = scH N := rfl
  refine ⟨S₁, hS₁S, hS₁, fun back S' hS' _ => ?_⟩
  have hS₀' : S' ⊆ S₀ := hS'.trans (hS₁S.trans hl.sub)
  have hP := (hl.prices back).1
  have hspeed : ∀ i ∈ S₀, ‖(Z (I.from' back) i).2‖ ≤ logScale N ^ 2 := fun i hi => hP.speed i hi
  have hFPb := hFP back
  -- the relative smallness of the pairs of the list, in the reference distances
  have hrelv : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → ∀ v ∈ Icc I.a I.b,
      ‖((Z v i).1 - (Z v j).1) - ((I.path E back v (Z (I.from' back) i)).1 - (I.path E back v (Z (I.from' back) j)).1)‖ ≤
        1 / 2 * max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 - (I.path E back v (Z (I.from' back) j)).1‖ := by
    intro i hi j hj hne v hv
    have h := hl.relative back i hi j hj hne v hv
    have hm : 0 ≤ max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 - (I.path E back v (Z (I.from' back) j)).1‖ :=
      le_max_of_le_left hε.le
    exact h.trans (mul_le_mul_of_nonneg_right hΛ hm)
  have hFcont : ∀ i j, ContinuousOn (stt_Fsrc E Z i j) (Icc I.a I.b) := fun i j => by
    unfold stt_Fsrc
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b)).smul
      (pointwise_pair_cont hE hN2 I ht' Z hZ back i j).1
  have hFbound : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → ∀ v ∈ Icc I.a I.b, ‖stt_Fsrc E Z i j v‖ ≤
      charge N * (32 / (max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 - (I.path E back v (Z (I.from' back) j)).1‖) ^ 2) := by
    intro i hi j hj hne v hv
    unfold stt_Fsrc
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (stt_K_le hE hε _ _ (hrelv i hi j hj hne v hv)) hq
  have hwcont : ∀ i j, ContinuousOn (stt_duh I back (stt_Fsrc E Z i j)) (Icc I.a I.b) :=
    fun i j => stt_duh_cont I ht' back _ (hFcont i j)
  have hρc : ∀ i j, ContinuousOn (fun t => max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
      (I.path E back t (Z (I.from' back) j)).1‖) (Icc I.a I.b) := fun i j => stt_dist_cont hE I ht' Z back i j (E.ε N)
  have hMc : ∀ i j, ContinuousOn (fun t => max (dPlus I.h N) ‖(I.path E back t (Z (I.from' back) i)).1 -
      (I.path E back t (Z (I.from' back) j)).1‖) (Icc I.a I.b) := fun i j => stt_dist_cont hE I ht' Z back i j (dPlus I.h N)
  -- the near pairs
  have hnearP : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t (I.path E back t (Z (I.from' back) i))
        (I.path E back t (Z (I.from' back) j)) (stt_duh I back (stt_Fsrc E Z i j) t)| ≤
      (C_H * powScale 1 N * (57344 * logScale N)) *
        (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) := by
    intro i hi j hj hne hnr
    have hr : 0 < I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) :=
      lt_of_lt_of_le hε (stt_pr_bounds I E back _ _ hε ht'.order).1
    have hu_pos : 0 < I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      unfold Step.pu; exact lt_of_lt_of_le (div_pos hr hh) (le_max_right _ _)
    have hpb0 : 0 ≤ I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      unfold Step.pb; exact div_nonneg hq (mul_nonneg hr.le hu_pos.le)
    have hdw := hdwell N hN_dw hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) j)
      (hspeed i hi) (hspeed j hj)
    have hwB : ∀ t ∈ Icc I.a I.b, ‖stt_duh I back (stt_Fsrc E Z i j) t‖ ≤
        32 * (112 * logScale N * max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) := by
      intro t ht_t
      have hg : ContinuousOn (fun v => charge N * (32 / (max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖) ^ 2)) (Icc I.a I.b) :=
        continuousOn_const.mul (continuousOn_const.div ((hρc i j).pow 2)
          (fun v hv => pow_ne_zero 2 (lt_of_lt_of_le hε (le_max_left _ _)).ne'))
      have h1 := stt_duh_le I ht' back (stt_Fsrc E Z i j) _ (hFcont i j) hg
        (fun v hv => hFbound i hi j hj hne v hv) t ht_t
      have e1 : ∫ v in Icc I.a I.b, |t - v| * (charge N * (32 / (max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖) ^ 2)) =
          32 * ∫ v in Icc I.a I.b, |t - v| * (charge N / (max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖) ^ 2) := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext v
        ring
      have e2 := (hdwell N hN_dw hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) j)
        (hspeed i hi) (hspeed j hj)).2 t ht_t
      rw [stt_icc_eq ht'.order] at h1
      refine h1.trans ?_
      rw [e1]
      exact mul_le_mul_of_nonneg_left e2 (by norm_num)
    have hBc : ContinuousOn (fun t => 32 * (112 * logScale N * max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))) (Icc I.a I.b) :=
      continuousOn_const.mul ((((continuousOn_const.mul (hρc i j)).mul continuousOn_const)).div_const _)
    have hHb := hH E hE N hN_H I ht' Z back i j (stt_duh I back (stt_Fsrc E Z i j)) (hwcont i j) _ hBc hwB
    beta_reduce at hHb
    have hK0 : 0 ≤ 32 * 112 * logScale N * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
        I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (div_nonneg hpb0 hu_pos.le)
    have hint : ∫ t in I.a..I.b, 32 * (112 * logScale N * max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) *
          (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ ^ 3) =
        (32 * 112 * logScale N * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))) *
        ∫ t in I.a..I.b, charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht_t => ?_
      have ht_c : t ∈ Icc I.a I.b := by rw [uIcc_of_le ht'.order] at ht_t; exact ht_t
      have hR0 : max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ ≠ 0 :=
        (lt_of_lt_of_le hε (le_max_left _ _)).ne'
      field_simp
    have hsum := stt_dwell_int I E back (Z (I.from' back) i) (Z (I.from' back) j) ht'
      (hdwell N hN_dw hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) j)
        (hspeed i hi) (hspeed j hj)).1
    calc _ ≤ C_H * powScale 1 N * ∫ t in I.a..I.b, 32 * (112 * logScale N * max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) *
          (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ ^ 3) := hHb
      _ = C_H * powScale 1 N * ((32 * 112 * logScale N * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))) *
          ∫ t in I.a..I.b, charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
          (I.path E back t (Z (I.from' back) j)).1‖ ^ 2) := by rw [hint]
      _ ≤ C_H * powScale 1 N * ((32 * 112 * logScale N * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) /
          I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))) *
          (16 * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK0) (mul_nonneg hC_H.le hNη)
      _ = (C_H * powScale 1 N * (57344 * logScale N)) *
          (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) := by
          ring
  -- the far pairs
  have hJnn : ∀ i j, 0 ≤ stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := fun i j => by
    unfold stt_J
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht'.order fun t _ =>
      mul_nonneg (inv_nonneg.2 (pow_nonneg (le_max_of_le_left hdp.le) 3))
        (intervalIntegral.integral_nonneg ht'.order fun v _ =>
          mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_nonneg (le_max_of_le_left hdp.le) 2))))
  have hfarP : ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t (I.path E back t (Z (I.from' back) i))
        (I.path E back t (Z (I.from' back) j)) (stt_duh I back (stt_Fsrc E Z i j) t)| ≤
      (32 * (C_H * powScale 1 N)) * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := by
    intro i hi j hj hne hnr
    have hlt : dPlus I.h N < I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) := not_le.1 hnr
    have hMpos : ∀ v ∈ Icc I.a I.b, 0 < max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ := fun v _ => lt_of_lt_of_le hdp (le_max_left _ _)
    have hMρ : ∀ v ∈ Icc I.a I.b, max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ≤ max (E.ε N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ := fun v hv =>
      max_le (hlt.le.trans ((stt_pr_bounds I E back _ _ hε ht'.order).2 v hv)) (le_max_right _ _)
    have hGg : ContinuousOn (fun v => (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) (Icc I.a I.b) :=
      ((hMc i j).pow 2).inv₀ fun v hv => pow_ne_zero 2 (hMpos v hv).ne'
    have hgF : ∀ v ∈ Icc I.a I.b, ‖stt_Fsrc E Z i j v‖ ≤ charge N * (32 * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) := by
      intro v hv
      refine (hFbound i hi j hj hne v hv).trans (mul_le_mul_of_nonneg_left ?_ hq)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (hMpos v hv) 2)
        (pow_le_pow_left₀ (hMpos v hv).le (hMρ v hv) 2)) (by norm_num)
    have hbd : ∀ v ∈ Icc I.a I.b, |(max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹| ≤ (dPlus I.h N ^ 2)⁻¹ := fun v _ => by
      rw [abs_of_nonneg (inv_nonneg.2 (pow_two_nonneg _))]
      exact inv_anti₀ (pow_pos hdp 2) (pow_le_pow_left₀ hdp.le (le_max_left _ _) 2)
    have hGc : ContinuousOn (fun t => ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) (Icc I.a I.b) :=
      stt_conv_cont ht'.order hGg hbd
    have hwF : ∀ t ∈ Icc I.a I.b, ‖stt_duh I back (stt_Fsrc E Z i j) t‖ ≤ (32 * charge N) *
        ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹ := by
      intro t ht_t
      have e : ∫ v in I.a..I.b, |t - v| * (charge N * (32 * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹)) = (32 * charge N) *
          ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext v
        ring
      have hg2 : ContinuousOn (fun v => charge N * (32 * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹)) (Icc I.a I.b) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b)).mul
          ((continuousOn_const : ContinuousOn (fun _ : ℝ => (32:ℝ)) (Icc I.a I.b)).mul hGg)
      exact (stt_duh_le I ht' back (stt_Fsrc E Z i j) _ (hFcont i j) hg2 hgF t ht_t).trans (le_of_eq e)
    have hBc : ContinuousOn (fun t => (32 * charge N) * ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
        (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) (Icc I.a I.b) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (32:ℝ) * charge N) (Icc I.a I.b)).mul hGc
    have hHb := hH E hE N hN_H I ht' Z back i j (stt_duh I back (stt_Fsrc E Z i j)) (hwcont i j) _ hBc hwF
    beta_reduce at hHb
    have hint : ∫ t in I.a..I.b, (32 * charge N) * (∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) *
          (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)
        ≤ 32 * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      unfold stt_J
      have hG0 : ∀ t : ℝ, 0 ≤ ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹ := fun t =>
        intervalIntegral.integral_nonneg ht'.order fun v _ => mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_two_nonneg _))
      calc _ ≤ ∫ t in I.a..I.b, 32 * (charge N ^ 2 * ((max (dPlus I.h N) ‖(I.path E back t (Z (I.from' back) i)).1 -
            (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)⁻¹ * ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
            (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹)) := by
            refine intervalIntegral.integral_mono_on ht'.order ?_ ?_ fun t ht_t => ?_
            · exact (hBc.mul ((continuousOn_const : ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b)).div
                ((hρc i j).pow 3) fun v hv => pow_ne_zero 3 (lt_of_lt_of_le hε (le_max_left _ _)).ne')).intervalIntegrable_of_Icc ht'.order
            · exact ((continuousOn_const : ContinuousOn (fun _ : ℝ => (32:ℝ)) (Icc I.a I.b)).mul
                ((continuousOn_const : ContinuousOn (fun _ : ℝ => charge N ^ 2) (Icc I.a I.b)).mul
                  ((((hMc i j).pow 3).inv₀ fun v hv => pow_ne_zero 3 (hMpos v hv).ne').mul hGc))).intervalIntegrable_of_Icc ht'.order
            · have hMt := hMpos t ht_t
              have hqρ : charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 -
                  (I.path E back t (Z (I.from' back) j)).1‖ ^ 3 ≤ charge N * (max (dPlus I.h N) ‖(I.path E back t (Z (I.from' back) i)).1 -
                  (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)⁻¹ := by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hMt 3)
                  (pow_le_pow_left₀ hMt.le (hMρ t ht_t) 3)) hq
              calc (32 * charge N) * (∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
                    (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) *
                    (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)
                  ≤ (32 * charge N) * (∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
                    (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) *
                    (charge N * (max (dPlus I.h N) ‖(I.path E back t (Z (I.from' back) i)).1 -
                    (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)⁻¹) :=
                    mul_le_mul_of_nonneg_left hqρ (mul_nonneg (mul_nonneg (by norm_num) hq) (hG0 t))
                _ = 32 * (charge N ^ 2 * ((max (dPlus I.h N) ‖(I.path E back t (Z (I.from' back) i)).1 -
                    (I.path E back t (Z (I.from' back) j)).1‖ ^ 3)⁻¹ * ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
                    (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹)) := by ring
        _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc _ ≤ C_H * powScale 1 N * ∫ t in I.a..I.b, (32 * charge N) * (∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v (Z (I.from' back) i)).1 -
          (I.path E back v (Z (I.from' back) j)).1‖ ^ 2)⁻¹) *
          (charge N / max (E.ε N) ‖(I.path E back t (Z (I.from' back) i)).1 - (I.path E back t (Z (I.from' back) j)).1‖ ^ 3) := hHb
      _ ≤ C_H * powScale 1 N * (32 * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j)) :=
          mul_le_mul_of_nonneg_left hint (mul_nonneg hC_H.le hNη)
      _ = (32 * (C_H * powScale 1 N)) * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := by ring
  -- the sums over the list
  obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, ∀ i j, F i j = |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
      (I.path E back t (Z (I.from' back) i)) (I.path E back t (Z (I.from' back) j)) (stt_duh I back (stt_Fsrc E Z i j) t)| :=
    ⟨_, fun _ _ => rfl⟩
  have hsrc_le : |stt_tSrc χ N E Z I back S'| ≤ ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j := by
    simp only [stt_tSrc, stt_sumH]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [hF]
  have hsplit : ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j =
      ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j +
      ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  have hnear : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j ≤
      (C_H * powScale 1 N * (57344 * logScale N)) * (Cl * logScale N ^ ml * I.h) := by
    have h1 : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j ≤
        ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          (C_H * powScale 1 N * (57344 * logScale N)) * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 /
            I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [hF]
      exact hnearP i (hS₀' hi) j (hS₀' (mem_of_mem_erase hj1)) (ne_of_mem_erase hj1).symm hj2
    have h2 : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          (C_H * powScale 1 N * (57344 * logScale N)) * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 /
            I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)) =
        (C_H * powScale 1 N * (57344 * logScale N)) * ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      simp only [Finset.mul_sum]
    have h3 := stt_sum_sub (fun i j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
      (fun i j => I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) ^ 2 / I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))
      (fun i j => div_nonneg (sq_nonneg _) (le_max_of_le_left (norm_nonneg _))) hS₀'
    have h4 := hP.sum₁
    have hA0 : 0 ≤ C_H * powScale 1 N * (57344 * logScale N) := mul_nonneg (mul_nonneg hC_H.le hNη) (by linarith)
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) hA0
  have hfarS : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j ≤
      (32 * (C_H * powScale 1 N)) * ((C_t * logScale N ^ m_t) * I.h) := by
    have h1 : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)), F i j ≤
        ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          (32 * (C_H * powScale 1 N)) * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [hF]
      exact hfarP i (hS₀' hi) j (hS₀' (mem_of_mem_erase hj1)) (ne_of_mem_erase hj1).symm hj2
    have h2 : ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          (32 * (C_H * powScale 1 N)) * stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) =
        (32 * (C_H * powScale 1 N)) * ∑ i ∈ S', ∑ j ∈ (S'.erase i).filter (fun j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j) := by
      simp only [Finset.mul_sum]
    have h3 := stt_sum_sub (fun i j => ¬ I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
      (fun i j => stt_J I E back (Z (I.from' back) i) (Z (I.from' back) j)) (fun i j => hJnn i j) hS'
    have h4 := hFPb.src
    have hD0 : 0 ≤ 32 * (C_H * powScale 1 N) := mul_nonneg (by norm_num) (mul_nonneg hC_H.le hNη)
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) hD0
  have hsum_all : ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j ≤
      (C_H * powScale 1 N * (57344 * logScale N)) * (Cl * logScale N ^ ml * I.h) +
        (32 * (C_H * powScale 1 N)) * ((C_t * logScale N ^ m_t) * I.h) := by
    rw [hsplit]; exact add_le_add hnear hfarS
  -- the numerical bound
  have hLL : 0 ≤ logScale N * logScale N ^ ml := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hLe1 : logScale N * logScale N ^ ml ≤ logScale N ^ (ml + m_t + 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL (by omega)
  have hLe2 : logScale N ^ m_t ≤ logScale N ^ (ml + m_t + 1) := pow_le_pow_right₀ hL (by omega)
  have hc1 : Cl * (logScale N * logScale N ^ ml) ≤ (|Cl| + 1) * logScale N ^ (ml + m_t + 1) :=
    calc Cl * (logScale N * logScale N ^ ml) ≤ (|Cl| + 1) * (logScale N * logScale N ^ ml) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cl]) hLL
      _ ≤ (|Cl| + 1) * logScale N ^ (ml + m_t + 1) := mul_le_mul_of_nonneg_left hLe1 (by positivity)
  have hX : 0 ≤ C_H * powScale 1 N * I.h := mul_nonneg (mul_nonneg hC_H.le hNη) hh.le
  have key : (C_H * powScale 1 N * (57344 * logScale N)) * (Cl * logScale N ^ ml * I.h) +
      (32 * (C_H * powScale 1 N)) * ((C_t * logScale N ^ m_t) * I.h) ≤
      (C_H * (57344 * (|Cl| + 1) + 32 * C_t)) * logScale N ^ (ml + m_t + 1) * (powScale 1 N * I.h) := by
    calc _ = (C_H * powScale 1 N * I.h) * (57344 * (Cl * (logScale N * logScale N ^ ml)) +
          32 * C_t * logScale N ^ m_t) := by ring
      _ ≤ (C_H * powScale 1 N * I.h) * (57344 * ((|Cl| + 1) * logScale N ^ (ml + m_t + 1)) +
          32 * C_t * logScale N ^ (ml + m_t + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (by linarith [hc1])
            (mul_le_mul_of_nonneg_left hLe2 (mul_nonneg (by norm_num) hC_t.le))) hX
      _ = _ := by ring
  have hnum := stt_numerics2 hN2
  rw [← hIh] at hnum
  rw [← hIh]
  calc |stt_tSrc χ N E Z I back S'| ≤ ∑ i ∈ S', ∑ j ∈ S'.erase i, F i j := hsrc_le
    _ ≤ _ := hsum_all
    _ ≤ _ := key
    _ ≤ (N:ℝ) ^ (1 / 100 : ℝ) * (powScale 1 N * I.h) := mul_le_mul_of_nonneg_right hpolyN (mul_nonneg hNη hh.le)
    _ = (N:ℝ) ^ (1 / 100 : ℝ) * powScale 1 N * I.h := by ring
    _ ≤ (N:ℝ) ^ (-(1 / 20 : ℝ)) * (likelihoodScale N * I.h) := hnum

/-- **P4**, the repeated source `stt_SrcPiece`, with the far-pair test `stt_farTest`. -/
theorem stt_srcPiece (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst) :
    stt_SrcPiece χ T pad Cf cf r :=
  stt_srcPiece_of_far χ hχ T pad Cf cf r (stt_farTest χ T pad Cf cf r)

end ChaosF.Proofs
