module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutGapMean
public import ChaosF.Section7.Proofs.ArrVisitMean
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section3.Proofs.SparseCells

/-! A measurable pair event covering weak visits at all gap radii. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S7
open scoped ENNReal

private lemma out_gap_pair_scales {N : ℕ} (hN : 2 ≤ N) :
    0 < scrr N ∧ (N : ℝ)^(-1 : ℝ) ≤ scrr N ∧ scrr N ≤ 1 ∧
      0 < scZ0 N ∧ scZ0 N * sch1 N ≤ 1 ∧
      sch1 N * scZ0 N ^ 4 / scrr N ^ 2 ≤ likelihoodScale N / (N : ℝ)^2 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hr : scrr N = (N : ℝ) ^ (-(0.4989675 : ℝ)) := by
    unfold scrr dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hp, ← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
    congr 1
    norm_num [eta]
  have hz : scZ0 N = (N : ℝ) ^ (-(0.7106155 : ℝ)) := by
    unfold scZ0 charge sch1 powScale
    rw [hr, ← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_sub hp]
    congr 1
    norm_num [eta]
  rw [hr, hz]
  refine ⟨Real.rpow_pos_of_pos hp _, Real.rpow_le_rpow_of_exponent_le hn (by norm_num),
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num), Real.rpow_pos_of_pos hp _, ?_, ?_⟩
  · unfold sch1 powScale
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  · simp only [sch1, powScale, likelihoodScale, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp, ← Real.rpow_sub hp, ← Real.rpow_natCast (N : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

private noncomputable def outGapIdx (b x : ℝ) : ℕ := ⌈Real.logb 2 (x / b)⌉₊

/-- The cell of `x` (`b ≤ x`): `x ≤ b 2^{idx} < 2x`. -/
private lemma out_gap_idx_spec {b x : ℝ} (hb : 0 < b) (hx : b ≤ x) :
    x ≤ b * 2 ^ outGapIdx b x ∧ b * 2 ^ outGapIdx b x < 2 * x := by
  have hq : 1 ≤ x / b := by rw [le_div_iff₀ hb]; linarith
  have hqpos : 0 < x / b := by linarith
  have hy : 0 ≤ Real.logb 2 (x / b) := Real.logb_nonneg (by norm_num) hq
  have hpow : (2 : ℝ) ^ Real.logb 2 (x / b) = x / b :=
    Real.rpow_logb (by norm_num) (by norm_num) hqpos
  have hA1 : Real.logb 2 (x / b) ≤ (outGapIdx b x : ℝ) := Nat.le_ceil _
  have hA2 : (outGapIdx b x : ℝ) < Real.logb 2 (x / b) + 1 := Nat.ceil_lt_add_one hy
  have h1 : (2 : ℝ) ^ Real.logb 2 (x / b) ≤ (2 : ℝ) ^ (outGapIdx b x : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hA1
  have h2 : (2 : ℝ) ^ (outGapIdx b x : ℝ) < (2 : ℝ) ^ (Real.logb 2 (x / b) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hA2
  have h3 : (2 : ℝ) ^ (Real.logb 2 (x / b) + 1) = 2 * (x / b) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow]; ring
  rw [hpow] at h1
  rw [h3] at h2
  have hxb : b * (x / b) = x := by field_simp
  have hpow' : (2 : ℝ) ^ (outGapIdx b x : ℝ) = (2 : ℝ) ^ outGapIdx b x := Real.rpow_natCast _ _
  rw [hpow'] at h1 h2
  constructor
  · calc x = b * (x / b) := hxb.symm
      _ ≤ b * 2 ^ outGapIdx b x := mul_le_mul_of_nonneg_left h1 hb.le
  · calc b * 2 ^ outGapIdx b x < b * (2 * (x / b)) := mul_lt_mul_of_pos_left h2 hb
      _ = 2 * (b * (x / b)) := by ring
      _ = 2 * x := by rw [hxb]

private lemma out_gap_pair_index {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r)
    (hrN : (N : ℝ)^(-1 : ℝ) ≤ r) (hr₁ : r ≤ 1) :
    let m := outGapIdx r 1 + 1
    (m : ℝ) ≤ 4 * logScale N ∧
      ∀ y ∈ Icc r 1, ∃ j : Fin m, y ≤ r * (2 : ℝ)^j.val ∧ r * (2 : ℝ)^j.val ≤ 2 * y := by
  intro m
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hlog : 1 ≤ logScale N := st_logScale_one hN
  have hrInv : 1 / r ≤ (N : ℝ) := by
    rw [Real.rpow_neg_one] at hrN
    have h := mul_le_mul_of_nonneg_right hrN hp.le
    rw [inv_mul_cancel₀ hp.ne'] at h
    exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using h)
  have hlogb : Real.logb 2 (1 / r) ≤ 2 * logScale N := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h₁ := Real.log_le_log (by positivity : 0 < 1 / r) hrInv
    have h₂ : Real.log (N : ℝ) ≤ logScale N := Real.log_le_log hp (by linarith : (N : ℝ) ≤ 2 * N)
    unfold Real.logb
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * logScale N)]
  constructor
  · have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_div hr).mpr hr₁))
    dsimp [m, outGapIdx]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  · intro y hy
    have hj : outGapIdx r y ≤ outGapIdx r 1 := Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num)
      (div_pos (hr.trans_le hy.1) hr) (div_le_div_of_nonneg_right hy.2 hr.le))
    exact ⟨⟨outGapIdx r y, Nat.lt_succ_of_le hj⟩, (out_gap_idx_spec hr hy.1).1, (out_gap_idx_spec hr hy.1).2.le⟩

theorem out_gap_pair (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ b,
        ∃ G : Set (Fin 2 → Phase), MeasurableSet G ∧
          (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' b)) G ≤
            ENNReal.ofReal (C * logScale N * likelihoodScale N / (N : ℝ)^2) ∧
          ∀ (w : Fin 2 → Phase) y, scrr N ≤ y → I.pr E b (w 0) (w 1) ≤ y →
            y * max (y / I.h) ‖(w 0).2 - (w 1).2‖ < scZ0 N → w ∈ G := by
  classical
  obtain ⟨C, hC, N₀, hmean⟩ := out_gap_mean T pad Cf cf
  refine ⟨4 * C, by positivity, N₀, ?_⟩
  intro E hE hET N hN₀ hN I hh hd ht b
  have htE : I.InTime E.T := hET.symm ▸ ht
  have hs := miss_padded hE htE (miss_from_mem htE b)
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData _ hs).1
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  obtain ⟨hr₀, hrN, hr₁, hz, hz1, hscale⟩ := out_gap_pair_scales hN
  let r := scrr N
  let m := outGapIdx r 1 + 1
  obtain ⟨hm, hindex⟩ := out_gap_pair_index hN hr₀ hrN hr₁
  let ρ (j : Fin m) := r * (2 : ℝ)^j.val
  have hρ (j : Fin m) : r ≤ ρ j := le_mul_of_one_le_right hr₀.le (one_le_pow₀ (by norm_num))
  have hρ₀ (j : Fin m) : 0 < ρ j := hr₀.trans_le (hρ j)
  let P (j : Fin m) (x y : Phase) := I.pr E b x y ≤ 2 * ρ j ∧ ‖x.2 - y.2‖ ≤ 2 * scZ0 N / ρ j
  let A (j : Fin m) : Set (Fin 2 → Phase) :=
    if (ρ j)^2 ≤ 4 * scZ0 N * I.h then {w | P j (w 0) (w 1)} else ∅
  have hmeas (j : Fin m) : MeasurableSet {w : Fin 2 → Phase | P j (w 0) (w 1)} := by
    have hpair : Measurable (fun w : Fin 2 → Phase => (w 0, w 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hpr := (prc_pr_measurable hE I htE b).comp hpair
    have hv : Measurable (fun w : Fin 2 → Phase => ‖(w 0).2 - (w 1).2‖) :=
      (((measurable_pi_apply 0).snd).sub ((measurable_pi_apply 1).snd)).norm
    exact (measurableSet_le hpr measurable_const).inter (measurableSet_le hv measurable_const)
  have hAm (j : Fin m) : MeasurableSet (A j) := by
    dsimp only [A]
    split_ifs
    · exact hmeas j
    · exact MeasurableSet.empty
  let U := C * (likelihoodScale N / (N : ℝ)^2)
  have hU : 0 ≤ U := by unfold U likelihoodScale; positivity
  have hh₀ : 0 < I.h := by rw [hh]; exact Real.rpow_pos_of_pos (by positivity) _
  have hprob (j : Fin m) : ν (A j) ≤ ENNReal.ofReal U := by
    dsimp only [A]
    split_ifs with h
    swap
    · simp
    have hmarg (x : Phase) : μ {y | P j x y} ≤ ENNReal.ofReal U := by
      obtain ⟨D, _, hD, hcontain⟩ := hmean E hE hET N hN₀ hN I hh hd ht b x (ρ j) (hρ j) h
      have hsub : {y | P j x y} ⊆ D := fun y hy => hcontain y hy.1 hy.2
      have hbound : C * I.h * (ρ j)^2 * (scZ0 N / ρ j)^4 ≤ U := by
        calc
          _ = C * (I.h * scZ0 N ^ 4 / (ρ j)^2) := by field_simp [(hρ₀ j).ne']
          _ ≤ C * (I.h * scZ0 N ^ 4 / r^2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
              (pow_pos hr₀ 2) (pow_le_pow_left₀ hr₀.le (hρ j) 2)) hC.le
          _ ≤ U := mul_le_mul_of_nonneg_left (hh ▸ hscale) hC.le
      exact (measure_mono hsub).trans (by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ D)]
        exact ENNReal.ofReal_le_ofReal (hD.trans hbound))
    have hprod := arr_visit_fin_two μ (P j) (ENNReal.ofReal U) univ MeasurableSet.univ (hmeas j) hmarg
    simpa only [mem_univ, true_and, measure_univ, mul_one] using hprod
  refine ⟨⋃ j : Fin m, A j, MeasurableSet.iUnion hAm, ?_, ?_⟩
  · calc
      _ ≤ ∑' _j : Fin m, ENNReal.ofReal U := (measure_iUnion_le A).trans (tsum_le_tsum hprob)
      _ = ENNReal.ofReal ((m : ℝ) * U) := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right hm hU).trans_eq (by dsimp [U]; ring))
  · intro w y hy hpr hv
    have hy₀ : 0 < y := hr₀.trans_le hy
    have hyh : y ^ 2 ≤ scZ0 N * I.h := by
      have hi := hv.le
      have hle := (mul_le_mul_of_nonneg_left
        (le_max_left (y / I.h) ‖(w 0).2 - (w 1).2‖) hy₀.le).trans hi
      rw [mul_div_assoc', ← pow_two] at hle
      exact (div_le_iff₀ hh₀).mp hle
    have hy₁ : y ≤ 1 := by
      have h := hyh.trans (hh ▸ hz1)
      nlinarith only [h, hy₀]
    obtain ⟨j, hj₁, hj₂⟩ := hindex y ⟨hy, hy₁⟩
    have hsq : (ρ j)^2 ≤ 4 * scZ0 N * I.h := by
      have h := pow_le_pow_left₀ (hρ₀ j).le hj₂ 2
      nlinarith only [h, hyh]
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    dsimp only [A]
    rw [ite_eq_left hsq]
    refine ⟨hpr.trans (by linarith [show y ≤ ρ j from hj₁]), ?_⟩
    have hspeed : ‖(w 0).2 - (w 1).2‖ ≤ scZ0 N / y := (le_div_iff₀ hy₀).mpr
      ((mul_comm _ y ▸ mul_le_mul_of_nonneg_left
        (le_max_right (y / I.h) ‖(w 0).2 - (w 1).2‖) hy₀.le).trans hv.le)
    exact hspeed.trans ((div_le_div_iff₀ hy₀ (hρ₀ j)).mpr (by
      have h := mul_le_mul_of_nonneg_left (show ρ j ≤ 2*y from hj₂) hz.le
      nlinarith only [h]))

end ChaosF.Proofs
