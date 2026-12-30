module

public import ChaosF.Section4.Proofs.WtsStep
public import ChaosF.Section4.Proofs.WtsGrid
public import ChaosF.Section4.Proofs.WtsNum
public import ChaosF.Section4.Proofs.ForceDifferenceFinal
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section4.Proofs.FdiffInnerTests
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section4.Proofs.FrameNearTested
public import ChaosF.Section6.Proofs.PairCapScales

/-! `work_to_signed` (L3833-3882): score increments and projections. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos ChaosF.S4
open scoped ENNReal

variable {N : ℕ}

/-- **`work_to_signed`**, with the uniform signed work estimate as a hypothesis. -/
theorem wts_work_to_signed (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ)
    (hSigned : Work.SignedUnif) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |(I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)) - I.signedWork E Z (nearK E χ N) back S'| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE => (hCf hE.data.C_pos).elim⟩⟩
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  set Cl' := |Cl| + 1 with hCl'
  have hCl'0 : 0 < Cl' := by positivity
  obtain ⟨C₁, hC₁, m, m₂, mtF, n₁, hF⟩ := force_difference_sum_proof χ hχ T pad Cf cf (a+3) (by linarith) r hr Cl ml m₁
  obtain ⟨C₃, hC₃, m₃, _, mtC, n₂, hC⟩ := contact_lists_proof T pad Cf cf (a+3) (by linarith) r hr hSigned
  obtain ⟨C₂, C₅, hC₂, _, mf, _, n₃, hB⟩ := fdiff_inner_tests χ hχ T pad Cf cf (a+3) (by linarith) Cl' ml
  obtain ⟨C₄, hC₄, n₄, hW⟩ := wts_far_tests χ hχ T pad Cf cf (a+3) (by linarith) wts_y 1
    (fun N hN _ => ⟨(wts_y_facts hN).1, (wts_y_facts hN).2.2.1⟩)
  obtain ⟨n₅, hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₆, hcore⟩ := miss_core_small
  obtain ⟨n₇, hpart⟩ := partition_lengths_proof T hT
  refine ⟨C₁, hC₁, m, m₂, max (max mtF mtC + 1) (max 16 16 + 1) + 1, fun C' m' => ?_⟩
  set e := ml + m + mf + m₃ + m' + 1 with he
  set A := Cl' + C₁ + C₂ + C₃ + |C'| + 2 with hA
  have hA1 : 1 ≤ A := by
    have := abs_nonneg C'
    linarith
  set M := wts_M Cf cf with hMd
  have hM0 : 0 ≤ M := wts_M_nonneg _ _
  set K2 := 64 + 4 + (48 * Real.pi * M + C₄ + 2) + 108 * M * ballVol with hK2
  have hK20 : 0 < K2 := by
    have : 0 ≤ ballVol := measureReal_nonneg
    positivity
  -- smallness of the polylogarithms
  obtain ⟨n₈, hlog⟩ := RepulsiveChaos.polylog_le_rpow (1 / 100 : ℝ) (Cf * (13 * C₁ * A + K2 * A ^ 3 * 3)) (by norm_num) (e * 3)
    (by positivity)
  obtain ⟨n₉, hbig⟩ := cap_small_power (29 / 100 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  refine ⟨1 / 100, by norm_num, n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + n₉ + 6, ?_⟩
  intro E hE hET N hN hN2
  have hNn : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hNn
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hTF := hF E hE hET N (by omega) hN2
  have hTC := hC E hE hET N (by omega) hN2
  have hTB := hB E hE hET N (by omega) hN2
  have hTW := hW E hE hET N (by omega) hN2
  have h1 := tested_and_proof hN2 (a := a+1) (a' := a+3) (by linarith) hTF hTC hp1
  have h2 := tested_and_proof hN2 (a := a+1) (a' := a+3) (by linarith) hTB hTW hp1
  have h3 := tested_and_proof hN2 (a := a) (a' := a+1) (by linarith) h1 h2 hp1
  refine frame_tested_map h3 (fun te hte' Z hZ hAll => ?_)
  have hte : te ∈ obsMesh T N := hET ▸ hte'
  intro R hR j hj I S₀ S hl
  obtain ⟨⟨hFF, hCC⟩, hBB, hWW⟩ := hAll
  obtain ⟨S₁, hS₁, hlist, hfd⟩ := hFF R hR j hj S₀ S hl
  refine ⟨S₁, hS₁, hlist, ?_⟩
  intro back S' hS' hlist'
  have htouch := (hCC R hR j hj).2.2.1
  -- scales
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte)
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
  have hI : I.Inner := ⟨rfl, rfl⟩
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.start
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.order
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.stop
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  set L := logScale N with hLd
  set Q := A * L ^ e with hQd
  have hLe (k : ℕ) (hk : k ≤ e) : L ^ k ≤ L ^ e := pow_le_pow_right₀ hL hk
  have hLe1 : 1 ≤ L ^ e := one_le_pow₀ hL
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hA1 hLe1
  have hQc (c : ℝ) (k : ℕ) (hc : c ≤ A) (hk : k ≤ e) : c * L ^ k ≤ Q :=
    mul_le_mul hc (hLe k hk) (pow_nonneg (by linarith) _) (by linarith)
  have hC'n := abs_nonneg C'
  have hΛ : Cl * L ^ ml ≤ Cl' * L ^ ml :=
    mul_le_mul_of_nonneg_right (by rw [hCl']; linarith [le_abs_self Cl]) (pow_nonneg (by linarith) _)
  have hΛQ : Cl * L ^ ml ≤ Q := hΛ.trans (hQc Cl' ml (by linarith) (by omega))
  have hLQ : L ≤ Q := by
    have := hQc 1 1 (by linarith) (by omega)
    simpa using this
  -- the data of the step
  have hIP : I.P = likelihoodScale N + ((I.touched Z).card : ℝ) := rfl
  obtain ⟨_, hy3, _, _, hyu, hyY⟩ := wts_y_facts hNn
  have hmu := (wts_mu hNn).1
  have hpP : likelihoodScale N ≤ pPlus (scH N) N := le_mul_of_one_le_right (by linarith) hmu
  have hP0 : 0 ≤ pPlus (scH N) N := by linarith
  have hMom : ((S'ᶜ).card : ℝ) ≤ Q ^ 2 * pPlus (scH N) N := by
    have h4 : I.P ≤ (C₃ + 1) * L ^ m₃ * pPlus (scH N) N := by
      have h5 : likelihoodScale N ≤ L ^ m₃ * pPlus (scH N) N := hpP.trans (le_mul_of_one_le_left hP0 (one_le_pow₀ hL))
      rw [hIP]
      exact (add_le_add h5 htouch).trans_eq (by ring)
    have hIP0 : 0 ≤ I.P := by rw [hIP]; positivity
    refine hlist'.missing.trans ?_
    have h6 : C' * L ^ m' * I.P ≤ (|C'| * L ^ m') * I.P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)) hIP0
    refine h6.trans ((mul_le_mul (hQc _ m' (by linarith) (by omega)) (h4.trans (mul_le_mul_of_nonneg_right
      (hQc (C₃ + 1) m₃ (by linarith) (by omega)) hP0)) hIP0 (by linarith)).trans_eq (by ring))
  obtain ⟨s, hs, hss⟩ := hl.square back
  have hfar : ∑ i ∈ S₀, (∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j)) ^ 2 ≤ Q * N := by
    refine ((hBB R j hj back).1 S₀ (fun i hi => ?_)).trans (mul_le_mul_of_nonneg_right (hQc C₂ mf (by linarith) (by omega)) hn.le)
    have h4 := (hl.source.rows i hi).2 back
    have h5 : ∑ j ∈ S₀.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) ≤
        ∑ j ∈ univ.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := by
      refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ _)) (fun j _ _ => ?_)
      unfold Step.Bker
      refine mul_nonneg (div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_) (intervalIntegral.integral_nonneg ht.order fun u _ => ?_)
      · change (0:ℝ) ≤ scH N
        unfold scH powScale; positivity
      · exact inv_nonneg.mpr (pow_nonneg (le_max_of_le_left (by change (0:ℝ) ≤ scd N; unfold scd powScale; positivity)) _)
    have hIh0 : 0 < I.h := by change 0 < scH N; unfold scH powScale; positivity
    have hd0 : 0 < I.d := by change 0 < scd N; unfold scd powScale; positivity
    have h6 : ∑ j ∈ univ.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) =
        I.h⁻¹ * ∫ u in I.a..I.b, ∑ j ∈ univ.erase i, charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ ^ 3 := by
      have hci (j : Fin N) : ContinuousOn (fun u => charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ ^ 3) (Icc I.a I.b) := by
        have hsub := prc_Icc_sub_window hE ht'
        have hfm := hsub (prc_from'_mem ht' back)
        have hc (k : Fin N) : ContinuousOn (fun u => (I.ref E Z back u k).1) (Icc I.a I.b) := by
          have h1 : ContinuousOn (fun u : ℝ => (u, I.from' back, Z (I.from' back) k)) (Icc I.a I.b) :=
            (continuous_id.prodMk continuous_const).continuousOn
          exact (hE.flow.joint_continuous.comp h1 (fun u hu => ⟨hsub hu, hfm, mem_univ _⟩)).fst
        have h2 : ContinuousOn (fun u => max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) (Icc I.a I.b) :=
          ContinuousOn.sup continuousOn_const ((hc i).sub (hc j)).norm
        exact continuousOn_const.div (h2.pow 3) (fun u _ => (pow_pos (lt_of_lt_of_le hd0 (le_max_left _ _)) 3).ne')
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hci j).intervalIntegrable_of_Icc ht.order), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold Step.Bker
      simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul]
      change charge N * I.h⁻¹ * ∫ u in I.a..I.b, ((max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) ^ 3)⁻¹ =
        I.h⁻¹ * (charge N * ∫ u in I.a..I.b, ((max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) ^ 3)⁻¹)
      ring
    refine h5.trans (h6.le.trans ?_)
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hIh0.le)).trans ?_
    have h7 : I.h⁻¹ * (Cl * L ^ ml * (I.h * charge N / I.d ^ 3)) = (Cl * L ^ ml) * (charge N / I.d ^ 3) := by
      have h8 := hIh0.ne'
      field_simp
    rw [h7]
    exact mul_le_mul_of_nonneg_right hΛ (div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hd0.le _))
  obtain ⟨hε, _, _⟩ := price_core_range E hE hN2
  have hed : E.ε N ≤ I.d / 16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hd0 : 0 ≤ I.d := by change (0:ℝ) ≤ scd N; unfold scd powScale; positivity
  have hεd : E.ε N ≤ dPlus I.h N := by linarith [ratio_d_le_near I hN2 (Or.inl hI)]
  have hdh : dPlus I.h N ≤ I.h := by
    change dPlus (scH N) N ≤ scH N
    have h4 : (N:ℝ) * scH N = (N:ℝ) ^ (1 + (-260880) * eta) := by
      rw [Real.rpow_add hn, Real.rpow_one]; unfold scH powScale; norm_num
    unfold dPlus
    rw [h4, ← Real.rpow_mul hn.le]
    unfold scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hy1 : wts_y N ≤ 1 := by
    refine hyu.trans ?_
    have := hbig N (by omega)
    linarith
  have hτ1 : scTau N ≤ 1 := by
    unfold scTau powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hτh : scTau N * scH N ≤ scD N := by
    unfold scTau scH scD powScale
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hdw : ∀ i ∈ S₀, ∀ k ∈ S₀, (∫ u in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖) ^ 2) ≤
      16 * I.pb E back (Z (I.from' back) i) (Z (I.from' back) k) := fun i hi k hk =>
    (hdwell N (by omega) hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) k)
      ((hl.prices back).1.speed i hi) ((hl.prices back).1.speed k hk)).1
  have hS'0 : S' ⊆ S₀ := hS'.trans (hS₁.trans hl.sub)
  -- the force differences
  set Fd := C₁ * L ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) with hFdd
  have hfd' := hfd (nearK E χ N) (by simp) back
  have hfd0 (i k : Fin N) : 0 ≤ I.fdiff E Z (nearK E χ N) back i k :=
    intervalIntegral.integral_nonneg ht.order fun u _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)
  have hFd : ∑ i ∈ S', ∑ k ∈ S'.erase i, I.fdiff E Z (nearK E χ N) back i k ≤ Fd := by
    refine le_trans ?_ hfd'
    refine (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ _)) (fun k _ _ => hfd0 i k)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hS' fun i _ _ => sum_nonneg fun k _ => hfd0 i k
  have hFd0 : 0 ≤ Fd := (sum_nonneg fun i _ => sum_nonneg fun k _ => hfd0 i k).trans hFd
  have hmain := wts_step χ hχ E hE N hN2 I ht' hI Z hZ back S₀ S' hS'0 hQ1 hC₄.le hΛQ hLQ (hl.prices back).1 s hs hss hfar
    (fun i => hWW R j hj back i) hMom hFd hFd0 hε hεd hdh hy1 hτ1 hτh hdw
  refine hmain.trans ?_
  -- numerics
  set h := scH N with hHd
  have h0 : 0 < h := by rw [hHd]; unfold scH powScale; positivity
  set p := likelihoodScale N with hpd
  have hsC : Real.sqrt h * CPlus (E.ε N) h (scd N) N ≤ 13 * p * (N:ℝ) ^ (-(2 / 100 : ℝ)) := wts_sqrt_CPlus hE.beta hNn
  have hY : 1 + wts_y N * Real.sqrt (N * h) ≤ 3 * (N:ℝ) ^ (76 / 1000 : ℝ) := by
    have : 1 ≤ (N:ℝ) ^ (76 / 1000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  set W := (N:ℝ) ^ (-(2 / 100 : ℝ)) with hW'
  have hW0 : 0 ≤ W := by positivity
  have h76 : (N:ℝ) ^ (76 / 1000 : ℝ) ≤ p * W := by
    rw [hpd, hW']
    change _ ≤ (N:ℝ) ^ (100315 * eta) * _
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hQ0 : 0 ≤ Q := by linarith
  have T1 : Q * Real.sqrt h * Fd ≤ (13 * C₁ * A * L ^ (e * 3)) * (p * h * W) := by
    have e1 : Q * Real.sqrt h * Fd = (Q * (C₁ * L ^ m) * h) * (Real.sqrt h * CPlus (E.ε N) h (scd N) N) := by
      rw [hFdd]; ring
    rw [e1]
    have h4 : Q * (C₁ * L ^ m) ≤ C₁ * A * L ^ (e * 3) := by
      have h5 : L ^ e * L ^ m ≤ L ^ (e * 3) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ A * C₁ by positivity)
      rw [hQd]
      exact le_of_eq_of_le (by ring) (h6.trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left hsC (mul_nonneg (mul_nonneg hQ0 (mul_nonneg hC₁.le (pow_nonneg (by linarith) _))) h0.le)).trans ?_
    have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ h * (13 * p * W) by positivity)
    exact le_of_eq_of_le (by ring) (h7.trans_eq (by ring))
  have T2 : Q ^ 3 * K2 * h * (1 + wts_y N * Real.sqrt (N * h)) ≤ (K2 * A ^ 3 * 3 * L ^ (e * 3)) * (p * h * W) := by
    have e1 : Q ^ 3 = A ^ 3 * L ^ (e * 3) := by rw [hQd, mul_pow, pow_mul]
    rw [e1]
    have h4 : 1 + wts_y N * Real.sqrt (N * h) ≤ 3 * (p * W) := hY.trans (mul_le_mul_of_nonneg_left h76 (by norm_num))
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ A ^ 3 * L ^ (e * 3) * K2 * h from
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) hK20.le) h0.le)
    exact h5.trans_eq (by ring)
  have hlogN : Cf * (13 * C₁ * A + K2 * A ^ 3 * 3) * L ^ (e * 3) ≤ (N:ℝ) ^ (1 / 100 : ℝ) := hlog N (by omega)
  have hfinal : Cf * (Q * Real.sqrt h * Fd + Q ^ 3 * K2 * h * (1 + wts_y N * Real.sqrt (N * h))) ≤
      (N:ℝ) ^ (1 / 100 : ℝ) * (p * h * W) := by
    have h4 := mul_le_mul_of_nonneg_left (add_le_add T1 T2) hCf.le
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_right hlogN (show 0 ≤ p * h * W from
      mul_nonneg (mul_nonneg (by linarith) h0.le) hW0)
    exact le_of_eq_of_le (by ring) h5
  refine hfinal.trans_eq ?_
  have h6 : (N:ℝ) ^ (1 / 100 : ℝ) * W = (N:ℝ) ^ (-(1 / 100 : ℝ)) := by
    rw [hW', ← Real.rpow_add hn]; norm_num
  rw [← h6]; ring

end ChaosF.Proofs
