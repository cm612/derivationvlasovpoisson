module

public import ChaosF.Section4.Proofs.SttA
public import ChaosF.Section4.Proofs.SttD
public import ChaosF.Section4.Proofs.WtsKern

/-! # `signed_to_triple`, P2c (first part): the linearisation term as a sum of Taylor remainders -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF ChaosF.S4

/-- Exchange of the two labels in a sum over distinct pairs. -/
lemma stt_sum_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = ∑ i ∈ S, ∑ j ∈ S.erase i, f j i :=
  sum_comm' fun i j => by simp only [mem_erase, ne_eq, eq_comm]; tauto

/-- The derivative of an odd map is even. -/
lemma stt_fderiv_even {K : Pos → Pos} (hK : ∀ x, K (-x) = -K x) (y : Pos) : fderiv ℝ K (-y) = fderiv ℝ K y := by
  have h : K ∘ (ContinuousLinearEquiv.neg ℝ : Pos ≃L[ℝ] Pos) = fun x => -K x := funext hK
  have h1 := (ContinuousLinearEquiv.neg ℝ : Pos ≃L[ℝ] Pos).comp_right_fderiv (f := K) (x := y)
  rw [h, fderiv_fun_neg] at h1
  ext v : 1
  have h2 := DFunLike.congr_fun h1 v
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.neg_apply, map_neg, neg_inj] at h2
  exact h2.symm

/-- **The linearisation term** is bounded by the integrated Taylor remainders of the pairs. -/
theorem stt_tLin_le {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hε : 0 < E.ε N) (hN : 2 ≤ N) (I : Step N) (ht : I.InTime E.T) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (back : Bool) (S : Finset (Fin N)) :
    |stt_tLin χ N E Z I back S| ≤ Cf * ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in I.a..I.b,
      charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) ((I.ref E Z back t i).1 - (I.ref E Z back t j).1)‖ := by
  set K := nearK E χ N with hKd
  set r := stt_r E N with hrd
  have hr : 0 < r := by
    rw [hrd]; unfold stt_r powScale
    exact mul_pos hε (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
  have hq : 0 ≤ charge N := inv_nonneg.2 (Nat.cast_nonneg _)
  have hKc : Continuous K := stt_nearK_cont hE hχ hε
  have hKo : ∀ x, K (-x) = -K x := fun x => by
    rw [hKd]; unfold nearK
    exact wts_radial_odd χ (fun x => wts_core_odd _ _ x) _ x
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ.2 t).continuousAt
  have hzc (k : Fin N) : ContinuousOn (fun t => (Z t k).1) (Icc I.a I.b) := ((continuous_apply k).comp hZc).fst.continuousOn
  have hrc (k : Fin N) : ContinuousOn (fun t => I.ref E Z back t k) (Icc I.a I.b) := stt_ref_cont hE Z I ht back k
  set s := fun (k : Fin N) (t : ℝ) => score E.f t (I.ref E Z back t k) with hsd
  have hs (k : Fin N) : ContinuousOn (s k) (Icc I.a I.b) := by
    have h := RepulsiveChaos.tp_score_continuousOn hE.data.toRepulsive
    exact h.comp (continuousOn_id.prodMk (hrc k)) fun t ht' => ⟨stt_sub_window hE I ht ht', mem_univ _⟩
  set x := fun (i j : Fin N) (t : ℝ) => (Z t i).1 - (Z t j).1 with hxd
  set y := fun (i j : Fin N) (t : ℝ) => (I.ref E Z back t i).1 - (I.ref E Z back t j).1 with hyd
  set d := fun (i : Fin N) (t : ℝ) => (Z t i).1 - (I.ref E Z back t i).1 with hdd
  set D := fun (v : Pos) => (1 - χ (‖v‖ / r)) • fderiv ℝ K v with hDd
  have hxc (i j : Fin N) : ContinuousOn (x i j) (Icc I.a I.b) := (hzc i).sub (hzc j)
  have hyc (i j : Fin N) : ContinuousOn (y i j) (Icc I.a I.b) := (hrc i).fst.sub (hrc j).fst
  have hdc (i : Fin N) : ContinuousOn (d i) (Icc I.a I.b) := (hzc i).sub (hrc i).fst
  have hDy (i j : Fin N) : ContinuousOn (fun t => D (y i j t)) (Icc I.a I.b) :=
    (stt_sharp_cont hE hχ hε hr).comp_continuousOn (hyc i j)
  have hDeven (v : Pos) : D (-v) = D v := by
    simp only [hDd, norm_neg, stt_fderiv_even hKo]
  have hyn (i j : Fin N) (t : ℝ) : y j i t = -y i j t := (neg_sub _ _).symm
  set F := fun (i j : Fin N) (t : ℝ) => charge N * inner ℝ (s i t) (K (x i j t) - K (y i j t)) with hFd
  set G := fun (i j : Fin N) (t : ℝ) => charge N * inner ℝ (s i t) (D (y i j t) (d i t)) with hGd
  set G' := fun (i j : Fin N) (t : ℝ) => charge N * inner ℝ (s j t) (D (y i j t) (d i t)) with hG'd
  set R := fun (i j : Fin N) (t : ℝ) => stt_rem E χ N (x i j t) (y i j t) with hRd
  have hFc (i j : Fin N) : ContinuousOn (F i j) (Icc I.a I.b) :=
    continuousOn_const.mul ((hs i).inner ((hKc.comp_continuousOn (hxc i j)).sub (hKc.comp_continuousOn (hyc i j))))
  have hGc (i j : Fin N) : ContinuousOn (G i j) (Icc I.a I.b) :=
    continuousOn_const.mul ((hs i).inner ((hDy i j).clm_apply (hdc i)))
  have hG'c (i j : Fin N) : ContinuousOn (G' i j) (Icc I.a I.b) :=
    continuousOn_const.mul ((hs j).inner ((hDy i j).clm_apply (hdc i)))
  have hRc (i j : Fin N) : ContinuousOn (R i j) (Icc I.a I.b) := by
    refine ((hKc.comp_continuousOn (hxc i j)).sub (hKc.comp_continuousOn (hyc i j))).sub
      ((hDy i j).clm_apply ((hxc i j).sub (hyc i j))) |>.congr fun t _ => ?_
    simp only [hRd, stt_rem, hDd, Pi.sub_apply, Function.comp_apply, ← hKd, ← hrd]
    rfl
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc I.a I.b)) : IntervalIntegrable f volume I.a I.b :=
    hf.intervalIntegrable_of_Icc ht.order
  have hRint (i j : Fin N) : IntervalIntegrable (fun t => charge N * ‖R i j t‖) volume I.a I.b :=
    hint (continuousOn_const.mul (hRc i j).norm)
  have hH (i j : Fin N) : (fun t => Step.Hform N E χ K r t (I.path E back t (Z (I.from' back) i))
      (I.path E back t (Z (I.from' back) j)) ((Z t i).1 - (I.ref E Z back t i).1)) = fun t => G i j t - G' i j t := by
    funext t
    change charge N * ((1 - χ (‖y i j t‖ / r)) * inner ℝ (s i t - s j t) (fderiv ℝ K (y i j t) (d i t))) = _
    simp only [hGd, hG'd, hDd]
    change _ = charge N * inner ℝ (s i t) ((1 - χ (‖y i j t‖ / r)) • (fderiv ℝ K (y i j t) (d i t))) -
      charge N * inner ℝ (s j t) ((1 - χ (‖y i j t‖ / r)) • (fderiv ℝ K (y i j t) (d i t)))
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left]
    ring
  have hW : I.signedWork E Z K back S = ∫ t in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, F i j t := by
    unfold Step.signedWork
    congr 1
    funext t
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
  have hHsum : stt_sumH E χ Z I back S (fun i _ t => (Z t i).1 - (I.ref E Z back t i).1) =
      ∫ t in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, (G i j t - G' i j t) := by
    unfold stt_sumH
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · refine sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (f := fun j t => G i j t - G' i j t)
        fun j _ => hint ((hGc i j).sub (hG'c i j))]
      exact sum_congr rfl fun j _ => by rw [← hKd, ← hrd, hH]
    · exact hint (continuousOn_finsetSum _ fun j _ => (hGc i j).sub (hG'c i j))
  have hFi : IntervalIntegrable (fun t => ∑ i ∈ S, ∑ j ∈ S.erase i, F i j t) volume I.a I.b :=
    hint (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => hFc i j)
  have hGi : IntervalIntegrable (fun t => ∑ i ∈ S, ∑ j ∈ S.erase i, (G i j t - G' i j t)) volume I.a I.b :=
    hint (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hGc i j).sub (hG'c i j))
  have hpt (t : ℝ) : (∑ i ∈ S, ∑ j ∈ S.erase i, F i j t) - ∑ i ∈ S, ∑ j ∈ S.erase i, (G i j t - G' i j t) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, charge N * inner ℝ (s i t) (R i j t) := by
    have hsw : ∑ i ∈ S, ∑ j ∈ S.erase i, G' i j t =
        ∑ i ∈ S, ∑ j ∈ S.erase i, charge N * inner ℝ (s i t) (D (y i j t) (d j t)) := by
      rw [stt_sum_swap]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [hG'd]
      rw [hyn i j, hDeven]
    have e (f g : Fin N → Fin N → ℝ) : ∑ i ∈ S, ∑ j ∈ S.erase i, (f i j - g i j) =
        (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) - ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
      simp only [sum_sub_distrib]
    rw [e (fun i j => G i j t) (fun i j => G' i j t), hsw, ← e, ← e]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hd : d i t - d j t = x i j t - y i j t := by simp only [hdd, hxd, hyd]; abel
    have hR : R i j t = K (x i j t) - K (y i j t) - D (y i j t) (d i t - d j t) := by
      rw [hd]; simp only [hRd, stt_rem, hDd, ← hKd, ← hrd]
      rfl
    rw [hR, map_sub (D (y i j t))]
    simp only [hFd, hGd, hdd, map_sub, inner_sub_right]
    ring
  have htl : stt_tLin χ N E Z I back S =
      ∫ t in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, charge N * inner ℝ (s i t) (R i j t) := by
    unfold stt_tLin
    rw [← hKd, hW, hHsum, ← intervalIntegral.integral_sub hFi hGi]
    exact intervalIntegral.integral_congr fun t _ => hpt t
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in I.a..I.b, charge N * ‖R i j t‖) =
      ∫ t in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, charge N * ‖R i j t‖ := by
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · exact sum_congr rfl fun i _ => (intervalIntegral.integral_finsetSum fun j _ => hRint i j).symm
    · exact hint (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hRc i j).norm)
  rw [htl]
  change _ ≤ Cf * ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in I.a..I.b, charge N * ‖R i j t‖
  rw [hsum, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.order (Filter.Eventually.of_forall fun t htm => ?_)
    (hint (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (hRc i j).norm)))
  have htm' : t ∈ Icc I.a I.b := Ioc_subset_Icc_self htm
  have hsb (k : Fin N) : ‖s k t‖ ≤ Cf := by
    have hb := hE.data.field_score_derivatives t (stt_sub_window hE I ht htm') (I.ref E Z back t k) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq, mul_left_comm Cf]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hsb i) (norm_nonneg _))) hq

end ChaosF.Proofs
