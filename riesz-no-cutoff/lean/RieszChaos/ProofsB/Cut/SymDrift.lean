module

public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.M3.IntegralDrift

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ContDiff

private theorem cut_sym_drift_integrand_meas {G : ℝ × Phase × Phase → ℝ}
    (hG : Measurable G) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (fun q : Phase × Phase => h⁻¹*(∫ u in (0:ℝ)..h,G (u,q))-G (0,q)) := by
  have hM : Measurable (fun q : (Phase × Phase) × ℝ => G (q.2,q.1)) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  have hI : Measurable (fun q : Phase × Phase => ∫ u in (0:ℝ)..h,G (u,q)) := by
    simp_rw [intervalIntegral.integral_of_le hh]
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  exact (hI.const_mul _).sub (hG.comp (measurable_const.prodMk measurable_id))

set_option maxHeartbeats 690000 in
theorem cut_sym_drift_pointwise (U : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data U R) (N : ℕ)
    {C r h s : ℝ} (hC : 0 ≤ C)
    (hvel : ∀ (u : ℝ),u∈Icc (0:ℝ) 1→∀ x y : Pos,
      let F (v : Pos×Pos) := cut_sym_Q U R N r (s+u)
        (U.flow.Φ (s+u) s (x,v.1)) (U.flow.Φ (s+u) s (y,v.2))
      ContDiff ℝ 3 F ∧ ∀ k ≤ 3,∀ v,‖iteratedFDeriv ℝ k F v‖≤
        mthree_major 2 C r U.flow.Φ s (x,v.1) (y,v.2) k u)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 U.T) :
    let p := micTriDrift U.T h (cut_sym_Q U R N r) U.flow.Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1, v) j) i.2
    let D (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
    (∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x, v) j)) ∧
    Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
    (∀ x j, ContDiff ℝ 1 (fun v : Pos => g (x, v) j)) ∧ Measurable (Function.uncurry D) ∧
    (∃ P Q B : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B ∧ (∀ i j, ‖p i j‖ ≤ P) ∧
      (∀ i j, ‖g i j‖ ≤ Q) ∧ ∀ i j, ‖D i j‖ ≤ B) ∧
    (∀ i j, ‖g i j‖ ≤ mthree_drift_envelope 2 C r h U.flow.Φ s i j) ∧
    (∀ i j, ‖D i j‖ ≤ (2 * (h / r)) *
      (h⁻¹ * (∫ u in (0 : ℝ)..h, varSupGradBound 2 C r U.flow.Φ s i j u)) +
        varSupGradBound 2 C r U.flow.Φ s i j 0) := by
  intro p g D
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval U.T := ⟨hs.1, by linarith [hs.2]⟩
  let J (x y : Pos) := fun q : Pos × Pos => p (x,q.1) (y,q.2)
  have hjet (x y : Pos) := (cut_sym_velocity_integrals_of_meas U (cut_sym_Q U R N r) hC (cut_sym_advected_meas U R H N hr s) hvel hr hrh hh1 hs x y).2
  have hreg (x y : Pos) : ContDiff ℝ 3 (J x y) := (hjet x y).1
  have hpd (x : Pos) (j : Phase) :
      Differentiable ℝ (fun v : Pos => p (x,v) j) :=
    ((hreg x j.1).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hpm : Measurable (Function.uncurry p) := by
    have hmG := cut_sym_drift_integrand_meas
      (cut_sym_advected_meas U R H N hr s) hh.le
    simpa only [p,micTriDrift,Function.uncurry_def,add_zero,
      micClamp_of_mem hs',U.flow.characteristic.identity s hs'] using hmG
  have hmark (x : Pos) (j : Phase) :
      ContDiff ℝ 2 (fun v => g (x,v) j) ∧ ∀ v,
        ‖g (x,v) j‖ ≤ ‖iteratedFDeriv ℝ 1 (J x j.1) (v,j.2)‖ ∧
        ‖D (x,v) j‖ ≤ ‖iteratedFDeriv ℝ 2 (J x j.1) (v,j.2)‖ := by
    have hm := mthree_marked_velocity_mapped_jets
      (ContinuousLinearMap.id ℝ (Pos →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le
      (hreg x j.1) false j.2
    refine ⟨hm.1, fun v => ⟨(hm.2 v).1, (hm.2 v).2.1⟩⟩
  have hgm : Measurable (Function.uncurry g) := mthree_measurable_first_velocity hpm hpd
  have hDm : Measurable (Function.uncurry D) :=
    mthree_measurable_first_velocity hgm (fun x j => (hmark x j).1.differentiable (by norm_num))
  have hbound (i j : Phase) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (J i.1 j.1) (i.2,j.2)‖ ≤
        h⁻¹ * (∫ u in 0..h, mthree_major 2 C r U.flow.Φ s i j k u) +
          mthree_major 2 C r U.flow.Φ s i j k 0 :=
    (hjet i.1 j.1).2 (i.2,j.2) k hk
  have hzero : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh.le⟩
  let A (k : ℕ) := h⁻¹ * (h * mthree_cap 2 C r h k) + mthree_cap 2 C r h k
  have hA (k : ℕ) : 0 ≤ A k := by
    have hc : 0 ≤ mthree_cap 2 C r h k := by unfold mthree_cap; positivity
    dsimp [A]
    positivity
  have hcapIntegral (i j : Phase) (k : ℕ) :
      (∫ u in (0:ℝ)..h, mthree_major 2 C r U.flow.Φ s i j k u) ≤
        h * mthree_cap 2 C r h k := by
    have hi := cut_sym_major_integrable U hC hr hh.le s i j k
    have hh := intervalIntegral.integral_mono_on hh.le hi intervalIntegrable_const
      (fun u hu => mthree_major_le hC hr hu 2 U.flow.Φ s i j k)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  have hcap (i j : Phase) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (J i.1 j.1) (i.2,j.2)‖ ≤ A k :=
    (hbound i j k hk).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hcapIntegral i j k)
        (inv_nonneg.mpr hh.le))
      (mthree_major_le hC hr hzero 2 U.flow.Φ s i j k))
  refine ⟨hpd, hpm, hgm, fun x j => (hmark x j).1.of_le (by norm_num), hDm,
    ⟨A 0, A 1, A 2, hA 0, hA 1, hA 2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    simpa only [norm_iteratedFDeriv_zero] using hcap i j 0 (by decide)
  · exact fun i j => ((hmark i.1 j).2 i.2).1.trans (hcap i j 1 (by decide))
  · exact fun i j => ((hmark i.1 j).2 i.2).2.trans (hcap i j 2 (by decide))
  · intro i j
    have hj := ((hmark i.1 j).2 i.2).1.trans (hbound i j 1 (by decide))
    simpa only [mthree_drift_envelope, mthree_major_one hr i j] using hj
  · intro i j
    refine (((hmark i.1 j).2 i.2).2.trans (hbound i j 2 (by decide))).trans ?_
    have htime : (∫ u in (0:ℝ)..h,mthree_major 2 C r U.flow.Φ s i j 2 u) ≤
        (2*(h/r)) * (∫ u in (0:ℝ)..h,varSupGradBound 2 C r U.flow.Φ s i j u) := by
      have hi := cut_sym_major_integrable U hC hr hh.le s i j
      have h1 := hi 1
      rw [mthree_major_one hr i j] at h1
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hh.le (hi _) (h1.const_mul _)
      intro u hu
      rw [show (2:ℕ) = 1+1 by decide,mthree_major_succ hr,pow_one]
      exact mul_le_mul_of_nonneg_right
        (by rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith [hu.2]) hr.le)
        (varSup_grad_nonneg hC hr U.flow.Φ s i j hu.1)
    have hterm := mul_le_mul_of_nonneg_left htime (inv_nonneg.mpr hh.le)
    have hmajor₀ : mthree_major 2 C r U.flow.Φ s i j 2 0 = varSupGradBound 2 C r U.flow.Φ s i j 0 := by
      simpa only [add_zero, div_self hr.ne', one_pow, one_mul] using
        (mthree_major_succ (α := 2) (C := C) hr U.flow.Φ s i j 1 0)
    rw [hmajor₀]
    apply add_le_add_left
    simpa only [pow_one, mthree_moment_envelope, mul_left_comm h⁻¹ (2 * (h / r))] using hterm

end RieszChaos.ProofsB
