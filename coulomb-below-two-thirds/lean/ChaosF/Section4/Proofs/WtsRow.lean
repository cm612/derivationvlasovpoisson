module

public import ChaosF.Section4.Proofs.WtsDet

/-! The time integral of the centred row of `K^R` over a list. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos ChaosF.S4
open scoped ENNReal

variable {N : ℕ}

/-- Bounds for the mean fields of `K^R`, `P` and `F`. -/
theorem wts_mean_bounds {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {χ : ℝ → ℝ} {y : ℝ} (hk : wts_KernFacts E χ N y)
    (hε : 0 < E.ε N) (hτ : 0 < scTau N) (hy : 0 < y) {u : ℝ} (hu : u ∈ paddedWindow E.T pad) (x : Pos) :
    ‖forceMean (wts_P E χ N y) E.f u x‖ ≤ 16 * Real.pi * wts_M Cf cf * y ^ 2 ∧
    ‖forceMean (wts_F E χ N y) E.f u x‖ ≤ 16 * Real.pi * wts_M Cf cf * (scTau N ^ 2 + y ^ 2) ∧
    forceMean (nearK E χ N) E.f u x = forceMean (wts_P E χ N y) E.f u x + forceMean (wts_F E χ N y) E.f u x := by
  have hf := hE.data
  have key (K : Pos → Pos) (hKc : Continuous K) (hKo : ∀ x, K (-x) = -K x) (hKle : ∀ x, ‖K x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2)
      (R : ℝ) (hR : 0 < R) (hsupp : ∀ x, R ≤ ‖x‖ → K x = 0) :
      ‖forceMean K E.f u x‖ ≤ 4 * Real.pi * wts_M Cf cf * R ^ 2 := by
    have hM : ∀ x, ‖K x‖ ≤ 2 / (E.ε N) ^ 2 := fun x => (hKle x).trans (by
      gcongr
      exact le_max_left _ _)
    have hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ 2 / ‖x‖ ^ 2 := fun x hx => (hKle x).trans (by
      have := norm_pos_iff.mpr hx
      gcongr
      exact le_max_right _ _)
    refine (cur_forceMean_bound hf hu K hKc hKo _ hM R 2 hR (by norm_num) hsupp hdec x).trans (le_of_eq ?_)
    unfold wts_M
    ring
  have h1 := key _ hk.P_cont hk.P_odd hk.P_le (2 * y) (by positivity) hk.P_supp
  have h2 := key _ hk.R_cont hk.R_odd hk.R_le (2 * scTau N) (by positivity) hk.R_supp
  have hb (K : Pos → Pos) (hKc : Continuous K) (hKle : ∀ x, ‖K x‖ ≤ 2 / (max (E.ε N) ‖x‖) ^ 2) :
      Integrable (fun z : Phase => K (x - z.1)) (markLaw E.f u) := by
    haveI := (dns_markLaw_facts hf.toDensData u hu).1
    refine Integrable.of_bound (hKc.measurable.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable (2 / (E.ε N) ^ 2)
      (Filter.Eventually.of_forall fun z => (hKle _).trans ?_)
    gcongr
    exact le_max_left _ _
  have hadd : forceMean (nearK E χ N) E.f u x = forceMean (wts_P E χ N y) E.f u x + forceMean (wts_F E χ N y) E.f u x := by
    unfold forceMean
    rw [← integral_add (hb _ hk.P_cont hk.P_le) (hb _ hk.F_cont hk.F_le)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change nearK E χ N (x - z.1) = wts_P E χ N y (x - z.1) + wts_F E χ N y (x - z.1)
    unfold wts_F
    rw [add_sub_cancel]
  refine ⟨h1.trans (le_of_eq (by ring)), ?_, hadd⟩
  have he : forceMean (wts_F E χ N y) E.f u x = forceMean (nearK E χ N) E.f u x - forceMean (wts_P E χ N y) E.f u x := by
    rw [hadd, add_sub_cancel_left]
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq (by ring)))

theorem wts_row_bound (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (χ : ℝ → ℝ) (I : Step N) (hI : I.InTime E.T)
    (hlen : I.b - I.a ≤ I.h) (hh : 0 < I.h) (Z : ℝ → Config N) (back : Bool) (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) {y : ℝ} (hy : 0 < y)
    (hk : wts_KernFacts E χ N y) (hε : 0 < E.ε N) (hτ : 0 < scTau N) (hq : charge N * N ≤ 1)
    (hεd : E.ε N ≤ dPlus I.h N)
    (hdw : ∀ i ∈ S₀, ∀ j ∈ S₀, (∫ u in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) ^ 2) ≤
      16 * I.pb E back (Z (I.from' back) i) (Z (I.from' back) j))
    {T Mom : ℝ} (hT : ∀ i, (∫ u in I.a..I.b, ‖wts_row E χ y (I.from' back) u (Z (I.from' back)) i‖) ≤ T)
    (hMom : ((Sᶜ).card : ℝ) ≤ Mom) (i : Fin N) (hi : i ∈ S) :
    (∫ u in I.a..I.b, ‖wts_W E χ (fun u j => (I.ref E Z back u j).1) S u i‖) ≤
      32 * ∑ j ∈ (S₀.erase i).filter (fun j => I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
          I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)
      + 4 * y * I.h * ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j)
      + I.h * (16 * Real.pi * wts_M Cf cf * y ^ 2) + T
      + I.h * (Mom * (charge N * (2 / y ^ 2 + 16 * Real.pi * wts_M Cf cf * (scTau N ^ 2 + y ^ 2)))) := by
  have hf := hE.data
  have hsub : Icc I.a I.b ⊆ paddedWindow E.T pad := prc_Icc_sub_window hE hI
  have hfm : I.from' back ∈ paddedWindow E.T pad := hsub (prc_from'_mem hI back)
  set z := Z (I.from' back) with hz
  set x := fun (u : ℝ) (j : Fin N) => (I.ref E Z back u j).1 with hx
  have hq0 : 0 ≤ charge N := by unfold charge; positivity
  set q := charge N with hqd
  set GP := 16 * Real.pi * wts_M Cf cf * y ^ 2 with hGP
  set GF := 16 * Real.pi * wts_M Cf cf * (scTau N ^ 2 + y ^ 2) with hGF
  have hMw : 0 ≤ wts_M Cf cf := wts_M_nonneg _ _
  have hGP0 : 0 ≤ GP := by positivity
  have hGF0 : 0 ≤ GF := by positivity
  set Fk := wts_F E χ N y with hFk
  set Pk := wts_P E χ N y with hPk
  have hxc (j : Fin N) : ContinuousOn (fun u => x u j) (Icc I.a I.b) := by
    have h1 : ContinuousOn (fun u : ℝ => (u, I.from' back, z j)) (Icc I.a I.b) := (continuous_id.prodMk continuous_const).continuousOn
    exact (hE.flow.joint_continuous.comp h1 (fun u hu => ⟨hsub hu, hfm, mem_univ _⟩)).fst
  have hint {g : ℝ → ℝ} (hg : ContinuousOn g (Icc I.a I.b)) : IntervalIntegrable g volume I.a I.b :=
    hg.intervalIntegrable_of_Icc hI.order
  have hPc (j : Fin N) : ContinuousOn (fun u => ‖Pk (x u i - x u j)‖) (Icc I.a I.b) :=
    (hk.P_cont.comp_continuousOn ((hxc i).sub (hxc j))).norm
  -- the centred far row as a continuous function
  have hrc : ContinuousOn (fun u => ‖wts_row E χ y (I.from' back) u z i‖) (Icc I.a I.b) := by
    have hFb : ∀ w, ‖Fk w‖ ≤ 2 / y ^ 2 := hk.F_cap
    refine ContinuousOn.norm ?_
    change ContinuousOn (fun u => q • ∑ k ∈ univ.erase i, (Fk (x u i - x u k) - forceMean Fk E.f u (x u i))) (Icc I.a I.b)
    refine (continuousOn_finsetSum _ fun k _ => ?_).const_smul q
    exact (hk.F_cont.comp_continuousOn ((hxc i).sub (hxc k))).sub (wts_mean_cont hf hE.flow hk.F_cont hFb hI.order hsub (hxc i))
  set nr := (S₀.erase i).filter (fun j => I.near E back (z i) (z j)) with hnr
  set tail := Mom * (q * (2 / y ^ 2 + GF)) with htail
  have hpt (u : ℝ) (hu : u ∈ Icc I.a I.b) : ‖wts_W E χ x S u i‖ ≤
      (∑ j ∈ S.erase i, q * ‖Pk (x u i - x u j)‖) + GP + ‖wts_row E χ y (I.from' back) u z i‖ + tail := by
    have huw := hsub hu
    have hG := wts_mean_bounds hE hk hε hτ hy huw (x u i)
    have he : wts_W E χ x S u i = q • (∑ j ∈ S.erase i, Pk (x u i - x u j)) - (q * (S.erase i).card) • forceMean Pk E.f u (x u i)
        + wts_row E χ y (I.from' back) u z i - q • (∑ k ∈ Sᶜ, (Fk (x u i - x u k) - forceMean Fk E.f u (x u i))) := by
      have h := wts_W_split Fk Pk S (x u) i hi q (forceMean Pk E.f u (x u i)) (forceMean Fk E.f u (x u i))
      have h2 : wts_row E χ y (I.from' back) u z i = q • ∑ k ∈ univ.erase i, (Fk (x u i - x u k) - forceMean Fk E.f u (x u i)) := rfl
      rw [h2, ← h]
      unfold wts_W
      refine congrArg _ (sum_congr rfl fun j _ => ?_)
      rw [← hG.2.2]
      congr 1
      change nearK E χ N (x u i - x u j) = Pk (x u i - x u j) + (nearK E χ N (x u i - x u j) - Pk (x u i - x u j))
      rw [add_sub_cancel]
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) le_rfl)) ?_)
    · rw [norm_smul, Real.norm_of_nonneg hq0, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq0
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
      have h2 : q * ((S.erase i).card : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)) hq0).trans hq
      exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hG.1
    · rw [norm_smul, Real.norm_of_nonneg hq0]
      have h1 : ‖∑ k ∈ Sᶜ, (Fk (x u i - x u k) - forceMean Fk E.f u (x u i))‖ ≤ Mom * (2 / y ^ 2 + GF) := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2 / y ^ 2 + GF) (fun k _ => ?_)).trans ?_)
        · exact (norm_sub_le _ _).trans (add_le_add (hk.F_cap _) hG.2.1)
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hMom (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 hq0).trans_eq (by rw [htail]; ring)
  have hPint (j : Fin N) : IntervalIntegrable (fun u => q * ‖Pk (x u i - x u j)‖) volume I.a I.b := (hint (hPc j)).const_mul _
  have hsumc : ContinuousOn (fun u => ∑ j ∈ S.erase i, q * ‖Pk (x u i - x u j)‖) (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hPc j)
  have hWc : ContinuousOn (fun u => ‖wts_W E χ x S u i‖) (Icc I.a I.b) := by
    refine ContinuousOn.norm ?_
    change ContinuousOn (fun u => q • ∑ j ∈ S.erase i, (nearK E χ N (x u i - x u j) - forceMean (nearK E χ N) E.f u (x u i))) (Icc I.a I.b)
    refine (continuousOn_finsetSum _ fun j _ => ?_).const_smul q
    have hM : ∀ w, ‖nearK E χ N w‖ ≤ 2 / (E.ε N) ^ 2 := fun w => (hk.R_le w).trans (by
      gcongr
      exact le_max_left _ _)
    exact (hk.R_cont.comp_continuousOn ((hxc i).sub (hxc j))).sub (wts_mean_cont hf hE.flow hk.R_cont hM hI.order hsub (hxc i))
  have i1 := hint hsumc
  have i2 : IntervalIntegrable (fun _ : ℝ => GP) volume I.a I.b := intervalIntegrable_const
  have i3 := hint hrc
  have i4 : IntervalIntegrable (fun _ : ℝ => tail) volume I.a I.b := intervalIntegrable_const
  have hmain := intervalIntegral.integral_mono_on hI.order (hint hWc) (((i1.add i2).add i3).add i4) hpt
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
    smul_eq_mul, intervalIntegral.integral_finsetSum (fun j _ => hPint j)] at hmain
  -- the pairs
  have hpair (j : Fin N) (hj : j ∈ S₀.erase i) : (∫ u in I.a..I.b, q * ‖Pk (x u i - x u j)‖) ≤
      (if I.near E back (z i) (z j) then 32 * I.pb E back (z i) (z j) else 0) +
        4 * y * I.h * I.Bker E back (dPlus I.h N) (z i) (z j) := by
    have hjS : j ∈ S₀ := mem_of_mem_erase hj
    have hb0 : 0 ≤ I.pb E back (z i) (z j) := by
      have h := hdw i (hS hi) j hjS
      have h0 : 0 ≤ ∫ u in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) ^ 2 :=
        integral_nonneg fun _ => div_nonneg hq0 (sq_nonneg _)
      linarith
    have hdp : 0 < dPlus I.h N := hε.trans_le hεd
    have hmc (r : ℝ) (hr : 0 < r) (n : ℕ) : ContinuousOn (fun u => ((max r ‖x u i - x u j‖) ^ n)⁻¹) (Icc I.a I.b) := by
      have h1 : ContinuousOn (fun u => max r ‖x u i - x u j‖) (Icc I.a I.b) :=
        ContinuousOn.sup continuousOn_const ((hxc i).sub (hxc j)).norm
      refine (h1.pow n).inv₀ fun u _ => ?_
      exact (pow_pos (lt_of_lt_of_le hr (le_max_left _ _)) n).ne'
    have hB0 : 0 ≤ I.Bker E back (dPlus I.h N) (z i) (z j) := by
      unfold Step.Bker
      refine mul_nonneg (div_nonneg hq0 hh.le) (intervalIntegral.integral_nonneg hI.order fun u _ => ?_)
      exact inv_nonneg.mpr (pow_nonneg (hdp.le.trans (le_max_left _ _)) _)
    have hyB : 0 ≤ 4 * y * I.h * I.Bker E back (dPlus I.h N) (z i) (z j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy.le) hh.le) hB0
    by_cases hn : I.near E back (z i) (z j)
    · rw [if_pos hn]
      refine le_trans ?_ (le_add_of_nonneg_right hyB)
      have h2 : ContinuousOn (fun u => 2 * (q / (max (E.ε N) ‖x u i - x u j‖) ^ 2)) (Icc I.a I.b) := by
        simp only [div_eq_mul_inv]
        exact continuousOn_const.mul (continuousOn_const.mul (hmc _ hε 2))
      refine (intervalIntegral.integral_mono_on hI.order (hPint j) (hint h2) (fun u _ => ?_)).trans ?_
      · exact (mul_le_mul_of_nonneg_left (hk.P_le _) hq0).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hI.order, ← integral_Icc_eq_integral_Ioc]
        linarith [hdw i (hS hi) j hjS]
    · rw [if_neg hn, zero_add]
      have hfar (u : ℝ) (hu : u ∈ Icc I.a I.b) : dPlus I.h N < ‖x u i - x u j‖ := by
        have hpr : dPlus I.h N < I.pr E back (z i) (z j) := not_le.mp hn
        have hle : I.pr E back (z i) (z j) ≤ max (E.ε N) ‖x u i - x u j‖ := by
          unfold Step.pr
          refine csInf_le ⟨E.ε N, ?_⟩ ⟨u, hu, rfl⟩
          rintro _ ⟨v, _, rfl⟩
          exact le_max_left _ _
        rcases lt_max_iff.mp (hpr.trans_le hle) with h | h
        · exact absurd h (not_lt.mpr hεd)
        · exact h
      have h2 : ContinuousOn (fun u => 4 * y * (q * ((max (dPlus I.h N) ‖x u i - x u j‖) ^ 3)⁻¹)) (Icc I.a I.b) :=
        continuousOn_const.mul (continuousOn_const.mul (hmc _ hdp 3))
      refine (intervalIntegral.integral_mono_on hI.order (hPint j) (hint h2) (fun u hu => ?_)).trans_eq ?_
      · have hr := hfar u hu
        have hr0 : 0 < ‖x u i - x u j‖ := hdp.trans hr
        rw [max_eq_right hr.le]
        set r := ‖x u i - x u j‖ with hrd
        have h3 : ‖Pk (x u i - x u j)‖ ≤ 4 * y * (r ^ 3)⁻¹ := by
          by_cases hry : 2 * y ≤ r
          · have h0 : Pk (x u i - x u j) = 0 := hk.P_supp _ hry
            rw [h0, norm_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) hy.le) (inv_nonneg.mpr (pow_nonneg hr0.le _))
          · refine (hk.P_le _).trans ?_
            rw [← hrd, max_eq_right (hεd.trans hr.le), ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hr0 _)]
            have h4 : r ≤ 2 * y := (not_le.mp hry).le
            have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * r ^ 2 by positivity)
            nlinarith [h5]
        exact (mul_le_mul_of_nonneg_left h3 hq0).trans_eq (by ring)
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        unfold Step.Bker
        change 4 * y * (q * ∫ u in I.a..I.b, ((max (dPlus I.h N) ‖x u i - x u j‖) ^ 3)⁻¹) =
          4 * y * I.h * (q / I.h * ∫ u in I.a..I.b, ((max (dPlus I.h N) ‖x u i - x u j‖) ^ 3)⁻¹)
        field_simp
  have hsum : ∑ j ∈ S.erase i, (∫ u in I.a..I.b, q * ‖Pk (x u i - x u j)‖) ≤
      32 * ∑ j ∈ nr, I.pb E back (z i) (z j) + 4 * y * I.h * ∑ j ∈ S₀.erase i, I.Bker E back (dPlus I.h N) (z i) (z j) := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hS) (fun j _ _ => ?_)).trans ?_
    · exact intervalIntegral.integral_nonneg hI.order fun _ _ => mul_nonneg hq0 (norm_nonneg _)
    · refine (sum_le_sum hpair).trans_eq ?_
      rw [sum_add_distrib, ← sum_filter, ← hnr, ← mul_sum, ← mul_sum]
  have hGPh : (I.b - I.a) * GP ≤ I.h * GP := mul_le_mul_of_nonneg_right hlen hGP0
  have htail0 : 0 ≤ tail := mul_nonneg ((Nat.cast_nonneg _).trans hMom) (mul_nonneg hq0 (by positivity))
  have htl : (I.b - I.a) * tail ≤ I.h * tail := mul_le_mul_of_nonneg_right hlen htail0
  have hTi := hT i
  linarith

end ChaosF.Proofs
