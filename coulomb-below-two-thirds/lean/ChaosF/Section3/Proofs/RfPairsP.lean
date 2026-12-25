module

public import ChaosF.Section3.Proofs.RfPairsC

/-! # Part F, Section 3: the pointwise class decomposition of `rf_pr_point` (FILE RfPairsP, prefix `rf_pp_`)

Classes `C0` (`rf_pp_c0`) and `C3` (`rf_pp_c3`) and the final split `rf_pr_point`; the classes `C1`, `C2` and the
definitions are in RfPairsC.lean. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Class `C3`: the kinetic instances `(i,l,cell)` at the scales `2^a` (speed) and `2^b` (separation). -/
lemma rf_pp_c3 {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T Xm : ℝ} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (hX : ∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) (hH : rf_Heights ζ P A γ T H)
    {i : Fin N} (hi : i ∈ A) {s : ℝ} (hs : s ∈ rf_central P T) {K : ℕ}
    (hJK : P.J ≤ 2 ^ K) (hKv : 2 * Xm / P.W ≤ 2 ^ K) (hKR : 1 + 2 * Xm / P.ε ≤ 2 ^ K) :
    ∑ l ∈ rf_pp_C3 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤
      ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
        rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := by
  have hlam := hP.lam_pos
  have hε := hP.ε_pos
  have hW := hP.W_pos
  have hτ := rf_pp_tau hP
  have hJ1 := hP.one_le_J
  have hsT : s ∈ Icc 0 T := by
    have h3 : 0 ≤ 3 * P.J * P.τ0 := by
      have := mul_pos (by linarith : (0 : ℝ) < P.J) hτ
      linarith
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpt : ∀ l ∈ rf_pp_C3 P A γ H i s, ∃ a ∈ Finset.Icc (-(K : ℤ)) K, ∃ b ∈ Finset.range (K + 1),
      P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤ rf_pp_t3 P T A γ H i l a b s := by
    intro l hl
    obtain ⟨⟨⟨hA, hn0⟩, hn1⟩, hn2⟩ := rf_pp_mem_C3.1 hl
    have hlA : l ∈ A := (Finset.mem_erase.1 hA).2
    have hv0 : 0 ≤ rf_pr_dv γ i l s := norm_nonneg _
    have hWi : P.W < H i s * rf_pr_dv γ i l s ∧ P.W < H l s * rf_pr_dv γ i l s := by
      rcases le_total (H i s) (H l s) with hle | hle
      · have h1 : P.W < H i s * rf_pr_dv γ i l s := not_le.1 (fun hcc => hn1 ⟨hle, hcc⟩)
        exact ⟨h1, lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hle hv0)⟩
      · have h2 : P.W < H l s * rf_pr_dv γ i l s := not_le.1 hn2
        exact ⟨lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hle hv0), h2⟩
    obtain ⟨hWi1, hWi2⟩ := hWi
    have hvpos : 0 < rf_pr_dv γ i l s := by
      refine lt_of_le_of_ne hv0 (fun h0 => ?_)
      rw [← h0, mul_zero] at hWi1
      linarith
    have hv2 : rf_pr_dv γ i l s ≤ 2 * Xm := (rf_pp_v_le hX hsT i l).1
    have hd2 : rf_pr_dist γ i l s ≤ 2 * Xm := (rf_pp_v_le hX hsT i l).2
    set v := rf_pr_dv γ i l s with hvdef
    have hxpos : 0 < P.W / v := div_pos hW hvpos
    obtain ⟨a, ha1, ha2⟩ := exists_mem_Ico_zpow hxpos (by norm_num : (1 : ℝ) < 2)
    have hx_hi : P.W / v < H i s := (div_lt_iff₀ hvpos).2 hWi1
    have hx_hl : P.W / v < H l s := (div_lt_iff₀ hvpos).2 hWi2
    have hxJ : P.W / v < P.J := lt_of_lt_of_le hx_hi (hH.range i hi s hs).2
    have haK : a ≤ (K : ℤ) := rf_pp_zK ha1 (le_of_lt (lt_of_lt_of_le hxJ hJK))
    have hWv : P.W = P.W / v * v := (div_mul_cancel₀ P.W hvpos.ne').symm
    have hKlow : (2 : ℝ) ^ (-(K : ℤ)) ≤ P.W / v := by
      rw [zpow_neg, zpow_natCast, le_div_iff₀ hvpos, inv_mul_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hW).1 hKv
      linarith
    have ha_lo : -(K : ℤ) ≤ a := rf_pp_zlow hKlow ha2
    have hx2 : P.W / v < 2 * (2 : ℝ) ^ a := by
      rw [zpow_add_one₀ two_ne_zero] at ha2
      linarith
    have hdd0 : 0 ≤ rf_pr_dist γ i l s / P.ε := div_nonneg (rf_pp_dist_nn γ i l s) hε.le
    obtain ⟨b, hb1, hb2⟩ := exists_nat_pow_near (x := 1 + rf_pr_dist γ i l s / P.ε) (by linarith)
      (by norm_num : (1 : ℝ) < 2)
    have hdK : rf_pr_dist γ i l s / P.ε ≤ 2 * Xm / P.ε := div_le_div_of_nonneg_right hd2 hε.le
    have hbK : b ≤ K := rf_pp_natK hb1 (by linarith)
    have hsq : s ∈ rf_cell P.τ0 ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) :=
      rf_pr_mem_cell (mul_pos (by positivity) hτ)
    have hkin : rf_isKin P A γ T H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) i l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) := by
      refine ⟨hi, hlA, (Finset.ne_of_mem_erase hA).symm, s, hsq, hs, ?_, ?_, ?_, ?_, ?_⟩
      · linarith [ha1, hx_hi]
      · linarith [ha1, hx_hl]
      · show P.W / (2 * (2 : ℝ) ^ a) < v
        rw [div_lt_iff₀ (by positivity)]
        have h5 := mul_lt_mul_of_pos_right hx2 hvpos
        linarith
      · show v ≤ P.W / (2 : ℝ) ^ a
        rw [le_div_iff₀ (by positivity)]
        have h6 := mul_le_mul_of_nonneg_left ha1 hv0
        have h7 : v * (P.W / v) = P.W := by field_simp
        linarith
      · show 1 + rf_pr_dist γ i l s / P.ε < 2 * (2 : ℝ) ^ b
        rw [pow_succ] at hb2
        linarith
    refine ⟨a, Finset.mem_Icc.2 ⟨ha_lo, haK⟩, b, Finset.mem_range.2 (Nat.lt_succ_of_le hbK), ?_⟩
    rw [rf_pp_t3, if_pos hkin]
    have hbpos : (0 : ℝ) < 2 ^ b := by positivity
    have hinv : (1 + rf_pr_dist γ i l s / P.ε)⁻¹ ≤ ((2 : ℝ) ^ b)⁻¹ := inv_anti₀ hbpos hb1
    have hnn : 0 ≤ P.lam * ((2 : ℝ) ^ b)⁻¹ := mul_nonneg hlam.le (inv_nonneg.2 hbpos.le)
    unfold Sparse.mu
    calc P.lam * (1 + rf_pr_dist γ i l s / P.ε)⁻¹ ≤ P.lam * ((2 : ℝ) ^ b)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hlam.le
      _ ≤ 2 * P.lam / (2 : ℝ) ^ b := by rw [div_eq_mul_inv]; linarith
  have hterm : ∀ l ∈ rf_pp_C3 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤
      ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1), rf_pp_t3 P T A γ H i l a b s := by
    intro l hl
    obtain ⟨a, ha, b, hb, hle⟩ := hpt l hl
    exact hle.trans ((Finset.single_le_sum (f := fun b => rf_pp_t3 P T A γ H i l a b s)
      (fun b _ => rf_pp_t3_nonneg hP i l a b s) hb).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (K + 1), rf_pp_t3 P T A γ H i l a b s)
        (fun a _ => Finset.sum_nonneg fun b _ => rf_pp_t3_nonneg hP i l a b s) ha))
  calc ∑ l ∈ rf_pp_C3 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)
      ≤ ∑ l ∈ rf_pp_C3 P A γ H i s, ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
          rf_pp_t3 P T A γ H i l a b s := Finset.sum_le_sum hterm
    _ ≤ ∑ l ∈ A.erase i, ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
          rf_pp_t3 P T A γ H i l a b s :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (rf_pp_mem_C3.1 hl).1.1.1)
          fun l _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => rf_pp_t3_nonneg hP i l a b s
    _ = ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1), ∑ l ∈ A.erase i,
          rf_pp_t3 P T A γ H i l a b s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := rfl

/-- Class `C0`: both heights are `J`; the tent of `i` at `s` gives `λ Σ_{C0} μ ≤ 8η/J²`. -/
lemma rf_pp_c0 {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {i : Fin N} (hi : i ∈ A) {s : ℝ} (hs : s ∈ rf_central P T) :
    ∑ l ∈ rf_pp_C0 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤ 8 * P.eta / P.J ^ 2 := by
  have hε := hP.ε_pos
  have hW := hP.W_pos
  have hlam := hP.lam_pos
  have hη := hP.eta_pos
  have hτ := rf_pp_tau hP
  have hJ1 := hP.one_le_J
  have hJ0 : 0 < P.J := by linarith
  have hWτ : P.W * P.τ0 = P.ε := by unfold rf_Par.τ0; field_simp
  have hτne : P.τ0 ≠ 0 := hτ.ne'
  have hs1 : 3 * P.J * P.τ0 ≤ s := hs.1
  have hs2 : s ≤ T - 3 * P.J * P.τ0 := hs.2
  have hJτ : 0 < P.J * P.τ0 := mul_pos hJ0 hτ
  have hsT : s ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  rcases (rf_pp_C0 P A γ H i s).eq_empty_or_nonempty with hE | ⟨l0, hl0⟩
  · rw [hE, Finset.sum_empty]
    exact div_nonneg (by linarith) (by positivity)
  have hiJ : H i s = P.J := le_antisymm (hH.range i hi s hs).2 (rf_pp_mem_C0.1 hl0).2.1
  have hC0 : ∀ l ∈ rf_pp_C0 P A γ H i s, l ∈ A ∧ H l s = P.J ∧ P.J * rf_pr_dv γ i l s ≤ P.W := by
    intro l hl
    obtain ⟨hA, _, hJl, hpv⟩ := rf_pp_mem_C0.1 hl
    exact ⟨(Finset.mem_erase.1 hA).2, le_antisymm (hH.range l (Finset.mem_erase.1 hA).2 s hs).2 hJl, hpv⟩
  -- the velocity variation of the labels on the window of `s`
  have hwa : (0 : ℝ) ≤ s - P.J * P.τ0 / 2 := by linarith
  have hwb : s + P.J * P.τ0 / 2 ≤ T := by linarith
  have hswin : s ∈ Icc (s - P.J * P.τ0 / 2) (s + P.J * P.τ0 / 2) := ⟨by linarith, by linarith⟩
  have hosc_i : (∫ u in (s - P.J * P.τ0 / 2)..(s + P.J * P.τ0 / 2), ‖rf_acc ζ P.ε γ i u‖) ≤
      P.W / (100 * P.J) := by
    have := hH.osc i hi s hs
    rw [hiJ] at this
    exact this
  have hosc_l : ∀ l ∈ A, H l s = P.J → (∫ u in (s - P.J * P.τ0 / 2)..(s + P.J * P.τ0 / 2),
      ‖rf_acc ζ P.ε γ l u‖) ≤ P.W / (100 * P.J) := fun l hl h => by
    have := hH.osc l hl s hs
    rw [h] at this
    exact this
  have hvel : ∀ l ∈ rf_pp_C0 P A γ H i s, ∀ z ∈ Icc s (s + P.J * P.τ0 / 4),
      ‖(γ z i).2 - (γ z l).2‖ ≤ 102 / 100 * (P.W / P.J) := by
    intro l hl z hz
    obtain ⟨hlA, hHl, hpv⟩ := hC0 l hl
    have hzw : z ∈ Icc (s - P.J * P.τ0 / 2) (s + P.J * P.τ0 / 2) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hi_z : ‖(γ z i).2 - (γ s i).2‖ ≤ P.W / (100 * P.J) :=
      (rf_vel_osc hζ hε hsys i hwa hwb hzw hswin).trans hosc_i
    have hl_z : ‖(γ z l).2 - (γ s l).2‖ ≤ P.W / (100 * P.J) :=
      (rf_vel_osc hζ hε hsys l hwa hwb hzw hswin).trans (hosc_l l hlA hHl)
    have hv : rf_pr_dv γ i l s ≤ P.W / P.J := by
      rw [le_div_iff₀ hJ0]
      rw [mul_comm] at hpv
      exact hpv
    have hvd : ‖(γ s i).2 - (γ s l).2‖ ≤ P.W / P.J := hv
    have e : (γ z i).2 - (γ z l).2 = ((γ z i).2 - (γ s i).2) - ((γ z l).2 - (γ s l).2)
        + ((γ s i).2 - (γ s l).2) := by abel
    have t1 := norm_add_le (((γ z i).2 - (γ s i).2) - ((γ z l).2 - (γ s l).2)) ((γ s i).2 - (γ s l).2)
    have t2 := norm_sub_le ((γ z i).2 - (γ s i).2) ((γ z l).2 - (γ s l).2)
    have e100 : P.W / (100 * P.J) = P.W / P.J / 100 := by ring
    rw [e100] at hi_z hl_z
    rw [e]
    linarith
  -- the distance of the pair `(i,l)` on `[s, s + Jτ0/4]` changes by at most `51/200 · ε`
  have hdist : ∀ l ∈ rf_pp_C0 P A γ H i s, ∀ z ∈ Icc s (s + P.J * P.τ0 / 4),
      |rf_pr_dist γ i l z - rf_pr_dist γ i l s| ≤ 51 / 200 * P.ε := by
    intro l hl z hz
    have hlA : l ∈ A := (hC0 l hl).1
    have hab : s + P.J * P.τ0 / 4 ≤ T := by linarith
    have hlip := rf_pp_lip hsys i l (a := s) (b := s + P.J * P.τ0 / 4) (C := 102 / 100 * (P.W / P.J))
      (by linarith) hab (hvel l hl) hz ⟨le_refl s, by linarith⟩
    have hzs : |z - s| ≤ P.J * P.τ0 / 4 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hC0' : 0 ≤ 102 / 100 * (P.W / P.J) := by positivity
    have hCδ : 102 / 100 * (P.W / P.J) * (P.J * P.τ0 / 4) = 51 / 200 * P.ε := by
      rw [← hWτ]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hzs hC0'
    linarith
  -- lower bound of the row on the interval
  have hLz : ∀ z ∈ Icc s (s + P.J * P.τ0 / 4),
      (∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε)) / (1 + 51 / 200) ≤
        rf_L P.ε A γ i z := by
    intro z hz
    rw [Finset.sum_div]
    have hsum : ∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε) / (1 + 51 / 200) ≤
        ∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l z / P.ε) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have h1 : rf_pr_dist γ i l z / P.ε - rf_pr_dist γ i l s / P.ε ≤ 51 / 200 := by
        rw [← sub_div, div_le_iff₀ hε]
        linarith [(abs_le.1 (hdist l hl z hz)).2]
      exact rf_pp_mu_lb (div_nonneg (rf_pp_dist_nn γ i l z) hε.le)
        (div_nonneg (rf_pp_dist_nn γ i l s) hε.le) (by norm_num) (by linarith [h1])
    have hsub : ∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l z / P.ε) ≤
        ∑ l ∈ A.erase i, Sparse.mu (rf_pr_dist γ i l z / P.ε) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (rf_pp_mem_C0.1 hl).1)
        (fun l _ _ => rf_pp_mu_nn hP γ i l _)
    exact hsum.trans hsub
  -- the tent of `i` at `s` (height `J`)
  have hT := hH.tent i hi s hs
  unfold rf_tent at hT
  rw [hiJ] at hT
  have hLc : ContinuousOn (fun u => rf_L P.ε A γ i u) (Icc 0 T) := by
    have h1 : ContinuousOn (fun u => (1 / P.lam) * (P.lam * rf_L P.ε A γ i u)) (Icc 0 T) :=
      continuousOn_const.mul (rf_pr_L_cont hε hsys i)
    refine h1.congr fun u _ => ?_
    have hlam0 : P.lam ≠ 0 := hlam.ne'
    dsimp only
    rw [← mul_assoc, one_div_mul_cancel hlam0, one_mul]
  have hwsub : Icc (s - P.J * P.τ0) (s + P.J * P.τ0) ⊆ Icc 0 T :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFc : ContinuousOn (fun u => (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u)
      (Icc (s - P.J * P.τ0) (s + P.J * P.τ0)) := by
    refine ContinuousOn.mul ?_ (hLc.mono hwsub)
    exact (continuousOn_const.sub (continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn)
  have hFnn : ∀ u ∈ Icc (s - P.J * P.τ0) (s + P.J * P.τ0),
      0 ≤ (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u := by
    intro u hu
    have hab : |s - u| ≤ P.J * P.τ0 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine mul_nonneg (by linarith) ?_
    unfold rf_L
    exact Finset.sum_nonneg fun l _ => rf_pp_mu_nn hP γ i l _
  have hwl : s - P.J * P.τ0 ≤ s + P.J * P.τ0 := by linarith
  have hFwin : IntervalIntegrable (fun u => (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u) volume
      (s - P.J * P.τ0) (s + P.J * P.τ0) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hwl]; exact hFc)
  have hδ : s ≤ s + P.J * P.τ0 / 4 := by linarith
  have hδw : s + P.J * P.τ0 / 4 ≤ s + P.J * P.τ0 := by linarith
  have hFint : IntervalIntegrable (fun u => (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u) volume
      s (s + P.J * P.τ0 / 4) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hδ]; exact hFc.mono (Icc_subset_Icc (by linarith) hδw))
  have hmono : (∫ u in s..(s + P.J * P.τ0 / 4), (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u) ≤
      ∫ u in (s - P.J * P.τ0)..(s + P.J * P.τ0), (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u :=
    intervalIntegral.integral_mono_interval (by linarith) hδ hδw
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        hFnn u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      hFwin
  have hint_low : (∫ u in s..(s + P.J * P.τ0 / 4),
      3 / 4 * (P.J * P.τ0) * ((∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε)) /
        (1 + 51 / 200))) ≤
      ∫ u in s..(s + P.J * P.τ0 / 4), (P.J * P.τ0 - |s - u|) * rf_L P.ε A γ i u := by
    refine intervalIntegral.integral_mono_on hδ intervalIntegrable_const hFint fun z hz => ?_
    have hw : 3 / 4 * (P.J * P.τ0) ≤ P.J * P.τ0 - |s - z| := by
      have hab : |s - z| ≤ P.J * P.τ0 / 4 := abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩
      linarith
    have hS0 : 0 ≤ (∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε)) /
        (1 + 51 / 200) :=
      div_nonneg (Finset.sum_nonneg fun l _ => rf_pp_mu_nn hP γ i l _) (by norm_num)
    exact mul_le_mul hw (hLz z hz) hS0 (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hint_low
  have hcoef : 0 ≤ P.lam / P.τ0 ^ 2 := div_nonneg hlam.le (sq_nonneg _)
  have hkey := le_trans (mul_le_mul_of_nonneg_left (hint_low.trans hmono) hcoef) hT
  have halg : P.lam / P.τ0 ^ 2 * (P.J * P.τ0 / 4 * (3 / 4 * (P.J * P.τ0) *
      ((∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε)) / (1 + 51 / 200)))) =
      P.lam * (∑ l ∈ rf_pp_C0 P A γ H i s, Sparse.mu (rf_pr_dist γ i l s / P.ε)) * P.J ^ 2 *
        (600 / 4016) := by
    field_simp
    ring
  rw [halg] at hkey
  rw [← Finset.mul_sum, le_div_iff₀ (pow_pos hJ0 2)]
  linarith

/-- Pointwise bound of the total of the pairs in the class `W1` and `W2` and `W3` (`rf_pr_point`): the classes
are `c0` (both heights `J`, relative speed `≤ W/J`), `c1` (the height of `i` is the minimum), `c2` (the height of
`l` is the minimum), `c3` (the speed is the minimum). -/
lemma rf_pr_point {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    {B : rf_Box} {J0 k C1 Ea ev Xm : ℝ} {K : ℕ}
    (hζ : Cutoff ζ) (hN : rf_Num N P B J0 k C1 Ea ev Xm K)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hX : ∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm) {i : Fin N} (hi : i ∈ A) {s : ℝ} (hs : s ∈ rf_central P T) :
    P.lam * rf_L P.ε A γ i s ≤ 8 * P.eta / P.J ^ 2 +
      ((∑ a ∈ Finset.range (K + 1), (rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i +
          rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i)) +
        ∑ a ∈ Finset.Icc (-(K : ℤ)) K, ∑ b ∈ Finset.range (K + 1),
          rf_pr_c3 P T A γ H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i) := by
  have hP := hN.par
  have hJK := hN.K_J
  have hKv := hN.K_v
  have hKR := hN.K_R
  have hE : P.lam * rf_L P.ε A γ i s =
      ∑ l ∈ A.erase i, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) := by
    unfold rf_L rf_pr_dist
    rw [Finset.mul_sum]
  have hpart : ∑ l ∈ A.erase i, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) =
      (∑ l ∈ rf_pp_C0 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)) +
      (∑ l ∈ rf_pp_C1 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)) +
      (∑ l ∈ rf_pp_C2 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)) +
      (∑ l ∈ rf_pp_C3 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (A.erase i) (fun l => rf_pp_p0 P γ H i l s),
      ← Finset.sum_filter_add_sum_filter_not ((A.erase i).filter fun l => ¬ rf_pp_p0 P γ H i l s)
        (fun l => rf_pp_p1 P γ H i l s),
      ← Finset.sum_filter_add_sum_filter_not
        (((A.erase i).filter fun l => ¬ rf_pp_p0 P γ H i l s).filter fun l => ¬ rf_pp_p1 P γ H i l s)
        (fun l => rf_pp_p2 P γ H i l s)]
    unfold rf_pp_C0 rf_pp_C1 rf_pp_C2 rf_pp_C3
    ring
  have h0 := rf_pp_c0 hζ hP hsys hH hi hs
  have h1 := rf_pp_c1 hζ hP hsys hH hi hs hJK
  have h2 := rf_pp_c2 hζ hP hsys hH hi hs hJK
  have h3 := rf_pp_c3 hP hX hH hi hs hJK hKv hKR
  rw [hE, hpart, Finset.sum_add_distrib]
  linarith

end ChaosF.Proofs
