module

public import ChaosF.Section3.Proofs.RfSlab
public import ChaosF.Section3.Proofs.RfBase

/-! # Part F, Section 3: `rf_vel_piece` (FILE RfVel, prefix `rf_vl_`)

The acceleration of a label of the current set: sources beyond `b` (`ForceTests.absolute`), sources of the current set within `b`
(the row `rf_L`), sources outside the current set within `b` (counted by `RefTests.ball` / `ball_secondary`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma rf_vl_F_symm (D : Block N) (u : ℝ) (i l : Fin N) : D.F u l i = D.F u i l := by
  unfold Block.F Sparse.pairF
  rw [← neg_sub (D.γ u i).1 (D.γ u l).1, coreForce_neg, norm_neg]

/-- A label outside the set current before the entry number `n` has not entered before the time `t`. -/
lemma rf_vl_entry (D : Block N) (H : Entries N) (hH : H.IsHistory D) {n : ℕ} {t u : ℝ} (hc : H.Current D n t)
    (htf : t ≤ D.tf) (hut : u < t) {l : Fin N} (hl : l ∉ H.before D n) : u ≤ H.entry D l := by
  have hlO : l ∉ D.O := fun h => hl (by unfold Entries.before; exact Finset.mem_union_left _ h)
  unfold Entries.entry
  rw [ite_eq_right hlO]
  refine le_csInf ⟨D.tf + 1, Or.inl rfl⟩ fun s hs => ?_
  rcases hs with hs | ⟨i, hi, hlg, hs⟩
  · rw [mem_singleton_iff] at hs
    rw [hs]; linarith
  · by_contra hlt
    have hsu : H.time i ≤ u := by rw [← hs]; exact (not_le.1 hlt).le
    refine hl (mk_cur_sub D H hH hc hut ?_)
    unfold Entries.cur
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hsu⟩, hlg⟩)

theorem rf_vel_piece : rf_velStmt := by
  intro ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨C₀, hC₀, hcore⟩ := cp_cap_core ζ hζ
  obtain ⟨C₁, c₁, hC₁, hc₁, mR, N₂, hR⟩ := hK m₀ m₁ CR (by linarith)
  have hCR0 : 0 ≤ CR := by linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = C₀ + 2 * CR * C₀ + CR + 1 := ⟨_, rfl⟩
  have hCC : 0 ≤ 2 * CR * C₀ := by positivity
  have hC : 0 < C := by rw [hCdef]; linarith
  refine ⟨C, hC, max N₂ 3, ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP i hi t₁ ht₁ t₂ ht₂
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hxpos : (0 : ℝ) < N := by linarith
  have hphys := hR'.physical
  have htf : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  have hRB := hR f hR'.data N hN₂ hN2 D hphys hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hε1 : D.ε ≤ 1 := by
    have e : D.ε = coreRadius D.β N := rfl
    rw [e, coreRadius]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hphys.beta.1])
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hxpos
  have hL1 := rf_one_le_log hN2
  have hsys := mk_sys_univ D hphys htf
  have hsW : ∀ a : ℝ, 0 < sc a N := fun a => Real.rpow_pos_of_pos hxpos _
  have hmono : ∀ a b : ℝ, a ≤ b → sc a N ≤ sc b N := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hsc : ∀ a b : ℝ, sc a N * sc b N = sc (a + b) N := fun a b => by
    unfold sc; rw [Real.rpow_add hxpos]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = charge N / D.ε ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin N), A = H.before D n := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr : ℝ → ℝ, ∀ u, Fr u =
      ∑ l : Fin N, if l ≠ i ∧ sc eb N < D.r u l i then D.F u l i else 0 := ⟨_, fun _ => rfl⟩
  have hFr' : ∀ u, Fr u = ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ sc eb N < D.r u l i), D.F u l i := fun u => by
    rw [hFr, Finset.sum_filter]
  have hFr0 : ∀ u, 0 ≤ Fr u := fun u => by
    rw [hFr']; exact Finset.sum_nonneg fun l _ => rf_sl_F_nonneg D u l i
  have h12 : t₁ ≤ t₂ := ht₂.1
  have h2tf : t₂ ≤ D.tf := ht₂.2.trans htf
  -- the pointwise bound
  have hpt : ∀ u, 0 ≤ u → u < t → ‖rf_acc D.ζ D.ε D.γ i u‖ ≤
      Fr u + (C * q * rf_L D.ε A D.γ i u + C * (logScale N ^ 3 * q)) := by
    intro u hu0 hut
    have hacc : ‖rf_acc D.ζ D.ε D.γ i u‖ ≤ ∑ l ∈ Finset.univ.erase i, D.F u i l := by
      unfold rf_acc
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcharge]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hcharge.le).trans (le_of_eq ?_)
      rw [Finset.mul_sum]; rfl
    have hFle : ∀ l, D.F u i l ≤ C₀ * q / (1 + ‖(D.γ u i).1 - (D.γ u l).1‖ / D.ε) ^ 2 := by
      intro l
      have h := hcore D.ε hε hε1 ((D.γ u i).1 - (D.γ u l).1)
      rw [← hζD] at h
      have h' := mul_le_mul_of_nonneg_left h hcharge.le
      refine h'.trans (le_of_eq ?_)
      rw [hq]; field_simp
    have hFle1 : ∀ l, D.F u i l ≤ C₀ * q := by
      intro l
      refine (hFle l).trans (div_le_self (mul_nonneg hC₀ hq0) (one_le_pow₀ ?_))
      exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hε.le)
    have hFmu : ∀ l, D.F u i l ≤ C₀ * q * Sparse.mu (‖(D.γ u i).1 - (D.γ u l).1‖ / D.ε) := by
      intro l
      refine (hFle l).trans ?_
      unfold Sparse.mu
      have h1 : (1:ℝ) ≤ 1 + ‖(D.γ u i).1 - (D.γ u l).1‖ / D.ε :=
        le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hε.le)
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (lt_of_lt_of_le one_pos h1) ?_) (mul_nonneg hC₀ hq0)
      exact le_self_pow₀ h1 two_ne_zero
    -- the three sets of sources
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin N), S = (Finset.univ.erase i).filter
        (fun l => ¬ sc eb N < D.r u l i) := ⟨_, rfl⟩
    have hsplit : ∑ l ∈ Finset.univ.erase i, D.F u i l = Fr u + ∑ l ∈ S, D.F u i l := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l => sc eb N < D.r u l i), hS]
      congr 1
      rw [hFr']
      refine Finset.sum_congr ?_ fun l _ => (rf_vl_F_symm D u i l).symm
      ext l
      simp
    have hSr : ∀ l ∈ S, ‖(D.γ u i).1 - (D.γ u l).1‖ ≤ sc eb N := by
      intro l hl
      rw [hS, Finset.mem_filter] at hl
      rw [norm_sub_rev]; exact not_lt.1 hl.2
    have hin : ∑ l ∈ S.filter (fun l => l ∈ A), D.F u i l ≤ C₀ * q * rf_L D.ε A D.γ i u := by
      unfold rf_L
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun l _ => hFmu l).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => ?_)
      · rw [Finset.mem_filter, hS, Finset.mem_filter] at hl
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hl.1.1).1, hl.2⟩
      · refine mul_nonneg (mul_nonneg hC₀ hq0) (inv_nonneg.2 ?_)
        exact add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hε.le)
    have hout : ∑ l ∈ S.filter (fun l => l ∉ A), D.F u i l ≤ 2 * CR * C₀ * (logScale N ^ 3 * q) := by
      have hu3 : u ∈ Icc 0 (3 * sc eH N) := by
        have h := htf.trans hphys.range.2
        have := hsW eH
        exact ⟨hu0, by linarith⟩
      have hb1 := hR'.ref.ball u hu3 (D.γ u i).1
      have hb2 := hR'.ref.ball_secondary u hu3 (D.γ u i).1
      have hsub : S.filter (fun l => l ∉ A) ⊆
          ballCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) u (10 * logScale N * scD N) (D.γ u i).1 ∪
          ballCount D.φ D.t₀ (D.γ 0) (live D.O fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .secondary) u
            (20 * sc ebs N) (D.γ u i).1 := by
        intro l hl
        rw [Finset.mem_filter] at hl
        obtain ⟨hlS, hlA⟩ := hl
        have hlO : l ∉ D.O := fun h => hlA (by
          rw [hA]; unfold Entries.before; exact Finset.mem_union_left _ h)
        have hent : u ≤ H.entry D l := rf_vl_entry D H hH hP.1 htf hut (hA ▸ hlA)
        have hpos := hRB.position u ⟨hu0, (hut.le.trans htf)⟩ l hent
        have htri : ‖(ref D.φ D.t₀ u (D.γ 0 l)).1 - (D.γ u i).1‖ ≤
            2 * sc eH N * guard N (D.kind l) + sc eb N := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (D.bar u l).1 (D.γ u l).1 (D.γ u i).1
          rw [norm_sub_rev (D.bar u l).1 (D.γ u l).1, norm_sub_rev (D.γ u l).1 (D.γ u i).1] at h1
          exact h1.trans (add_le_add hpos (hSr l hlS))
        rw [Finset.mem_union]
        by_cases hsec : D.kind l = .secondary
        · right
          simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨hlO, ?_⟩, htri.trans ?_⟩
          · rw [← hR'.m₀_eq]; exact hsec
          have hg : guard N (D.kind l) = sc eds N := by rw [hsec]; rfl
          rw [hg]
          have h1 : sc eH N * sc eds N ≤ sc ebs N := by
            rw [hsc]; exact hmono _ _ (by unfold eH eds ebs eta; norm_num)
          have h2 : sc eb N ≤ sc ebs N := hmono _ _ (by unfold eb ebs eta; norm_num)
          have := hsW ebs
          linarith
        · left
          simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          refine ⟨hlO, htri.trans ?_⟩
          have hg : guard N (D.kind l) ≤ 4 * sc (eD EStar) N := by
            cases hk : D.kind l with
            | primary => exact le_rfl
            | medium =>
              show 4 * sc (eD aStar) N ≤ 4 * sc (eD EStar) N
              have := hmono (eD aStar) (eD EStar) (by unfold eD ed0 aStar EStar eP eta; norm_num)
              linarith
            | secondary => exact absurd hk hsec
          have h0 : scD N = sc (-(1 / 3 : ℝ)) N := rfl
          have h1 : sc eH N * sc (eD EStar) N ≤ scD N := by
            rw [h0, hsc]; exact hmono _ _ (by unfold eH eD ed0 EStar eP eta; norm_num)
          have h2 : sc eb N ≤ scD N := by
            rw [h0]; exact hmono _ _ (by unfold eb eta; norm_num)
          have h3 : 0 ≤ scD N := by rw [h0]; exact (hsW _).le
          have h4 := mul_le_mul_of_nonneg_left hg (mul_nonneg zero_le_two (hsW eH).le)
          have h5 := mul_le_mul_of_nonneg_right hL1 h3
          linarith
      have hcard : ((S.filter (fun l => l ∉ A)).card : ℝ) ≤ 2 * CR * logScale N ^ 3 := by
        have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h' : ((S.filter (fun l => l ∉ A)).card : ℝ) ≤
            ((ballCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) u (10 * logScale N * scD N) (D.γ u i).1).card : ℝ) +
            ((ballCount D.φ D.t₀ (D.γ 0) (live D.O fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .secondary) u
              (20 * sc ebs N) (D.γ u i).1).card : ℝ) := by exact_mod_cast h
        have h3 : CR ≤ CR * logScale N ^ 3 := le_mul_of_one_le_right hCR0 (one_le_pow₀ hL1)
        linarith
      refine (Finset.sum_le_card_nsmul _ _ (C₀ * q) fun l _ => hFle1 l).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC₀ hq0)).trans (le_of_eq (by ring))
    have hS2 : ∑ l ∈ S, D.F u i l ≤ C₀ * q * rf_L D.ε A D.γ i u + 2 * CR * C₀ * (logScale N ^ 3 * q) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun l => l ∈ A)]
      exact add_le_add hin hout
    have hL0 : 0 ≤ rf_L D.ε A D.γ i u := Finset.sum_nonneg fun l _ =>
      inv_nonneg.2 (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hε.le))
    have c1 : C₀ * q * rf_L D.ε A D.γ i u ≤ C * q * rf_L D.ε A D.γ i u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hq0) hL0
    have c2 : 2 * CR * C₀ * (logScale N ^ 3 * q) ≤ C * (logScale N ^ 3 * q) :=
      mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith)
        (mul_nonneg (pow_nonneg (zero_le_one.trans hL1) 3) hq0)
    linarith
  -- integration
  have hIacc : IntervalIntegrable (fun u => ‖rf_acc D.ζ D.ε D.γ i u‖) volume t₁ t₂ :=
    rf_acc_int hphys.cut hε hsys i ht₁.1 h12 ht₂.2
  have hIFr : IntervalIntegrable Fr volume t₁ t₂ := by
    have hi' : IntegrableOn Fr (Icc 0 D.tf) := by
      have e : Fr = fun u => ∑ l : Fin N, if l ≠ i ∧ sc eb N < D.r u l i then D.F u l i else 0 := funext hFr
      rw [e]
      refine integrable_finsetSum _ fun l _ => ?_
      have hI : IntegrableOn (fun u => D.F u l i) (Icc 0 D.tf) volume :=
        ContinuousOn.integrableOn_Icc (phys_F D hphys hN2 l i)
      have hr : ContinuousOn (fun u => D.r u l i) (Icc 0 D.tf) :=
        ((phys_gamma D hphys l).sub (phys_gamma D hphys i)).norm
      have hm : MeasurableSet (Icc 0 D.tf ∩ {u | l ≠ i ∧ sc eb N < D.r u l i}) := by
        by_cases hli : l = i
        · have e0 : Icc 0 D.tf ∩ {u | l ≠ i ∧ sc eb N < D.r u l i} = ∅ := by
            ext u; simp [hli]
          rw [e0]; exact MeasurableSet.empty
        · have h1 := (hr.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := sc eb N))).measurableSet
          refine ((measurableSet_Icc (a := (0 : ℝ)) (b := D.tf)).diff h1).congr ?_
          ext u
          show (u ∈ Icc 0 D.tf ∧ ¬ (u ∈ Icc 0 D.tf ∧ D.r u l i ≤ sc eb N)) ↔
            (u ∈ Icc 0 D.tf ∧ l ≠ i ∧ sc eb N < D.r u l i)
          rw [← not_le]
          tauto
      refine (hI.indicator hm).congr_fun ?_ measurableSet_Icc
      intro u hu
      by_cases h : l ≠ i ∧ sc eb N < D.r u l i
      · rw [Set.indicator_of_mem (show u ∈ Icc 0 D.tf ∩ {u | l ≠ i ∧ sc eb N < D.r u l i} from ⟨hu, h⟩)]
        exact (ite_eq_left h).symm
      · rw [Set.indicator_of_notMem (s := Icc 0 D.tf ∩ {u | l ≠ i ∧ sc eb N < D.r u l i}) (fun h' => h h'.2)]
        exact (ite_eq_right h).symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h12]
    exact hi'.mono_set (Icc_subset_Icc ht₁.1 h2tf)
  have hIL : IntervalIntegrable (fun u => rf_L D.ε A D.γ i u) volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact (rf_L_contOn hε A D.γ (fun j => rf_pos_contOn hsys j) i).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hIG : IntervalIntegrable (fun u => C * q * rf_L D.ε A D.γ i u + C * (1 + logScale N ^ 3 * q)) volume t₁ t₂ :=
    (hIL.const_mul _).add intervalIntegrable_const
  have hfar : ∫ u in t₁..t₂, Fr u ≤ CR * (t₂ - t₁ + (N : ℝ) ^ (-(10 : ℝ))) := by
    have h := hR'.force.absolute i t₁ ⟨ht₁.1, ht₁.2.trans htf⟩ t₂ ⟨h12, h2tf⟩
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun u _ => ?_)) h
    exact hFr' u
  have hmain : ∫ u in t₁..t₂, ‖rf_acc D.ζ D.ε D.γ i u‖ ≤
      ∫ u in t₁..t₂, (Fr u + (C * q * rf_L D.ε A D.γ i u + C * (logScale N ^ 3 * q))) := by
    refine intervalIntegral.integral_mono_ae_restrict h12 hIacc
      (hIFr.add ((hIL.const_mul _).add intervalIntegrable_const)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [(countable_singleton t).ae_notMem volume] with u hu huI
    exact hpt u (ht₁.1.trans huI.1) (lt_of_le_of_ne (huI.2.trans ht₂.2) hu)
  rw [← hq, ← hA]
  refine hmain.trans ?_
  have hsplit2 : ∫ u in t₁..t₂, (Fr u + (C * q * rf_L D.ε A D.γ i u + C * (logScale N ^ 3 * q))) =
      (∫ u in t₁..t₂, Fr u) + ((∫ u in t₁..t₂, (C * q * rf_L D.ε A D.γ i u + C * (1 + logScale N ^ 3 * q))) -
        C * (t₂ - t₁)) := by
    have e : (fun u => Fr u + (C * q * rf_L D.ε A D.γ i u + C * (logScale N ^ 3 * q))) =
        fun u => Fr u + ((C * q * rf_L D.ε A D.γ i u + C * (1 + logScale N ^ 3 * q)) - C) := by
      funext u; ring
    rw [e, intervalIntegral.integral_add hIFr (hIG.sub intervalIntegrable_const),
      intervalIntegral.integral_sub hIG intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (t₂ - t₁)]
  rw [hsplit2]
  have hCRC : CR ≤ C := by rw [hCdef]; linarith
  have h1 := mul_le_mul_of_nonneg_right hCRC (sub_nonneg.2 h12)
  have h2 := mul_le_mul_of_nonneg_right hCRC (Real.rpow_nonneg hxpos.le (-(10 : ℝ)))
  linarith [mul_add CR (t₂ - t₁) ((N : ℝ) ^ (-(10 : ℝ)))]

end ChaosF.Proofs
