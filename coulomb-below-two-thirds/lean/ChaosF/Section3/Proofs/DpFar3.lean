module

public import ChaosF.Section3.Proofs.DpFar2

/-! # Part F, Section 3: `dp_far` (prefix `dp_`/`dpFar_`), assembly

`dp_far`: the far contribution of all labels, from `dp_far_label` (per label), the dyadic classes `dpFar_dyadic`,
the class counts `dp_far_count` (in DpFar2, open) and the numerics `dpFar_num` (in DpFar2). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- Constant bookkeeping of `dp_far`. -/
lemma dpFar_alg (π' c Q Z Y L M1 cB : ℝ) (hπ : 0 ≤ π') (hc : 0 ≤ c) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z) (hY : 0 ≤ Y)
    (hL : 1 ≤ L) (hM1 : M1 ≤ 8 * L) :
    32 * π' * Q * (c * L ^ 4 * (Z / 5 + M1 * (cB ^ 2 * Y))) ≤
      256 * π' * c * L ^ 5 * (Q * Z) + 256 * π' * c * cB ^ 2 * L ^ 5 * (Q * Y) := by
  have hL4 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
  have hP1 : 0 ≤ π' * Q * c * Z := mul_nonneg (mul_nonneg (mul_nonneg hπ hQ) hc) hZ
  have hP2 : 0 ≤ π' * Q * c * cB ^ 2 * Y := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hπ hQ) hc) (sq_nonneg cB)) hY
  have t1 : (π' * Q * c * Z) * L ^ 4 ≤ (π' * Q * c * Z) * L ^ 5 := mul_le_mul_of_nonneg_left hL4 hP1
  have t2 : (π' * Q * c * cB ^ 2 * Y) * L ^ 4 * M1 ≤ (π' * Q * c * cB ^ 2 * Y) * L ^ 4 * (8 * L) :=
    mul_le_mul_of_nonneg_left hM1 (mul_nonneg hP2 (pow_nonneg (by linarith) 4))
  have t3 : (π' * Q * c * cB ^ 2 * Y) * L ^ 4 * (8 * L) = 8 * ((π' * Q * c * cB ^ 2 * Y) * L ^ 5) := by ring
  have eL : 32 * π' * Q * (c * L ^ 4 * (Z / 5 + M1 * (cB ^ 2 * Y))) =
      32 / 5 * ((π' * Q * c * Z) * L ^ 4) + 32 * ((π' * Q * c * cB ^ 2 * Y) * L ^ 4 * M1) := by ring
  have eR : 256 * π' * c * L ^ 5 * (Q * Z) + 256 * π' * c * cB ^ 2 * L ^ 5 * (Q * Y) =
      256 * ((π' * Q * c * Z) * L ^ 5) + 256 * ((π' * Q * c * cB ^ 2 * Y) * L ^ 5) := by ring
  have hX5 : 0 ≤ (π' * Q * c * Z) * L ^ 5 := mul_nonneg hP1 (pow_nonneg (by linarith) 5)
  rw [eL, eR]
  linarith

/-- The far contribution of all labels (`dp_far`). -/
theorem dp_far (m : ℕ) (hm : 7 ≤ m) (K C : ℝ) (hK3 : 3 ≤ K) (hC : 0 ≤ C) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hpadpos : 0 < pad) (Kr CR : ℝ) (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      ∀ (j : Fin N) (uj : ℝ), D.kind j ≠ Cls.secondary → j ∉ D.O → uj ∈ Icc 0 D.tf → uj ≤ H.entry D j →
      VisitOK D.φ D.t₀ (D.γ 0) D.O m K C →
      ∫ u in (0 : ℝ)..uj, (∑ i ∈ univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
          dpFar_b1 N D.β < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
        (D.δ₀ j + H.Amax D uj j) / 2 := by
  obtain ⟨c, cB, hc0, Nc, hcount⟩ := dp_far_count m hm K C hK3 hC T pad Cf cf m₀ m₁ hpadpos Kr CR hKr hCR
  obtain ⟨Nsep, hsep⟩ := dp_sep T pad Cf cf
  obtain ⟨Npad, hpad⟩ := mk_pad pad hpadpos
  obtain ⟨Nh, hh⟩ := dpFar_hsm Cf
  obtain ⟨Nn, hn⟩ := dpFar_num (256 * Real.pi * c) (256 * Real.pi * c * cB ^ 2)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hc0)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hc0) (sq_nonneg cB))
  refine ⟨max (max (max Nc Nsep) (max Npad Nh)) (max Nn 3), fun f N hN hN2 D hR H hH j uj hk hjO huj hje hV => ?_⟩
  have hNc : Nc ≤ N := by omega
  have hNsep : Nsep ≤ N := by omega
  have hNpad : Npad ≤ N := by omega
  have hNh : Nh ≤ N := by omega
  have hNn : Nn ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hD := hR.physical
  have hC' := hR.data
  have hpadD : D.tf < pad := lt_of_le_of_lt hD.range.2 (hpad N hNpad hN2)
  have hL0 : 0 ≤ logScale N := by linarith [dps_logScale_ge hN3]
  have hL1 : 1 ≤ logScale N := dps_logScale_ge hN3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set b₁ : ℝ := dpFar_b1 N D.β with hb₁
  have hb₁pos : 0 < b₁ := dps_sc_pos hN2 _
  set I : Finset (Fin N) := univ.filter (fun i => i ∉ D.grp j ∧ D.kind i ≠ Cls.secondary) with hI
  set Sp : Fin N → Prop := fun i => ∃ u ∈ Icc 0 uj, H.Displaced D u i ∧ b₁ < D.r u i j ∧
    D.r u i j ≤ sc eb N with hSp
  set S : Finset (Fin N) := I.filter Sp with hS
  set w : Fin N → ℝ := fun i => ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ with hw
  set u0 : ℝ := 10 * sc eU N with hu0def
  have hu0pos : 0 < u0 := mul_pos (by norm_num) (dps_sc_pos hN2 _)
  set M : ℕ := ⌈(4 / Real.log 2) * logScale N⌉₊ with hMdef
  set Kc : ℝ := N * sc eH N * (cB * sc (eB EStar) N) ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (mul_nonneg (by linarith) (dps_sc_pos hN2 _).le) (sq_nonneg _)
  set cnt : ℕ → ℝ := fun l => c * logScale N ^ 4 * (1 + Kc * (2 ^ l * u0) * min 1 ((2 ^ l * u0) ^ 3)) with hcnt_def
  -- step 1: the sum over the labels is a sum over `I` of the one-label integrands
  have hind : ∀ u ∈ Icc 0 uj, (∑ i ∈ univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) =
      ∑ i ∈ I, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N then D.F u i j else 0) := by
    intro u _
    rw [Finset.sum_filter, hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hg : i ∈ D.grp j
    · have c1 : ¬ (H.Displaced D u i ∧ i ∉ D.grp j ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N) :=
        fun h => h.2.1 hg
      have c2 : ¬ (i ∉ D.grp j ∧ D.kind i ≠ Cls.secondary) := fun h => h.1 hg
      rw [if_neg c1, if_neg c2]
    · by_cases hP : H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N
      · have hk' : D.kind i ≠ Cls.secondary := hP.1.1
        have c1 : H.Displaced D u i ∧ i ∉ D.grp j ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N :=
          ⟨hP.1, hg, hP.2.1, hP.2.2⟩
        have c2 : i ∉ D.grp j ∧ D.kind i ≠ Cls.secondary := ⟨hg, hk'⟩
        rw [if_pos c1, if_pos c2, if_pos hP]
      · have c1 : ¬ (H.Displaced D u i ∧ i ∉ D.grp j ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N) :=
          fun h => hP ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [if_neg c1]
        by_cases hk' : D.kind i = Cls.secondary
        · have c2 : ¬ (i ∉ D.grp j ∧ D.kind i ≠ Cls.secondary) := fun h => h.2 hk'
          rw [if_neg c2]
        · have c2 : i ∉ D.grp j ∧ D.kind i ≠ Cls.secondary := ⟨hg, hk'⟩
          rw [if_pos c2, if_neg hP]
  -- step 2: integrability of the one-label integrands
  have hint : ∀ i ∈ I, IntervalIntegrable (fun u => if H.Displaced D u i ∧ b₁ < D.r u i j ∧
      D.r u i j ≤ sc eb N then D.F u i j else 0) volume 0 uj := by
    intro i _
    have hFc : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := phys_F D hD hN2 i j
    have hFi : IntegrableOn (fun u => D.F u i j) (Icc 0 uj) volume :=
      (hFc.mono (Icc_subset_Icc_right huj.2)).integrableOn_Icc
    have hmeas := dpSd_meas D H hD hN2 hH j b₁ i
    have hI2 : IntegrableOn ((dpSd D H j b₁ i).indicator (fun v => D.F v i j)) (Icc 0 uj) volume :=
      hFi.indicator hmeas
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huj.1]
    refine hI2.congr_fun (fun u hu => ?_) measurableSet_Icc
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans huj.2⟩
    by_cases hP : H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N
    · rw [if_pos hP, indicator_of_mem (show u ∈ dpSd D H j b₁ i from ⟨hu', hP⟩)]
    · rw [if_neg hP, indicator_of_notMem (show u ∉ dpSd D H j b₁ i from fun h => hP h.2)]
  have hLHS : ∫ u in (0 : ℝ)..uj, (∑ i ∈ univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) =
      ∑ i ∈ I, ∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N
        then D.F u i j else 0) := by
    rw [← intervalIntegral.integral_finsetSum hint]
    exact intervalIntegral.integral_congr (fun u hu => hind u (by rwa [uIcc_of_le huj.1] at hu))
  -- step 3: labels which are never partners contribute nothing
  have hzero : ∀ i ∈ I, ¬ Sp i → ∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧
      D.r u i j ≤ sc eb N then D.F u i j else 0) = 0 := by
    intro i _ hns
    have h0 : ∀ u ∈ uIcc (0 : ℝ) uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N
        then D.F u i j else 0) = 0 := by
      intro u hu
      rw [uIcc_of_le huj.1] at hu
      rw [if_neg]
      intro hP
      exact hns ⟨u, hu, hP⟩
    rw [intervalIntegral.integral_congr h0]; simp
  have hsum : ∑ i ∈ I, (∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧
      D.r u i j ≤ sc eb N then D.F u i j else 0)) = ∑ i ∈ S, ∫ u in (0 : ℝ)..uj,
      (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N then D.F u i j else 0) :=
    (Finset.sum_filter_of_ne (fun i hi hne => by_contra fun hns => hne (hzero i hi hns))).symm
  -- step 4: one label, `dp_far_label`
  have hlab : ∀ i ∈ S, (∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧
      D.r u i j ≤ sc eb N then D.F u i j else 0)) ≤ 32 * Real.pi * charge N / (b₁ * w i) := by
    intro i hi
    obtain ⟨hiI, _⟩ := Finset.mem_filter.1 hi
    have hkg := (Finset.mem_filter.1 hiI).2
    exact dp_far_label hC' hN2 (hh N hNh) D H hH hD hpadD huj.2 uj ⟨huj.1, le_rfl⟩ j i hkg.2 hk hkg.1 hje b₁
      hb₁pos (fun u hu h1 h2 h3 => hsep f hC' N hNsep D H hD hpadD hH i j hkg.2 hk hkg.1 u hu h1 h2 h3)
  have hsum2 : ∑ i ∈ S, 32 * Real.pi * charge N / (b₁ * w i) =
      (32 * Real.pi * charge N / b₁) * ∑ i ∈ S, 1 / w i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  -- step 5: the classes of the speeds
  have hw1 : ∀ i ∈ S, u0 ≤ w i := by
    intro i hi
    obtain ⟨hiI, u, hu, hdisp, hr, hrb⟩ : i ∈ I ∧ ∃ u ∈ Icc 0 uj, H.Displaced D u i ∧
        b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N := Finset.mem_filter.1 hi
    have hkg := (Finset.mem_filter.1 hiI).2
    have hu0D : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans huj.2⟩
    have hue : u ≤ H.entry D i := dps_le_entry D H u hu0D.2 i hdisp.2.1
    exact hsep f hC' N hNsep D H hD hpadD hH i j hkg.2 hk hkg.1 u hu0D hue (hu.2.trans hje) hrb
  have hw2 : ∀ i ∈ S, w i ≤ 2 ^ M * u0 := by
    intro i _
    have hx : w i ≤ 2 * (N : ℝ) ^ 2 := by
      have h1 := norm_sub_le (D.γ 0 i).2 (D.γ 0 j).2
      have h2 := norm_snd_le (D.γ 0 i)
      have h3 := norm_snd_le (D.γ 0 j)
      have h4 := hR.box i
      have h5 := hR.box j
      show ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ _
      linarith
    exact dpFar_top hN3 M (Nat.le_ceil _) _ hx
  have hMle : (M : ℝ) + 1 ≤ 8 * logScale N := by
    have h1 : (M : ℝ) < (4 / Real.log 2) * logScale N + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by norm_num) hlog2.le) hL0)
    have h2 : 4 / Real.log 2 ≤ 6 := by
      rw [div_le_iff₀ hlog2]; linarith [Real.log_two_gt_d9]
    have h3 : (4 / Real.log 2) * logScale N ≤ 6 * logScale N := mul_le_mul_of_nonneg_right h2 hL0
    linarith
  -- step 6: the counts of the classes
  have hcnt : ∀ l ∈ range (M + 1), ((S.filter fun i => 2 ^ l * u0 ≤ w i ∧ w i ≤ 2 * (2 ^ l * u0)).card : ℝ) ≤
      cnt l := by
    intro l _
    have hUpos : 0 < 2 ^ l * u0 := by positivity
    have hsub : (S.filter fun i => 2 ^ l * u0 ≤ w i ∧ w i ≤ 2 * (2 ^ l * u0)) ⊆
        univ.filter (fun i => i ∉ D.grp j ∧ (∃ u ∈ Icc 0 uj, H.Displaced D u i ∧ b₁ < D.r u i j ∧
          D.r u i j ≤ sc eb N) ∧ 2 ^ l * u0 ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧
          ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * (2 ^ l * u0)) := by
      intro i hi
      obtain ⟨hiS, hcl⟩ := Finset.mem_filter.1 hi
      obtain ⟨hiI, hSpi⟩ := Finset.mem_filter.1 hiS
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hiI).2.1, hSpi, hcl.1, hcl.2⟩
    have hl10 : 10 * sc eU N ≤ 2 ^ l * u0 :=
      le_mul_of_one_le_left hu0pos.le (one_le_pow₀ (by norm_num))
    have hc := hcount f N hNc hN2 D hR H hH j uj hk hjO huj hje b₁ (2 ^ l * u0) hl10 hV
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hc
  have hdy := dpFar_dyadic S w u0 hu0pos M hw1 hw2 cnt hcnt
  -- step 7: the sum over the classes
  have hper : ∀ l ∈ range (M + 1), cnt l / (2 ^ l * u0) ≤ c * logScale N ^ 4 * (1 / (2 ^ l * u0) + Kc) := by
    intro l _
    have hUpos : 0 < 2 ^ l * u0 := by positivity
    have hm1 : min 1 ((2 ^ l * u0) ^ 3) ≤ 1 := min_le_left _ _
    have hT : 0 ≤ c * logScale N ^ 4 := mul_nonneg hc0 (pow_nonneg hL0 4)
    have hkm : Kc * (2 ^ l * u0) * min 1 ((2 ^ l * u0) ^ 3) ≤ Kc * (2 ^ l * u0) :=
      mul_le_of_le_one_right (mul_nonneg hKc0 hUpos.le) hm1
    show c * logScale N ^ 4 * (1 + Kc * (2 ^ l * u0) * min 1 ((2 ^ l * u0) ^ 3)) / (2 ^ l * u0) ≤
      c * logScale N ^ 4 * (1 / (2 ^ l * u0) + Kc)
    rw [div_le_iff₀ hUpos]
    have e : c * logScale N ^ 4 * (1 / (2 ^ l * u0) + Kc) * (2 ^ l * u0) =
        c * logScale N ^ 4 * (1 + Kc * (2 ^ l * u0)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hT
  have hsum3 : ∑ l ∈ range (M + 1), cnt l / (2 ^ l * u0) ≤
      c * logScale N ^ 4 * (2 / u0) + c * logScale N ^ 4 * ((M : ℝ) + 1) * Kc := by
    refine (Finset.sum_le_sum hper).trans ?_
    have e : ∑ l ∈ range (M + 1), c * logScale N ^ 4 * (1 / (2 ^ l * u0) + Kc) =
        c * logScale N ^ 4 * (∑ l ∈ range (M + 1), 1 / (2 ^ l * u0)) +
          c * logScale N ^ 4 * ((M : ℝ) + 1) * Kc := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [e]
    have hg := dpFar_geom u0 hu0pos M
    have hT : 0 ≤ c * logScale N ^ 4 := mul_nonneg hc0 (pow_nonneg hL0 4)
    nlinarith [mul_le_mul_of_nonneg_left hg hT]
  -- step 8: the numerics
  have hq : 0 ≤ charge N := by
    have hc' : charge N = (N : ℝ)⁻¹ := rfl
    rw [hc']; positivity
  have hA0 : 0 ≤ 32 * Real.pi * charge N / b₁ := div_nonneg (mul_nonneg (by positivity) hq) hb₁pos.le
  have h2u : 2 / u0 = sc (-eU) N / 5 := by
    have e1 : sc eU N * sc (-eU) N = 1 := by
      rw [← dps_sc_add hN1]; simp [sc]
    have hpos : 0 < sc eU N := dps_sc_pos hN2 _
    rw [hu0def]
    field_simp
    linarith [e1]
  have hsq : ∀ e : ℝ, sc e N ^ 2 = sc (2 * e) N := fun e => by
    rw [two_mul, dps_sc_add hN1]; ring
  have hKY : Kc = cB ^ 2 * (N * sc eH N * sc (2 * eB EStar) N) := by
    rw [hKc, mul_pow, hsq]; ring
  have hnum := hn D.β hD.beta N hNn
  have key := dpFar_alg Real.pi c (charge N / b₁) (sc (-eU) N) (N * sc eH N * sc (2 * eB EStar) N)
    (logScale N) ((M : ℝ) + 1) cB Real.pi_pos.le hc0 (div_nonneg hq hb₁pos.le) (dps_sc_pos hN2 _).le
    (mul_nonneg (mul_nonneg (by linarith) (dps_sc_pos hN2 _).le) (dps_sc_pos hN2 _).le) hL1 hMle
  have hbig : (32 * Real.pi * charge N / b₁) * (c * logScale N ^ 4 * (2 / u0) +
      c * logScale N ^ 4 * ((M : ℝ) + 1) * Kc) ≤
      256 * Real.pi * c * logScale N ^ 5 * (charge N / b₁ * sc (-eU) N) +
        256 * Real.pi * c * cB ^ 2 * logScale N ^ 5 * (charge N / b₁ * (N * sc eH N * sc (2 * eB EStar) N)) := by
    have e : (32 * Real.pi * charge N / b₁) * (c * logScale N ^ 4 * (2 / u0) +
        c * logScale N ^ 4 * ((M : ℝ) + 1) * Kc) =
        32 * Real.pi * (charge N / b₁) * (c * logScale N ^ 4 * (sc (-eU) N / 5 +
          ((M : ℝ) + 1) * (cB ^ 2 * (N * sc eH N * sc (2 * eB EStar) N)))) := by
      rw [h2u, hKY]; ring
    rw [e]; exact key
  -- the conclusion
  have hLfin : ∫ u in (0 : ℝ)..uj, (∑ i ∈ univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧
      b₁ < D.r u i j ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
      (32 * Real.pi * charge N / b₁) * ∑ i ∈ S, 1 / w i := by
    rw [hLHS, hsum, ← hsum2]
    exact Finset.sum_le_sum hlab
  have hfin1 : (32 * Real.pi * charge N / b₁) * ∑ i ∈ S, 1 / w i ≤
      (32 * Real.pi * charge N / b₁) * (c * logScale N ^ 4 * (2 / u0) +
        c * logScale N ^ 4 * ((M : ℝ) + 1) * Kc) :=
    mul_le_mul_of_nonneg_left (hdy.trans hsum3) hA0
  have hδ1 := dp_delta_ge hN1 D j
  have hδ2 := rh_Amax_nonneg D hD H hH huj.1 j
  calc _ ≤ _ := hLfin
    _ ≤ _ := hfin1
    _ ≤ _ := hbig
    _ = 256 * Real.pi * c * logScale N ^ 5 * (charge N / b₁ * sc (-eU) N) +
        256 * Real.pi * c * cB ^ 2 * logScale N ^ 5 * (charge N / b₁ * (N * sc eH N * sc (2 * eB EStar) N)) := rfl
    _ ≤ sc ed0 N / 2 := by
        have := hnum
        linarith
    _ ≤ (D.δ₀ j + H.Amax D uj j) / 2 := by linarith

end ChaosF.Proofs

end
