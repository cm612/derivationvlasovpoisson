module

public import ChaosF.Section3.Proofs.SparseDlow5

/-! # Part F, Section 3: the chain for `sd_low`, second part (cell bounds and the final sum) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Step 3: the `w`-part of one first-family cell, `4/V² ∫ sdW`, is at most `C L^{m'} N^{-ν} Φ`. -/
lemma sd_cellW (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
      ∀ V ∈ ss_sizes P N (2 * R), ∀ q : Phase,
        4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) ≤
          4 * C * logScale N ^ m' * (N : ℝ) ^ (-ν) * ssPhi1 c₀ ζ P A entry γ f tf V q := by
  obtain ⟨c₀, C, hc₀, hC, m', N₀, h⟩ := st_line1 ζ hζ ν c C₀ C₁ m hν hc hC₀ hLA
  refine ⟨c₀, C, hc₀, hC, m', N₀, fun N hN hN4 P hP hA tf htf A entry γ f hG
    R hR hL V hV q => ?_⟩
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk, hε, hH, hWr, hW⟩ := hA.pos
  have hL1 := st_logScale_one hN2
  have hL2 := ss_L2 hN4
  have hL0 : 0 ≤ logScale N := by linarith
  obtain ⟨hIs, hV2R⟩ := (ss_mem P N (2 * R) V hWr).1 hV
  have hVpos : 0 < V := ss_pos P N (2 * R) V hWr hV
  have hR0 : 0 ≤ R := le_trans hWr.le hR
  have hRR1 : R ≤ P.R1 N := by
    have : R ≤ logScale N ^ 15 * R := le_mul_of_one_le_left hR0 (one_le_pow₀ hL1)
    linarith
  have h10 : 2 ≤ logScale N ^ 10 := by
    have h5 : (3 : ℝ) ≤ logScale N ^ 2 := hL2
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h5 5
    have e : (logScale N ^ 2) ^ 5 = logScale N ^ 10 := by ring
    rw [e] at h
    norm_num at h
    linarith
  have hLV : logScale N ^ 5 * V ≤ P.R1 N := by
    have h1 : logScale N ^ 5 * V ≤ logScale N ^ 5 * (2 * R) :=
      mul_le_mul_of_nonneg_left hV2R (pow_nonneg hL0 5)
    have h2 : logScale N ^ 5 * (2 * R) ≤ logScale N ^ 15 * R := by
      have h3 : 2 * R ≤ logScale N ^ 10 * R := mul_le_mul_of_nonneg_right h10 hR0
      calc logScale N ^ 5 * (2 * R) ≤ logScale N ^ 5 * (logScale N ^ 10 * R) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg hL0 5)
        _ = logScale N ^ 15 * R := by ring
    linarith
  have hVR : V ≤ P.R1 N :=
    le_trans (le_mul_of_one_le_left hVpos.le (one_le_pow₀ hL1)) hLV
  have hl := h N hN hN2 P hP hA tf htf A entry γ f hG V q hIs hLV
  have hI : (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) ≤
      C * logScale N ^ m' * Real.sqrt (charge N / P.ε) * V *
        (P.crowd N V * budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q)) := hl.1
  have hs := sn_1 P N hN2 hc.le hA hVpos hVR
  rw [hP] at hs
  have hΦ : 0 ≤ budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) :=
    sd_budget_nonneg c₀ ζ q γ f hε hH.le hVpos (st_T1_nonneg P A entry γ tf V q (htf.1))
  rw [show ssPhi1 c₀ ζ P A entry γ f tf V q =
      budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) from rfl]
  have hV0 : V ≠ 0 := hVpos.ne'
  calc 4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t)
      ≤ 4 / V ^ 2 * (C * logScale N ^ m' * Real.sqrt (charge N / P.ε) * V *
        (P.crowd N V * budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q))) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 4 * C * logScale N ^ m' * ((Real.sqrt (charge N / P.ε) * P.crowd N V / V) *
        budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q)) := by
        field_simp
    _ ≤ 4 * C * logScale N ^ m' * ((N : ℝ) ^ (-ν) *
        budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hΦ)
          (mul_nonneg (mul_nonneg (by norm_num) hC.le) (pow_nonneg hL0 _))
    _ = 4 * C * logScale N ^ m' * (N : ℝ) ^ (-ν) *
        budget c₀ ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) := by ring

/-- The overlap constant of the centres, uniform in `N` (the proof of `sd_cnt_sum_const` with `N` bound). -/
lemma sd_cnt_uniform : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (P : Params) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (t V M : ℝ), 0 < V →
      ∑ q ∈ st_ctr V M, ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) ≤ K * A.card := by
  obtain ⟨C, hC, hb⟩ := sb_count
  refine ⟨C * 10 ^ 6, mul_pos hC (by norm_num), fun N P A γ t V M hV => ?_⟩
  have hK : ∀ i : Fin N, (((st_ctr V M).filter (fun c => ‖mark P.H 0 t (γ t i) - c‖ ≤ 10 * V)).card : ℝ)
      ≤ C * 10 ^ 6 := by
    intro i
    exact hb V 10 (st_ctr V M) hV (by norm_num) (fun c hc => ((st_mem hV c).1 hc).1)
      (mark P.H 0 t (γ t i))
  exact sb_sum (st_ctr V M) A (fun i => mark P.H 0 t (γ t i)) (10 * V) hK

/-- Step 4: the `r/H`-part of the first-family cells of one size, summed over the centres, is at most
`C L^{m'} N^{-ν} k`. -/
lemma sd_cellX (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → logScale N ^ 15 * R ≤ P.R1 N → ∀ M : ℝ,
      ∀ V ∈ ss_sizes P N (2 * R),
        ∑ q ∈ st_ctr V M, 4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * P.k := by
  obtain ⟨m₁, N₁, hcount⟩ := sl_count1 ζ ν c C₁ C₀ m hν.le hc hC₀
  obtain ⟨K, hK, hKs⟩ := sd_cnt_uniform
  have hC1pos : 0 < C₁ := by linarith
  have hC4 : 0 < C₁ ^ 4 + 2 * C₁ ^ 3 := by
    have := pow_pos hC1pos 3
    have := pow_pos hC1pos 4
    linarith
  refine ⟨16 * (C₀ + 1) * K * (C₁ ^ 4 + 2 * C₁ ^ 3), by positivity, m₁, N₁,
    fun N hN hN4 P hP hA tf htf A entry γ f hG R hR hL M V hV => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hL1 := st_logScale_one hN2
  have hL2 := ss_L2 hN4
  have hL0 : 0 ≤ logScale N := by linarith
  obtain ⟨hIs, hV2R⟩ := (ss_mem P N (2 * R) V hWr).1 hV
  have hVpos : 0 < V := ss_pos P N (2 * R) V hWr hV
  have hR0 : 0 ≤ R := le_trans hWr.le hR
  have hRR1 : R ≤ P.R1 N := by
    have : R ≤ logScale N ^ 15 * R := le_mul_of_one_le_left hR0 (one_le_pow₀ hL1)
    linarith
  have h10 : 2 ≤ logScale N ^ 10 := by
    have h5 : (3 : ℝ) ≤ logScale N ^ 2 := hL2
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h5 5
    have e : (logScale N ^ 2) ^ 5 = logScale N ^ 10 := by ring
    rw [e] at h
    norm_num at h
    linarith
  have hLV : logScale N ^ 5 * V ≤ P.R1 N := by
    have h1 : logScale N ^ 5 * V ≤ logScale N ^ 5 * (2 * R) :=
      mul_le_mul_of_nonneg_left hV2R (pow_nonneg hL0 5)
    have h2 : logScale N ^ 5 * (2 * R) ≤ logScale N ^ 15 * R := by
      have h3 : 2 * R ≤ logScale N ^ 10 * R := mul_le_mul_of_nonneg_right h10 hR0
      calc logScale N ^ 5 * (2 * R) ≤ logScale N ^ 5 * (logScale N ^ 10 * R) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg hL0 5)
        _ = logScale N ^ 15 * R := by ring
    linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hR1R0 : P.R1 N ≤ P.R0 N := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hA1 : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (2 * P.ν) :=
      Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
    have hWR := hA.W_R0
    have hc1 : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
    have hNc : 0 < (N : ℝ) ^ (-c) := Real.rpow_pos_of_pos hN0 _
    have hR0nn : 0 ≤ P.R0 N := by
      by_contra hneg
      push_neg at hneg
      have h1 : (N : ℝ) ^ (-c) * P.R0 N < 0 := mul_neg_of_pos_of_neg hNc hneg
      have h2 : 0 ≤ (N : ℝ) ^ (2 * P.ν) * P.W :=
        mul_nonneg (Real.rpow_nonneg hN0.le _) hW.le
      linarith
    show (N : ℝ) ^ P.ν * P.W ≤ P.R0 N
    calc (N : ℝ) ^ P.ν * P.W ≤ (N : ℝ) ^ (2 * P.ν) * P.W := mul_le_mul_of_nonneg_right hA1 hW.le
      _ ≤ (N : ℝ) ^ (-c) * P.R0 N := hWR
      _ ≤ P.R0 N := mul_le_of_le_one_left hR0nn hc1
  have hR0pos : 0 < P.R0 N := lt_of_lt_of_le hR1pos hR1R0
  have hV2R0 : V ≤ 2 * P.R0 N := by linarith
  have hWV : P.Wr ≤ V := by
    obtain ⟨l, hl, -⟩ := hIs
    rw [hl]
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hsup : 0 < P.sup N := sup_pos P hN0 hW hp
  have hsn2 := sn_2 P N hN2 hc.le hPν hA hVpos hWV hV2R0
  rw [hP] at hsn2
  have hcrowd : 0 ≤ P.crowd N V := crowd_nonneg P hN0 hsup hR0pos hW hVpos.le
  have hκ0 : 0 ≤ charge N / P.ε * 2 / P.H :=
    div_nonneg (mul_nonneg (div_nonneg (st_charge_nonneg N) hε.le) zero_le_two) hH.le
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (C₀ + 1) * logScale N ^ m₁ * P.crowd N V := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = charge N / P.ε * 2 / P.H := ⟨_, rfl⟩
  rw [← hκdef] at hκ0
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL0 _)) hcrowd
  have hcard0 : ∀ t : ℝ, ∀ q : Phase, (0 : ℝ) ≤ ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) :=
    fun t q => Nat.cast_nonneg _
  -- pointwise bound of one cell's `r/H` part
  have hpt : ∀ q : Phase, ∀ t ∈ Icc (0 : ℝ) tf, t < st_T1 P A entry γ tf V q →
      sdX ζ P A entry γ V q t ≤ B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
    intro q t ht hlt
    have hlev : level P A entry γ t q ≤ logScale N ^ 2 * V :=
      st_T1_lt P A entry γ tf V q htf.1 hWr hH hR1pos ⟨ht.1, hlt⟩
    have hbig := hcount N hN hN2 P hP hA tf htf A entry γ f hG V q t hIs hLV ht hlev
    have hdist : 10 * V ≤ bigRadius N V := by
      unfold bigRadius; nlinarith
    have hsub : ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) ≤
        ((near A P.H 0 t (bigRadius N V) q (γ t)).card : ℝ) :=
      Nat.cast_le.2 (sd_near_mono A P.H 0 t hdist q (γ t))
    have hcB : ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) ≤ B := by
      rw [hB]; linarith
    have hS := sd_pairsum_r ζ hζ hε hH (γ t) (near A P.H 0 t (10 * V) q (γ t))
    have hS' : sdX ζ P A entry γ V q t ≤
        ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) *
          (((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) * (charge N / P.ε * 2 / P.H)) := hS
    rw [← hκdef] at hS'
    have h1 : ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) *
        (((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) * κ) ≤
        ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) * (B * κ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcB hκ0) (hcard0 t q)
    nlinarith
  have hHne : P.H ≠ 0 := hH.ne'
  have hεne : P.ε ≠ 0 := hε.ne'
  have hVne : V ≠ 0 := hVpos.ne'
  have h0 : 0 ≤ tf := htf.1
  have hk0 : 0 ≤ P.k := by linarith
  have hq1 : ∀ q : Phase, (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) ≤
      ∫ t in (0 : ℝ)..tf, B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
    intro q
    have h0 : 0 ≤ tf := htf.1
    have hT0 := st_T1_nonneg P A entry γ tf V q h0
    have hTf := st_T1_le P A entry γ tf V q h0
    have hXi : IntervalIntegrable (fun t => sdX ζ P A entry γ V q t) volume 0
        (st_T1 P A entry γ tf V q) :=
      (sd_X_int hζ.smooth.continuousOn hε hG.system P.H V q h0 hH).mono_set
        (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
    have hCi : IntervalIntegrable
        (fun t => B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) volume 0
        (st_T1 P A entry γ tf V q) :=
      ((sd_cnt_int hG.system P.H V q h0).const_mul (B * κ)).mono_set
        (by rw [Set.uIcc_of_le hT0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc le_rfl hTf)
    have hCi' : IntervalIntegrable
        (fun t => B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) volume 0 tf :=
      (sd_cnt_int hG.system P.H V q h0).const_mul (B * κ)
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({st_T1 P A entry γ tf V q} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp ((Set.finite_singleton _).measure_zero volume)
    have hA1 : (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) ≤
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q,
          B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict hT0 hXi hCi ?_
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t htn ht
      exact hpt q t ⟨ht.1, ht.2.trans hTf⟩
        (lt_of_le_of_ne ht.2 (fun h => htn (Set.mem_singleton_iff.2 h)))
    have hA2 : (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q,
          B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) ≤
        ∫ t in (0 : ℝ)..tf, B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) :=
      intervalIntegral.integral_mono_interval le_rfl hT0 hTf
        (ae_of_all _ fun t => mul_nonneg (mul_nonneg hB0 hκ0) (hcard0 t q)) hCi'
    exact hA1.trans hA2
  have hsumI : ∑ q ∈ st_ctr V M, (∫ t in (0 : ℝ)..tf, B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) =
      ∫ t in (0 : ℝ)..tf, B * κ * ∑ q ∈ st_ctr V M, ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
    rw [← intervalIntegral.integral_finsetSum
      (fun q _ => (sd_cnt_int hG.system P.H V q h0).const_mul (B * κ))]
    congr 1
    funext t
    rw [Finset.mul_sum]
  have hint : ∫ t in (0 : ℝ)..tf, B * κ * ∑ q ∈ st_ctr V M, ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) ≤
      ∫ t in (0 : ℝ)..tf, B * κ * (K * P.k) := by
    refine intervalIntegral.integral_mono_on h0 ?_ intervalIntegrable_const ?_
    · exact (sd_ii_sum (st_ctr V M) (fun q t => ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) 0 tf
        (fun q _ => sd_cnt_int hG.system P.H V q h0)).const_mul (B * κ)
    · intro t _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB0 hκ0)
      calc ∑ q ∈ st_ctr V M, ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)
          ≤ K * A.card := hKs N P A γ t V M hVpos
        _ ≤ K * P.k := mul_le_mul_of_nonneg_left hG.card hK.le
  have hconst : ∫ t in (0 : ℝ)..tf, B * κ * (K * P.k) = tf * (B * κ * (K * P.k)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hid : 4 / V ^ 2 * ((2 * P.H) * (B * κ * (K * P.k))) =
      16 * (C₀ + 1) * K * logScale N ^ m₁ * P.k *
        (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2) := by
    rw [Real.sq_sqrt (div_nonneg (st_charge_nonneg N) hε.le), hB, hκdef]
    field_simp
    ring
  calc ∑ q ∈ st_ctr V M, 4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t)
      ≤ ∑ q ∈ st_ctr V M, 4 / V ^ 2 *
          (∫ t in (0 : ℝ)..tf, B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ)) :=
        Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hq1 q) (by positivity)
    _ = 4 / V ^ 2 * ∑ q ∈ st_ctr V M,
          ∫ t in (0 : ℝ)..tf, B * κ * ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
        rw [Finset.mul_sum]
    _ = 4 / V ^ 2 * ∫ t in (0 : ℝ)..tf, B * κ * ∑ q ∈ st_ctr V M,
          ((near A P.H 0 t (10 * V) q (γ t)).card : ℝ) := by
        rw [hsumI]
    _ ≤ 4 / V ^ 2 * (tf * (B * κ * (K * P.k))) := by
        rw [← hconst]
        exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ ≤ 4 / V ^ 2 * ((2 * P.H) * (B * κ * (K * P.k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htf.2
          (mul_nonneg (mul_nonneg hB0 hκ0) (mul_nonneg hK.le hk0))) (by positivity)
    _ = 16 * (C₀ + 1) * K * logScale N ^ m₁ * P.k *
          (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / V ^ 2) := hid
    _ ≤ 16 * (C₀ + 1) * K * logScale N ^ m₁ * P.k *
          ((C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν)) :=
        mul_le_mul_of_nonneg_left hsn2
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hK.le)
            (pow_nonneg hL0 _)) hk0)
    _ = 16 * (C₀ + 1) * K * (C₁ ^ 4 + 2 * C₁ ^ 3) * logScale N ^ m₁ * (N : ℝ) ^ (-ν) * P.k := by ring

/-- **`sd_low`**: the part `u ≤ K` of the sparse sum is at most `C L^{m'} N^{-ν} (k + calZ(L^{12} R))`. -/
theorem sd_low (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        sdLow ζ P A entry γ tf R ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  refine ⟨2 * m + ⌈ν⌉₊ + 3, fun M₀ hM₀ => ?_⟩
  obtain ⟨c₀, C₃, hc₀, hC₃, m₃, N₃, h3⟩ := sd_cellW ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  obtain ⟨C₄, hC₄, m₄, N₄, h4⟩ := sd_cellX ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁
  obtain ⟨Cl, hCl, Nl, hl⟩ := ss_loc ζ hζ C₀ C₁ c c₀ m M₀ hc hc₀ hC₀
  have hQ : 0 < 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := by
    have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3' : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 := div_nonneg (by linarith) h1.le
    linarith
  have hD : 0 < 4 * C₃ * Cl + C₄ := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hC₃) hCl
    linarith
  refine ⟨(2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * (4 * C₃ * Cl + C₄), mul_pos hQ hD, m₃ + m₄ + 17,
    N₃ + N₄ + Nl + ⌈3 * C₁⌉₊ + 5, fun N hN hN4 P hP hA tf htf A entry γ f hG R hR hL => ?_⟩
  have hN5 : 5 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNN3 : N₃ ≤ N := by omega
  have hNN4 : N₄ ≤ N := by omega
  have hNNl : Nl ≤ N := by omega
  have hN3C : ⌈3 * C₁⌉₊ ≤ N := by omega
  have hbig : 3 * C₁ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN3C)
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hν' : ⌈P.ν⌉₊ = ⌈ν⌉₊ := by rw [hP]
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hH1 := hA.H_one
  have hL1 := st_logScale_one hN2
  have hL2 := ss_L2 hN4
  have hL0 : 0 ≤ logScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hk : 0 < P.k := by linarith
  have h0 : 0 ≤ tf := htf.1
  have hR0 : 0 ≤ R := le_trans hWr.le hR
  have hRR1 : R ≤ P.R1 N := by
    have : R ≤ logScale N ^ 15 * R := le_mul_of_one_le_left hR0 (one_le_pow₀ hL1)
    linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hRmaxpos : 0 < P.Rmax N :=
    mul_pos (sn_pow_pos hN2 _) (sn_R0_pos P N hN2 hp hk hW hWr)
  have hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := sd_Rmax_le P hc.le hN2 hA hbig
  have hcard : ((ss_sizes P N (2 * R)).card : ℝ) ≤
      (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N :=
    ss_card P N hN2 (2 * R) (m + 1) hWr hRmaxpos hRm
  have hM : ∀ t ∈ Icc (0 : ℝ) tf, ∀ e ∈ A,
      ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ (N : ℝ) ^ M₀ := by
    intro t ht e he
    exact sd_mass P hA hN5 (γ t e) ht.1 (by linarith [ht.2, htf.2, hH1]) (hG.poly e he t ht) M₀
      (by rw [hν']; exact hM₀)
  have hswap := sd_swap_int ζ hζ.smooth.continuousOn P N hN4 hA hPν hc.le A entry γ f tf R
    ((N : ℝ) ^ M₀) h0 htf.2 hG.system hRR1 hM
  have hL4 : logScale N ^ 4 * (2 * R) ≤ logScale N ^ 12 * R := by
    have h8 : 2 ≤ logScale N ^ 8 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL2 4
      have e : (logScale N ^ 2) ^ 4 = logScale N ^ 8 := by ring
      rw [e] at h
      norm_num at h
      linarith
    have h3' : 2 * (logScale N ^ 4 * R) ≤ logScale N ^ 8 * (logScale N ^ 4 * R) :=
      mul_le_mul_of_nonneg_right h8 (mul_nonneg (pow_nonneg hL0 4) hR0)
    calc logScale N ^ 4 * (2 * R) = 2 * (logScale N ^ 4 * R) := by ring
      _ ≤ logScale N ^ 8 * (logScale N ^ 4 * R) := h3'
      _ = logScale N ^ 12 * R := by ring
  have hY0 : 0 ≤ P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    add_nonneg hk.le (calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0)
  have hDn : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hN0.le _
  have hterm : ∀ V ∈ ss_sizes P N (2 * R),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 *
        ((∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) ≤
      ((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) * (N : ℝ) ^ (-ν)) *
        (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    intro V hV
    obtain ⟨hIs, hV2R⟩ := (ss_mem P N (2 * R) V hWr).1 hV
    have hVpos : 0 < V := ss_pos P N (2 * R) V hWr hV
    have hsplit : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 *
        ((∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) =
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 * (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    have s1 : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 *
        (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) ≤
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) *
          ssPhi1 c₀ ζ P A entry γ f tf V q :=
      Finset.sum_le_sum fun q _ => h3 N hNN3 hN4 P hP hA tf htf A entry γ f hG R hR hL V hV q
    have s2 : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) *
          ssPhi1 c₀ ζ P A entry γ f tf V q =
        4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) *
          ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q := by
      rw [Finset.mul_sum]
    have s3 : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
        Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) :=
      hl N hNNl hN4 P hA tf htf A entry γ f hG V hIs
    have hcoef : 0 ≤ 4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃.le) (pow_nonneg hL0 _)) hDn
    have s4 : 4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) *
          ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
        4 * C₃ * logScale N ^ m₃ * (N : ℝ) ^ (-ν) *
          (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V))) :=
      mul_le_mul_of_nonneg_left s3 hcoef
    have s5 : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 4 / V ^ 2 *
        (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) ≤
        C₄ * logScale N ^ m₄ * (N : ℝ) ^ (-ν) * P.k :=
      h4 N hNN4 hN4 P hP hA tf htf A entry γ f hG R hR hL ((N : ℝ) ^ M₀) V hV
    have hcm : calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) ≤
        calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
      calZ_mono hζ P A entry γ f tf M₀ c C₁ m hA hN2 hL2 h0 htf.2 hG.system
        (by
          calc logScale N ^ 4 * V ≤ logScale N ^ 4 * (2 * R) :=
                mul_le_mul_of_nonneg_left hV2R (pow_nonneg hL0 4)
            _ ≤ logScale N ^ 12 * R := hL4)
    have hkY : P.k ≤ P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) := by
      have := calZ_nonneg ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) hWr hH hR1pos hε h0
      linarith
    have hsY : P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) ≤
        P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) := by linarith
    have hc4 : 0 ≤ C₄ * logScale N ^ m₄ * (N : ℝ) ^ (-ν) :=
      mul_nonneg (mul_nonneg hC₄.le (pow_nonneg hL0 _)) hDn
    have hcl : 0 ≤ Cl * logScale N ^ 16 := mul_nonneg hCl.le (pow_nonneg hL0 _)
    have s4' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (P.k)) hcm) hcl) hcoef
    have hfin := add_le_add (le_trans s1 (le_trans s2.le (le_trans s4 s4')))
      (le_trans s5 (mul_le_mul_of_nonneg_left hkY hc4))
    exact hfin.trans_eq (by ring)
  have hE0 : 0 ≤ (4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) *
      (N : ℝ) ^ (-ν) := by
    refine mul_nonneg ?_ hDn
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₃.le) hCl.le)
      (pow_nonneg hL0 _)) (pow_nonneg hL0 _)) (mul_nonneg hC₄.le (pow_nonneg hL0 _))
  have hEY0 : 0 ≤ ((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) *
      (N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_nonneg hE0 hY0
  have hstep1 := mul_le_mul_of_nonneg_right hcard hEY0
  have f1 : logScale N ^ m₃ * logScale N ^ 16 * logScale N = logScale N ^ (m₃ + 17) := by ring
  have f2 : logScale N ^ m₄ * logScale N = logScale N ^ (m₄ + 1) := by ring
  have g1 : logScale N ^ (m₃ + 17) ≤ logScale N ^ (m₃ + m₄ + 17) :=
    pow_le_pow_right₀ hL1 (by omega)
  have g2 : logScale N ^ (m₄ + 1) ≤ logScale N ^ (m₃ + m₄ + 17) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hX1 : 4 * C₃ * Cl * (logScale N ^ m₃ * logScale N ^ 16 * logScale N) ≤
      4 * C₃ * Cl * logScale N ^ (m₃ + m₄ + 17) := by
    rw [f1]
    exact mul_le_mul_of_nonneg_left g1 (mul_pos (mul_pos (by norm_num) hC₃) hCl).le
  have hX2 : C₄ * (logScale N ^ m₄ * logScale N) ≤ C₄ * logScale N ^ (m₃ + m₄ + 17) := by
    rw [f2]
    exact mul_le_mul_of_nonneg_left g2 hC₄.le
  have hstep2 : (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N *
      (((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) *
        (N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) ≤
      (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * (4 * C₃ * Cl + C₄) * logScale N ^ (m₃ + m₄ + 17) *
        (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    have e : (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N *
        (((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) *
          (N : ℝ) ^ (-ν)) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) =
        (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) *
          (4 * C₃ * Cl * (logScale N ^ m₃ * logScale N ^ 16 * logScale N) + C₄ * (logScale N ^ m₄ * logScale N)) *
          (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring
    rw [e]
    have e2 : (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) *
          (4 * C₃ * Cl * (logScale N ^ m₃ * logScale N ^ 16 * logScale N) + C₄ * (logScale N ^ m₄ * logScale N)) ≤
        (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * (4 * C₃ * Cl * logScale N ^ (m₃ + m₄ + 17) +
          C₄ * logScale N ^ (m₃ + m₄ + 17)) := mul_le_mul_of_nonneg_left (by linarith) hQ.le
    have e3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 hDn) hY0
    calc _ ≤ _ := e3
      _ = _ := by ring
  have hcard_eq : ∑ V ∈ ss_sizes P N (2 * R),
      ((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) * (N : ℝ) ^ (-ν)) *
        (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) =
      ((ss_sizes P N (2 * R)).card : ℝ) *
        (((4 * C₃ * Cl * logScale N ^ 16 * logScale N ^ m₃ + C₄ * logScale N ^ m₄) * (N : ℝ) ^ (-ν)) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  exact le_trans hswap (le_trans (Finset.sum_le_sum hterm) (hcard_eq.le.trans (hstep1.trans hstep2)))

end ChaosF.Proofs
