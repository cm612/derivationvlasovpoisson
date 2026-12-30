module

public import ChaosF.Section3.Proofs.RegCrossInt
public import ChaosF.Gen.Defs

/-! # Part F, Section 3: dyadic bounds for the absolute score work crossJ (prefix `rx_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The impulse is nonnegative. -/
lemma rx_F_nonneg {n : ℕ} (D : Block n) (u : ℝ) (i j : Fin n) : 0 ≤ D.F u i j := by
  unfold Block.F Sparse.pairF
  exact mul_nonneg (by unfold charge; positivity) (norm_nonneg _)

/-- The score of a base datum is `Cf`-Lipschitz in the phase on the padded window (the order-one bound;
the order-zero bound of the score is not a clause of `BaseData`, so only the Lipschitz bound is used). -/
lemma rx_score_lip {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hC : BaseData T pad Cf cf f) :
    ∀ t ∈ paddedWindow T pad, ∀ a b : Phase, ‖score f t a - score f t b‖ ≤ Cf * ‖a - b‖ := by
  intro t ht a b
  have hb : ∀ z : Phase, ‖fderiv ℝ (score f t) z‖ ≤ Cf := fun z => by
    have h := hC.score_derivatives t ht z 1 le_rfl (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hd : Differentiable ℝ (score f t) := (gen_score_slice hC.toDensData ht).differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hb x)
    convex_univ (mem_univ b) (mem_univ a)

/-- On a regular partner pair the score difference is at most `Cf (101/100) w_j`. -/
lemma rx_score_pair {Cf cf Cs : ℝ} {s : ℝ → Phase → Pos} (hC : BaseData T pad Cf cf f)
    (hs : ∀ t ∈ paddedWindow T pad, ∀ a b : Phase, ‖s t a - s t b‖ ≤ Cs * ‖a - b‖) (hCs : 0 ≤ Cs) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {u : ℝ} (hu : u ∈ Icc 0 D.tf) (i j : Fin n) (hi : u ≤ H.entry D i) (hj : j ∈ H.partners D u i)
    (hw : sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ‖s (D.t₀ + u) (D.γ u i) - s (D.t₀ + u) (D.γ u j)‖ ≤
      Cs * (101 / 100 * ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) := by
  have hmem := (rx_mem_partners D H).1 hj
  have hjent : u ≤ H.entry D j := ((rg_notmem_cur_iff D H j hu.2).1 hmem.1).2.le
  have htp : D.t₀ + u ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1, hu.1, hC.pad_pos], by linarith [hD.start.2, hu.2, hpad]⟩
  have hsl := hs (D.t₀ + u) htp (D.γ u i) (D.γ u j)
  have hr : ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n := hmem.2.2.2
  have hrw : sc eb n ≤ sc eUm n := rg_sc_le (by simp only [eb, eUm, eU, lStar, eP, eta]; norm_num) n (by omega)
  have hv := rp_pair hC (by omega) hsm D H hH hD hpad hu i j hi hjent
  set w := ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ with hwdef
  have hsmall : 1 / 100 * sc eUm n ≤ 1 / 100 * w := mul_le_mul_of_nonneg_left hw (by norm_num)
  have h1 := norm_add_le (((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2))
    ((D.γ 0 i).2 - (D.γ 0 j).2)
  rw [sub_add_cancel] at h1
  have hvel : ‖(D.γ u i).2 - (D.γ u j).2‖ ≤ 101 / 100 * w := by linarith [hv, hsmall, h1]
  have hdiff : ‖D.γ u i - D.γ u j‖ ≤ 101 / 100 * w := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Prod.fst_sub]
      have hw0 : 0 ≤ w := norm_nonneg _
      linarith [hr, hrw, hw]
    · rw [Prod.snd_sub]
      exact hvel
  exact (hsl.trans (mul_le_mul_of_nonneg_left hdiff hCs))

/-- Bound for the absolute score work `crossJ` on `[t₁,t₂]`, with the lower speed bound on partners. -/
lemma rx_J_gen {Cf cf K CR : ℝ} (hC : BaseData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i : Fin n) (hiO : i ∉ D.O)
    (hi : t₂ ≤ H.entry D i)
    (hlow : ∀ j : Fin n, (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) →
      sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖)
    (Cc : ℝ) (hCc : 0 < Cc)
    (hcount : ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm n → U ≤ (n : ℝ) ^ 5 →
      ((Finset.univ.filter (fun j : Fin n => (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        Cc * logScale n * (1 + (t₂ - t₁) * U / H.hi D t₂ i)) :
    H.crossJ D f t₁ t₂ i ≤
      32 * Real.pi * (Cf * (101 / 100)) * (rxK + 2) * Cc * logScale n ^ 4 *
        (charge n / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i) := by
  classical
  have hKc0 : 0 ≤ rxK := rxK_nonneg
  have hMb := rx_M_bound
  obtain ⟨M, hMU0, hMle⟩ := hMb n hn
  have hL1 : 1 ≤ logScale n := ro_logScale_ge hn
  have hL2 := rx_L_le hn
  have ha : 0 < sc eUm n := rs_sc_pos eUm n (by omega)
  have hhi : 0 < H.hi D t₂ i := lt_of_lt_of_le (rs_sc_pos ehs n (by omega)) (le_max_left _ _)
  have hD' : 0 ≤ (t₂ - t₁) / H.hi D t₂ i := div_nonneg (by linarith) hhi.le
  have hs : 0 ≤ charge n / D.ε :=
    div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (block_eps_pos D (by omega)).le
  have hKf0 : 0 ≤ Cf * (101 / 100) := mul_nonneg hC.C_pos.le (by norm_num)
  set L := logScale n with hLdef
  set D' := (t₂ - t₁) / H.hi D t₂ i with hD'def
  set a := sc eUm n with ha_def
  set Kf : ℝ := Cf * (101 / 100) with hKf
  set w : Fin n → ℝ := fun j => ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ with hwdef
  set P : Fin n → Prop := fun j => ∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i with hPdef
  set U : ℕ → ℝ := fun l => 2 ^ l * a with hU
  set J : ℕ → Finset (Fin n) :=
    fun l => Finset.univ.filter (fun j => P j ∧ U l ≤ w j ∧ w j ≤ 2 * U l) with hJ
  have hUpos : ∀ l : ℕ, 0 < U l := fun l => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) l) ha
  have hwpos : ∀ j, P j → 0 < w j := fun j hj => lt_of_lt_of_le ha (hlow j hj)
  have hwle : ∀ j, P j → w j ≤ 2 * L ^ 2 := by
    intro j hj
    obtain ⟨u, _, hpj⟩ := hj
    exact rx_w_le D H R hiO hpj
  have hcard0 : ∀ l : ℕ, (∀ j : Fin n, j ∈ J l → False) → ((J l).card : ℝ) = 0 := by
    intro l h
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem (fun j hj => h j hj))]
    simp
  -- Per-partner integral bound.
  have hB : ∀ j : Fin n, (∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0)) ≤
      if P j then 16 * Real.pi * (charge n / D.ε) / w j else 0 := fun j =>
    rx_gj_bound hC hn hsm D H hH hD hpad ht₁ h12 h2 i hi (le_refl a) hlow j
  set c : Fin n → ℝ := fun j => Kf * w j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg hKf0 (norm_nonneg _)
  set Hf : ℝ → ℝ := fun u => ∑ j : Fin n, (if j ∈ H.partners D u i then D.F u i j else 0) * c j
    with hHf
  have hHint : IntervalIntegrable Hf MeasureTheory.volume t₁ t₂ := by
    have hsum := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := t₁) (b := t₂)
      (Finset.univ : Finset (Fin n))
      (f := fun j u => (if j ∈ H.partners D u i then D.F u i j else 0) * c j)
      (fun j _ => (rx_g_int D hD hn H hH ht₁ h12 h2 i j).mul_const (c j))
    convert hsum using 1
    ext u
    simp [Finset.sum_apply, hHf]
  -- Pointwise domination of the score integrand.
  have hdom : ∀ u ∈ Icc t₁ t₂, (∑ j ∈ H.partners D u i,
      D.F u i j * ‖score f (D.t₀ + u) (D.γ u i) - score f (D.t₀ + u) (D.γ u j)‖) ≤ Hf u := by
    intro u hu
    have huD : u ∈ Icc 0 D.tf := ⟨ht₁.trans hu.1, hu.2.trans h2⟩
    have hui : u ≤ H.entry D i := le_trans hu.2 hi
    have hrhs : Hf u = ∑ j ∈ H.partners D u i, D.F u i j * c j := by
      simp only [hHf, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hrhs]
    apply Finset.sum_le_sum
    intro j hj
    have hPj : P j := ⟨u, hu, hj⟩
    apply mul_le_mul_of_nonneg_left _ (rx_F_nonneg D u i j)
    refine (rx_score_pair hC (rx_score_lip hC) hC.C_pos.le hn hsm D H hH hD hpad huD i j hui hj (hlow j hPj)).trans (le_of_eq ?_)
    simp only [hc, hKf]
    ring
  -- Comparison of the integrals.
  have hcmp : ∫ u in t₁..t₂, (∑ j ∈ H.partners D u i,
      D.F u i j * ‖score f (D.t₀ + u) (D.γ u i) - score f (D.t₀ + u) (D.γ u j)‖) ≤
      ∫ u in t₁..t₂, Hf u := by
    rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun u =>
        Finset.sum_nonneg fun j _ => mul_nonneg (rx_F_nonneg D u i j) (norm_nonneg _)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).1 hHint
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun u hu => hdom u ⟨hu.1.le, hu.2⟩)
  have hHsum : ∫ u in t₁..t₂, Hf u = ∑ j : Fin n, ∫ u in t₁..t₂,
      (if j ∈ H.partners D u i then D.F u i j else 0) * c j :=
    intervalIntegral.integral_finsetSum (fun j _ => (rx_g_int D hD hn H hH ht₁ h12 h2 i j).mul_const (c j))
  -- Per-partner bound.
  have hper : ∀ j : Fin n, (∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0) * c j) ≤
      if P j then 16 * Real.pi * (charge n / D.ε) * Kf else 0 := by
    intro j
    rw [intervalIntegral.integral_mul_const]
    calc (∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0)) * c j
        ≤ (if P j then 16 * Real.pi * (charge n / D.ε) / w j else 0) * c j :=
          mul_le_mul_of_nonneg_right (hB j) (hc0 j)
      _ = if P j then 16 * Real.pi * (charge n / D.ε) * Kf else 0 := by
          by_cases hP : P j
          · rw [if_pos hP, if_pos hP]
            have hw0 := (hwpos j hP).ne'
            simp only [hc]
            field_simp
          · rw [if_neg hP, if_neg hP, zero_mul]
  have hsumj : ∑ j : Fin n, (if P j then 16 * Real.pi * (charge n / D.ε) * Kf else 0) =
      16 * Real.pi * (charge n / D.ε) * Kf * ∑ j : Fin n, (if P j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  -- Cover of the partners by dyadic bands.
  have hcover : ∑ j : Fin n, (if P j then (1 : ℝ) else 0) ≤
      ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) := by
    have hpt : ∀ j : Fin n, (if P j then (1 : ℝ) else 0) ≤
        ∑ l ∈ Finset.range (M + 1), (if j ∈ J l then (1 : ℝ) else 0) := by
      intro j
      by_cases hj : P j
      · rw [if_pos hj]
        have hw1 : a ≤ w j := hlow j hj
        have hw2 : w j ≤ 2 ^ (M + 1) * a := le_trans (hwle j hj) (by linarith [hMU0])
        obtain ⟨l, hl, hl1, hl2⟩ := rx_cover a ha M (w j) hw1 hw2
        have hjl : j ∈ J l := by
          rw [hJ]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hl1, hl2⟩
        calc (1 : ℝ) = (if j ∈ J l then (1 : ℝ) else 0) := by rw [if_pos hjl]
          _ ≤ _ := Finset.single_le_sum (f := fun l => if j ∈ J l then (1 : ℝ) else 0)
              (fun l _ => by split_ifs <;> norm_num) (Finset.mem_range.2 hl)
      · rw [if_neg hj]
        exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
    calc ∑ j : Fin n, (if P j then (1 : ℝ) else 0)
        ≤ ∑ j : Fin n, ∑ l ∈ Finset.range (M + 1), (if j ∈ J l then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = ∑ l ∈ Finset.range (M + 1), ∑ j : Fin n, (if j ∈ J l then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Count in one band.
  have hcardB : ∀ l ∈ Finset.range (M + 1), ((J l).card : ℝ) ≤ Cc * L * (1 + 2 * L ^ 2 * D') := by
    intro l _
    by_cases hU2 : U l ≤ 2 * L ^ 2
    · have hUn : U l ≤ (n : ℝ) ^ 5 := le_trans hU2 hL2
      have hc' : ((J l).card : ℝ) ≤ Cc * L * (1 + (t₂ - t₁) * U l / H.hi D t₂ i) :=
        hcount l (U l) rfl hUn
      have hfac : (t₂ - t₁) * U l / H.hi D t₂ i ≤ 2 * L ^ 2 * D' := by
        have e : (t₂ - t₁) * U l / H.hi D t₂ i = (t₂ - t₁) / H.hi D t₂ i * U l := by ring
        rw [e, hD'def]
        calc (t₂ - t₁) / H.hi D t₂ i * U l ≤ (t₂ - t₁) / H.hi D t₂ i * (2 * L ^ 2) :=
              mul_le_mul_of_nonneg_left hU2 hD'
          _ = 2 * L ^ 2 * ((t₂ - t₁) / H.hi D t₂ i) := by ring
      calc ((J l).card : ℝ) ≤ Cc * L * (1 + (t₂ - t₁) * U l / H.hi D t₂ i) := hc'
        _ ≤ Cc * L * (1 + 2 * L ^ 2 * D') :=
            mul_le_mul_of_nonneg_left (by linarith [hfac]) (mul_nonneg hCc.le (by linarith))
    · have hz : ((J l).card : ℝ) = 0 := by
        refine hcard0 l fun j hj => ?_
        obtain ⟨_, hP', hU1, _⟩ := Finset.mem_filter.1
          (show j ∈ Finset.univ.filter (fun j => P j ∧ U l ≤ w j ∧ w j ≤ 2 * U l) from hj)
        have h3 := hwle j hP'
        have h4 := not_le.1 hU2
        linarith
      rw [hz]
      have h5 : 0 ≤ 2 * L ^ 2 * D' := mul_nonneg (by positivity) hD'
      exact mul_nonneg (mul_nonneg hCc.le (by linarith)) (by linarith)
  have hbands : ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) ≤
      (rxK + 2) * L * (Cc * L * (1 + 2 * L ^ 2 * D')) := by
    have hM1 : (M : ℝ) + 1 ≤ (rxK + 2) * L := by nlinarith
    have hnn : 0 ≤ Cc * L * (1 + 2 * L ^ 2 * D') :=
      mul_nonneg (mul_nonneg hCc.le (by linarith)) (by nlinarith)
    calc ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ)
        ≤ ∑ l ∈ Finset.range (M + 1), Cc * L * (1 + 2 * L ^ 2 * D') := Finset.sum_le_sum hcardB
      _ = ((M : ℝ) + 1) * (Cc * L * (1 + 2 * L ^ 2 * D')) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (rxK + 2) * L * (Cc * L * (1 + 2 * L ^ 2 * D')) :=
          mul_le_mul_of_nonneg_right hM1 hnn
  -- The polynomial comparison.
  have key : L ^ 2 * (1 + 2 * L ^ 2 * D') ≤ 2 * L ^ 4 * (1 + D') := by
    have hL2one : 1 ≤ L ^ 2 := by nlinarith
    have hL2' : L ^ 2 ≤ L ^ 4 := by
      have := mul_le_mul_of_nonneg_left hL2one (sq_nonneg L)
      nlinarith
    have h6 : 0 ≤ L ^ 4 * D' := mul_nonneg (by positivity) hD'
    nlinarith
  have hX : 0 ≤ (rxK + 2) * Cc := mul_nonneg (by linarith) hCc.le
  unfold Entries.crossJ
  calc _ ≤ ∫ u in t₁..t₂, Hf u := hcmp
    _ = ∑ j : Fin n, ∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0) * c j := hHsum
    _ ≤ ∑ j : Fin n, (if P j then 16 * Real.pi * (charge n / D.ε) * Kf else 0) :=
        Finset.sum_le_sum fun j _ => hper j
    _ = 16 * Real.pi * (charge n / D.ε) * Kf * ∑ j : Fin n, (if P j then (1 : ℝ) else 0) := hsumj
    _ ≤ 16 * Real.pi * (charge n / D.ε) * Kf * ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcover (by positivity)
    _ ≤ 16 * Real.pi * (charge n / D.ε) * Kf * ((rxK + 2) * L * (Cc * L * (1 + 2 * L ^ 2 * D'))) :=
        mul_le_mul_of_nonneg_left hbands (by positivity)
    _ ≤ 16 * Real.pi * (charge n / D.ε) * Kf * (2 * (rxK + 2) * Cc * L ^ 4 * (1 + D')) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (rxK + 2) * L * (Cc * L * (1 + 2 * L ^ 2 * D'))
            = (rxK + 2) * Cc * (L ^ 2 * (1 + 2 * L ^ 2 * D')) := by ring
          _ ≤ (rxK + 2) * Cc * (2 * L ^ 4 * (1 + D')) := mul_le_mul_of_nonneg_left key hX
          _ = 2 * (rxK + 2) * Cc * L ^ 4 * (1 + D') := by ring
    _ = 32 * Real.pi * Kf * (rxK + 2) * Cc * L ^ 4 * (charge n / D.ε) * (1 + D') := by ring

end ChaosF.Proofs
