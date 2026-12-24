module

public import ChaosF.Section3.Proofs.RegCross

/-! # Part F, Section 3: dyadic bounds for the impulse crossI (prefix `rx_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Regular partners are not omitted labels. -/
lemma rx_partner_notO (D : Block N) (H : Entries N) {u : ℝ} {i j : Fin N} (hj : j ∈ H.partners D u i) :
    j ∉ D.O := fun h => ((rx_mem_partners D H).1 hj).1 (Finset.mem_union_left _ h)

/-- The partner-restricted force is interval integrable. -/
lemma rx_g_int {n : ℕ} (D : Block n) (hD : D.Physical T pad f) (hn : 2 ≤ n) (H : Entries n) (hH : H.IsHistory D)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i j : Fin n) :
    IntervalIntegrable (fun u => if j ∈ H.partners D u i then D.F u i j else 0) volume t₁ t₂ := by
  have hsub : Icc t₁ t₂ ⊆ Icc 0 D.tf := fun x hx => ⟨ht₁.trans hx.1, hx.2.trans h2⟩
  have hFc : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := phys_F D hD hn i j
  have hIc : IntegrableOn (fun u => D.F u i j) (Icc t₁ t₂) := (hFc.mono hsub).integrableOn_Icc
  have h1 := hIc.indicator (rx_partner_meas D hD hn H hH.range i j)
  have hgI : IntegrableOn (fun u => if j ∈ H.partners D u i then D.F u i j else 0) (Icc t₁ t₂) := by
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Icc
    have hu' : u ∈ Icc 0 D.tf := hsub hu
    by_cases hp : j ∈ H.partners D u i
    · simp [Set.indicator_apply, hp, hu']
    · simp [Set.indicator_apply, hp]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h12).2 hgI

/-- The impulse of one partner, uniformly: zero when `j` is never a partner on the window. -/
lemma rx_gj_bound {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i : Fin n) (hi : t₂ ≤ H.entry D i)
    {b : ℝ} (hab : sc eUm n ≤ b)
    (hbw : ∀ j, (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) → b ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) (j : Fin n) :
    ∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0) ≤
      if (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) then
        16 * Real.pi * (charge n / D.ε) / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ else 0 := by
  by_cases hJ : ∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i
  · rw [if_pos hJ]
    exact rx_pair hC hn hsm D H hH hD hpad ht₁ h12 h2 i j hi (hab.trans (hbw j hJ))
  · rw [if_neg hJ]
    have hEq : EqOn (fun u => if j ∈ H.partners D u i then D.F u i j else 0) (fun _ => (0 : ℝ))
        (uIcc t₁ t₂) := by
      intro u hu
      rw [uIcc_of_le h12] at hu
      exact if_neg (fun hp => hJ ⟨u, hu, hp⟩)
    rw [intervalIntegral.integral_congr hEq]
    simp

/-- Every partner has relative speed at most `2 L²` (from the test `speed`). -/
lemma rx_w_le {K CR : ℝ} {n : ℕ} (D : Block n) (H : Entries n) (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O)
    {u : ℝ} {i j : Fin n} (hiO : i ∉ D.O) (hj : j ∈ H.partners D u i) :
    ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * logScale n ^ 2 := by
  have hi := (R.speed i hiO).1
  have hj' := (R.speed j (rx_partner_notO D H hj)).1
  have := norm_sub_le (D.γ 0 i).2 (D.γ 0 j).2
  linarith

/-- The algebra of the final constant. -/
lemma rx_final_alg {L Q b D' M Kc : ℝ} (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hb : 0 < b) (hD' : 0 ≤ D') (hK : 0 ≤ Kc)
    (hM : M ≤ Kc * L + 2) :
    Q * (4 / b * L + L * (M + 1) * D') ≤ Q * (4 * (Kc + 3) * L ^ 2 * (1 / b + D')) := by
  have hL0 : 0 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hKL : L ≤ (Kc + 3) * L ^ 2 := by nlinarith
  have hb' : 0 ≤ 1 / b := by positivity
  have h1 : 4 / b * L ≤ 4 * (Kc + 3) * L ^ 2 * (1 / b) := by
    have e : 4 / b * L = 4 * (1 / b) * L := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hKL (by positivity : (0:ℝ) ≤ 4 * (1 / b))
    nlinarith [this]
  have hM1 : (M + 1) * L ≤ (Kc + 3) * L ^ 2 := by
    have hh : M * L ≤ (Kc * L + 2) * L := mul_le_mul_of_nonneg_right hM hL0
    nlinarith [hh, hLL]
  have h2 : L * (M + 1) * D' ≤ 4 * (Kc + 3) * L ^ 2 * D' := by
    have e : L * (M + 1) * D' = ((M + 1) * L) * D' := by ring
    rw [e]
    have hh : ((M + 1) * L) * D' ≤ ((Kc + 3) * L ^ 2) * D' := mul_le_mul_of_nonneg_right hM1 hD'
    nlinarith [hh]
  have hsum : 4 / b * L + L * (M + 1) * D' ≤ 4 * (Kc + 3) * L ^ 2 * (1 / b + D') := by
    have e : 4 * (Kc + 3) * L ^ 2 * (1 / b + D') = 4 * (Kc + 3) * L ^ 2 * (1 / b) + 4 * (Kc + 3) * L ^ 2 * D' := by ring
    rw [e]
    linarith [h1, h2]
  exact mul_le_mul_of_nonneg_left hsum hQ

/-- `2 L² ≤ N⁵` for `N ≥ 2`, where `L = logScale N`. -/
lemma rx_L_le {n : ℕ} (hn : 2 ≤ n) : 2 * logScale n ^ 2 ≤ (n : ℝ) ^ 5 := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ logScale n := by linarith [ro_logScale_ge hn]
  have hLle : logScale n ≤ 2 * n := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * n)
    show Real.log (2 * (n : ℝ)) ≤ 2 * n
    linarith
  have h1 : logScale n ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ hL0 hLle 2
  have h3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have h4 : 0 ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- Dyadic bound for the impulse `crossI` on `[t₁,t₂]`, with threshold `b` for the partner speeds. -/
lemma rx_I_gen {Cf cf K CR : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i : Fin n) (hiO : i ∉ D.O)
    (hi : t₂ ≤ H.entry D i) (b : ℝ) (hb0 : 0 < b) (hab : sc eUm n ≤ b)
    (hbw : ∀ j : Fin n, (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) → b ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖)
    (Cc : ℝ) (hCc : 0 < Cc)
    (hcount : ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm n → U ≤ (n : ℝ) ^ 5 →
      ((Finset.univ.filter (fun j : Fin n => (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        Cc * logScale n * (1 + (t₂ - t₁) * U / H.hi D t₂ i)) :
    H.crossI D t₁ t₂ i ≤
      16 * Real.pi * (charge n / D.ε) * Cc * (4 * (rxK + 3) * logScale n ^ 2 * (1 / b + (t₂ - t₁) / H.hi D t₂ i)) := by
  classical
  have hKc0 : 0 ≤ rxK := rxK_nonneg
  have hMb := rx_M_bound
  obtain ⟨M, hMU0, hMle⟩ := hMb n hn
  have hL1 : 1 ≤ logScale n := ro_logScale_ge hn
  have hL2 := rx_L_le hn
  have ha : 0 < sc eUm n := rs_sc_pos eUm n (by omega)
  have hhi : 0 < H.hi D t₂ i := lt_of_lt_of_le (rs_sc_pos ehs n (by omega)) (le_max_left _ _)
  have hD' : 0 ≤ (t₂ - t₁) / H.hi D t₂ i := div_nonneg (by linarith) hhi.le
  have hs : 0 ≤ charge n / D.ε := div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (block_eps_pos D (by omega)).le
  set L := logScale n with hLdef
  set D' := (t₂ - t₁) / H.hi D t₂ i with hD'def
  set a := sc eUm n with ha_def
  set U : ℕ → ℝ := fun l => 2 ^ l * a with hU
  set P : Fin n → Prop := fun j => ∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i with hPdef
  set w : Fin n → ℝ := fun j => ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ with hwdef
  set J : ℕ → Finset (Fin n) := fun l => Finset.univ.filter (fun j => P j ∧ U l ≤ w j ∧ w j ≤ 2 * U l) with hJ
  have hUpos : ∀ l : ℕ, 0 < U l := fun l => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) l) ha
  -- Step A: the integral of the sum is a sum of integrals.
  have hA : H.crossI D t₁ t₂ i = ∑ j : Fin n, ∫ u in t₁..t₂,
      (if j ∈ H.partners D u i then D.F u i j else 0) := by
    unfold Entries.crossI
    have hpt : ∀ u : ℝ, ∑ j ∈ H.partners D u i, D.F u i j =
        ∑ j : Fin n, (if j ∈ H.partners D u i then D.F u i j else 0) := by
      intro u
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    intro j _
    exact rx_g_int D hD hn H hH ht₁ h12 h2 i j
  -- Step B: each integral is bounded by the partner bound.
  have hB : ∀ j : Fin n, (∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0)) ≤
      if P j then 16 * Real.pi * (charge n / D.ε) / w j else 0 := fun j =>
    rx_gj_bound hC hn hsm D H hH hD hpad ht₁ h12 h2 i hi hab hbw j
  -- Step C: pull out the constant.
  have hC2 : (∑ j : Fin n, (if P j then 16 * Real.pi * (charge n / D.ε) / w j else 0)) =
      16 * Real.pi * (charge n / D.ε) * ∑ j : Fin n, (if P j then 1 / w j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  -- Step D: each partner lies in a dyadic band.
  have hwle : ∀ j, P j → w j ≤ 2 * L ^ 2 := by
    intro j hj
    obtain ⟨u, hu, hpj⟩ := hj
    exact rx_w_le D H R hiO hpj
  have hwge : ∀ j, P j → a ≤ w j := by
    intro j hj
    exact hab.trans (hbw j hj)
  have hDband : (∑ j : Fin n, (if P j then 1 / w j else 0)) ≤
      ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) * (1 / U l) := by
    have hpt : ∀ j : Fin n, (if P j then 1 / w j else 0) ≤
        ∑ l ∈ Finset.range (M + 1), (if j ∈ J l then 1 / U l else 0) := by
      intro j
      by_cases hj : P j
      · rw [if_pos hj]
        have hw1 := hwge j hj
        have hw2 : w j ≤ 2 ^ (M + 1) * a := le_trans (hwle j hj) (by linarith [hMU0])
        obtain ⟨l, hl, hl1, hl2⟩ := rx_cover a ha M (w j) hw1 hw2
        have hjl : j ∈ J l := by
          rw [hJ]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hl1, hl2⟩
        have hle1 : 1 / w j ≤ 1 / U l := by
          apply one_div_le_one_div_of_le
          · exact hUpos l
          · exact hl1
        refine le_trans hle1 ?_
        have hmem : l ∈ Finset.range (M + 1) := Finset.mem_range.2 hl
        calc 1 / U l = (if j ∈ J l then 1 / U l else 0) := by rw [if_pos hjl]
          _ ≤ _ := Finset.single_le_sum (f := fun l => if j ∈ J l then 1 / U l else 0)
              (fun l _ => by
                split_ifs
                · exact (one_div_pos.2 (hUpos l)).le
                · exact le_rfl) hmem
      · rw [if_neg hj]
        exact Finset.sum_nonneg fun l _ => by
          split_ifs
          · exact (one_div_pos.2 (hUpos l)).le
          · exact le_rfl
    calc (∑ j : Fin n, (if P j then 1 / w j else 0))
        ≤ ∑ j : Fin n, ∑ l ∈ Finset.range (M + 1), (if j ∈ J l then 1 / U l else 0) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = ∑ l ∈ Finset.range (M + 1), ∑ j : Fin n, (if j ∈ J l then 1 / U l else 0) :=
          Finset.sum_comm
      _ = ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) * (1 / U l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  -- Step E: a band with no partner contributes zero.
  have hcard0 : ∀ l : ℕ, (∀ j : Fin n, j ∈ J l → False) → ((J l).card : ℝ) = 0 := by
    intro l h
    rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem (fun j hj => h j hj))]
    simp
  have hE : ∀ l ∈ Finset.range (M + 1), ((J l).card : ℝ) * (1 / U l) ≤
      Cc * L * ((if b ≤ 2 * U l then 1 / U l else 0) + D') := by
    intro l _
    by_cases hbU : b ≤ 2 * U l
    · rw [if_pos hbU]
      by_cases hUn : U l ≤ (n : ℝ) ^ 5
      · have hc : ((J l).card : ℝ) ≤ Cc * L * (1 + (t₂ - t₁) * U l / H.hi D t₂ i) :=
          hcount l (U l) rfl hUn
        have hpos : 0 ≤ 1 / U l := (one_div_pos.2 (hUpos l)).le
        calc ((J l).card : ℝ) * (1 / U l)
            ≤ (Cc * L * (1 + (t₂ - t₁) * U l / H.hi D t₂ i)) * (1 / U l) :=
              mul_le_mul_of_nonneg_right hc hpos
          _ = Cc * L * (1 / U l + D') := by
              rw [hD'def]
              have : U l ≠ 0 := (hUpos l).ne'
              have hh : H.hi D t₂ i ≠ 0 := hhi.ne'
              field_simp
      · have hz : ((J l).card : ℝ) = 0 := by
          refine hcard0 l fun j hj => ?_
          obtain ⟨_, hP', hU1, _⟩ := Finset.mem_filter.1 (show j ∈ Finset.univ.filter
            (fun j => P j ∧ U l ≤ w j ∧ w j ≤ 2 * U l) from hj)
          have := hwle j hP'
          have h5 : 2 * L ^ 2 ≤ (n : ℝ) ^ 5 := hL2
          linarith
        rw [hz, zero_mul]
        exact mul_nonneg (mul_nonneg hCc.le (by linarith)) (add_nonneg (one_div_pos.2 (hUpos l)).le hD')
    · rw [if_neg hbU, zero_add]
      have hz : ((J l).card : ℝ) = 0 := by
        refine hcard0 l fun j hj => ?_
        obtain ⟨_, hP', _, hU2⟩ := Finset.mem_filter.1 (show j ∈ Finset.univ.filter
          (fun j => P j ∧ U l ≤ w j ∧ w j ≤ 2 * U l) from hj)
        have := hbw j hP'
        have hb2 := not_le.1 hbU
        linarith
      rw [hz, zero_mul]
      exact mul_nonneg (mul_nonneg hCc.le (by linarith)) hD'
  -- Step F: sum over the bands.
  have hF : ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) * (1 / U l) ≤
      Cc * L * (4 / b + ((M : ℝ) + 1) * D') := by
    have hgeo := rx_geo a b ha hb0 (M + 1)
    calc ∑ l ∈ Finset.range (M + 1), ((J l).card : ℝ) * (1 / U l)
        ≤ ∑ l ∈ Finset.range (M + 1), Cc * L * ((if b ≤ 2 * U l then 1 / U l else 0) + D') :=
          Finset.sum_le_sum fun l hl => hE l hl
      _ = Cc * L * (∑ l ∈ Finset.range (M + 1), (if b ≤ 2 * U l then 1 / U l else 0)
            + ((M : ℝ) + 1) * D') := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Cc * L * (4 / b + ((M : ℝ) + 1) * D') := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCc.le (by linarith))
          exact add_le_add hgeo le_rfl
  -- Step G: assemble.
  have hQ : 0 ≤ 16 * Real.pi * (charge n / D.ε) * Cc := by positivity
  have hMle' : (M : ℝ) ≤ rxK * L + 2 := by linarith [hMle]
  have hD'0 : 0 ≤ D' := hD'
  rw [hA]
  calc ∑ j : Fin n, (∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0))
      ≤ ∑ j : Fin n, (if P j then 16 * Real.pi * (charge n / D.ε) / w j else 0) :=
        Finset.sum_le_sum fun j _ => hB j
    _ = 16 * Real.pi * (charge n / D.ε) * ∑ j : Fin n, (if P j then 1 / w j else 0) := hC2
    _ ≤ 16 * Real.pi * (charge n / D.ε) * (Cc * L * (4 / b + ((M : ℝ) + 1) * D')) :=
        mul_le_mul_of_nonneg_left (hDband.trans hF) (by positivity)
    _ = 16 * Real.pi * (charge n / D.ε) * Cc * (4 / b * L + L * ((M : ℝ) + 1) * D') := by ring
    _ ≤ 16 * Real.pi * (charge n / D.ε) * Cc * (4 * (rxK + 3) * L ^ 2 * (1 / b + D')) :=
        rx_final_alg hL1 hQ (by positivity) hD'0 hKc0 hMle'

end ChaosF.Proofs
