module

public import ChaosF.Section3.Proofs.RegCount
public import ChaosF.Section9.Proofs.OmiRegularShort
public import ChaosF.Section9.Proofs.OmiRegularWeight

/-! # Regular partner counts and weighted impulses at the fixed short scale -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set MeasureTheory Classical

theorem omi_regular_count (T pad Cf cf : ℝ) (m₀ : ℕ) (CR : ℝ) (hCR : 0 < CR)
    (K : ℝ) (hK : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O →
      t ≤ H.entry D i → ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm N → U ≤ (N : ℝ) ^ 5 →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        C * logScale N * (1 + (t₂ - t₁) * U / sc ehs N) := by
  obtain ⟨C, hC, N₀, hN⟩ := omi_regular_short T pad Cf cf m₀ CR hCR K hK
  refine ⟨C, hC, max N₀ 2, fun f hf N hNN D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5 t₁ t₂ ht₁ ht₁₂ ht₂ => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNN
  have hNN' : N₀ ≤ N := le_trans (le_max_left _ _) hNN
  have hN1 : 1 ≤ N := by omega
  have hL0 : 0 ≤ logScale N := by linarith [ro_logScale_ge hN2]
  have hCL : 0 ≤ C * logScale N := mul_nonneg hC.le hL0
  have hUpos : 0 < U := by
    rw [hUd]; exact mul_pos (by positivity) (rs_sc_pos _ N hN1)
  have hpos : 0 < sc ehs N := rs_sc_pos ehs N hN1
  have hcard : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → (b - a) * U ≤ sc ehs N →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤ C * logScale N :=
    fun a b ha hab hb hle => hN f hf N hNN' D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5 a b ha hab hb ((le_div_iff₀ hUpos).mpr hle)
  have hkey : ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → (b - a) * U ≤ ((k : ℝ) + 1) * sc ehs N →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        ((k : ℝ) + 1) * (C * logScale N) := by
    intro k
    induction k with
    | zero =>
      intro a b ha hab hb hle
      have := hcard a b ha hab hb (by simpa using hle)
      simpa using this
    | succ k ih =>
      intro a b ha hab hb hle
      have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      by_cases hsm : (b - a) * U ≤ sc ehs N
      · have := hcard a b ha hab hb hsm
        push_cast
        nlinarith [mul_nonneg hkpos hCL]
      · push_neg at hsm
        obtain ⟨m, hm⟩ : ∃ m : ℝ, m = b - sc ehs N / U := ⟨_, rfl⟩
        have hdiv : sc ehs N / U * U = sc ehs N := div_mul_cancel₀ _ hUpos.ne'
        have hx0 : 0 ≤ sc ehs N / U := div_nonneg hpos.le hUpos.le
        have hbm : (b - m) * U = sc ehs N := by rw [hm, sub_sub_cancel, hdiv]
        have hmaU : (m - a) * U = (b - a) * U - sc ehs N := by
          rw [hm]; linear_combination -hdiv
        have hma : a ≤ m := by
          by_contra hc
          push_neg at hc
          have : (m - a) * U < 0 := mul_neg_of_neg_of_pos (by linarith) hUpos
          linarith
        have hmb : m ≤ b := by linarith
        have hle' : (b - a) * U ≤ ((k : ℝ) + 1 + 1) * sc ehs N := by push_cast at hle; linarith
        have hsplit := rc_split (fun u j => j ∈ H.partners D u i)
          (fun j => U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) a m b hma hmb
        have hsplit' := (Nat.cast_le (α := ℝ)).2 hsplit
        push_cast at hsplit'
        have h1 := ih a m ha hma (le_trans hmb hb) (by linarith)
        have h2 := hcard m b (le_trans ha hma) hmb hb hbm.le
        push_cast
        linarith
  have hx0 : 0 ≤ (t₂ - t₁) * U / sc ehs N := div_nonneg (mul_nonneg (by linarith) hUpos.le) hpos.le
  have hfl := hkey ⌊(t₂ - t₁) * U / sc ehs N⌋₊ t₁ t₂ ht₁ ht₁₂ ht₂ (by
    have h := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one ((t₂ - t₁) * U / sc ehs N))
    linarith)
  have hkx : ((⌊(t₂ - t₁) * U / sc ehs N⌋₊ : ℕ) : ℝ) ≤ (t₂ - t₁) * U / sc ehs N :=
    Nat.floor_le hx0
  have hmul := mul_le_mul_of_nonneg_right hkx hCL
  linarith

variable {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma omi_regular_weight_short {Cf cf K CR : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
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
        Cc * logScale n * (1 + (t₂ - t₁) * U / sc ehs n)) :
    (∫ u in t₁..t₂, ∑ j ∈ H.partners D u i, D.F u i j * min 1 (D.r u i j + D.w u i j)) ≤
      32 * Real.pi * (3) * (rxK + 2) * Cc * logScale n ^ 4 *
        (charge n / D.ε) * (1 + (t₂ - t₁) / sc ehs n) := by
  classical
  have hKc0 : 0 ≤ rxK := rxK_nonneg
  have hMb := rx_M_bound
  obtain ⟨M, hMU0, hMle⟩ := hMb n hn
  have hL1 : 1 ≤ logScale n := ro_logScale_ge hn
  have hL2 := rx_L_le hn
  have ha : 0 < sc eUm n := rs_sc_pos eUm n (by omega)
  have hhi : 0 < sc ehs n := rs_sc_pos ehs n (by omega)
  have hD' : 0 ≤ (t₂ - t₁) / sc ehs n := div_nonneg (by linarith) hhi.le
  have hs : 0 ≤ charge n / D.ε :=
    div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (block_eps_pos D (by omega)).le
  have hKf0 : (0 : ℝ) ≤ 3 := by norm_num
  set L := logScale n with hLdef
  set D' := (t₂ - t₁) / sc ehs n with hD'def
  set a := sc eUm n with ha_def
  set Kf : ℝ := 3 with hKf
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
  -- Pointwise domination of the weighted integrand.
  have hdom : ∀ u ∈ Icc t₁ t₂, (∑ j ∈ H.partners D u i,
      D.F u i j * min 1 (D.r u i j + D.w u i j)) ≤ Hf u := by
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
    exact omi_regular_weight_pair hC hn hsm D H hH hD hpad huD i j hui hj (hlow j hPj)
  -- Comparison of the integrals.
  have hcmp : ∫ u in t₁..t₂, (∑ j ∈ H.partners D u i,
      D.F u i j * min 1 (D.r u i j + D.w u i j)) ≤
      ∫ u in t₁..t₂, Hf u :=
    intervalIntegral.integral_mono_on h12 (omi_regular_weight_int D hD hn H hH ht₁ h12 h2 i)
      hHint hdom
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
      have hc' : ((J l).card : ℝ) ≤ Cc * L * (1 + (t₂ - t₁) * U l / sc ehs n) :=
        hcount l (U l) rfl hUn
      have hfac : (t₂ - t₁) * U l / sc ehs n ≤ 2 * L ^ 2 * D' := by
        have e : (t₂ - t₁) * U l / sc ehs n = (t₂ - t₁) / sc ehs n * U l := by ring
        rw [e, hD'def]
        calc (t₂ - t₁) / sc ehs n * U l ≤ (t₂ - t₁) / sc ehs n * (2 * L ^ 2) :=
              mul_le_mul_of_nonneg_left hU2 hD'
          _ = 2 * L ^ 2 * ((t₂ - t₁) / sc ehs n) := by ring
      calc ((J l).card : ℝ) ≤ Cc * L * (1 + (t₂ - t₁) * U l / sc ehs n) := hc'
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
