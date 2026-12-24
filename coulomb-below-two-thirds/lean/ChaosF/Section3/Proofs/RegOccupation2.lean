module

public import ChaosF.Section3.Proofs.RegOccupation

/-! # Part F, Section 3: the occupation clause of the regular bounds (FILE 2, assembly)

The labels outside the current set are split into the non-secondary ones (displacement `≤ sc (-1/3) N`, cubes of side `sc (-1/3) N`)
and the secondary ones (displacement `≤ 2 sc ebs N`, cubes of side `sc ebs N`); each class is bounded by `ro_class_bound`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

variable {N : ℕ}

section Arith

lemma ro_sc_add (a b : ℝ) (n : ℕ) (hn : 0 < n) : sc a n * sc b n = sc (a + b) n := by
  unfold sc
  exact (Real.rpow_add (by exact_mod_cast hn) a b).symm

lemma ro_one_le_mul (c : ℝ) (hc : -1 ≤ c) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (n : ℝ) * sc c n := by
  have hn0 : 0 < n := hn
  have h := ro_sc_add 1 c n hn0
  have h1 : sc 1 n = (n : ℝ) := by
    unfold sc
    exact Real.rpow_one _
  rw [h1] at h
  rw [h]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.one_le_rpow hn' (by linarith)

lemma ro_sc_le_one (c : ℝ) (hc : c ≤ 0) (n : ℕ) (hn : 1 ≤ n) : sc c n ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold sc
  exact Real.rpow_le_one_of_one_le_of_nonpos hn' hc

lemma ro_sc_pos (c : ℝ) (n : ℕ) (hn : 1 ≤ n) : 0 < sc c n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sc
  exact Real.rpow_pos_of_pos hn' c

/-- The threshold of the size of `N`, uniform in the data. -/
def ro_large (n : ℕ) : Prop := 2 ≤ n ∧ 8 * sc (eH + eD EStar) n ≤ sc (-(1 / 3)) n

lemma ro_large_eventually : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ro_large n := by
  have hlt : eH + eD EStar < -(1 / 3) := by
    simp only [eH, eD, ed0, eP, EStar, eta]
    norm_num
  obtain ⟨N₁, h⟩ := rg_pow_small (eH + eD EStar) (-(1 / 3)) 8 1 hlt (by norm_num) (by norm_num)
  refine ⟨max N₁ 2, fun n hn => ⟨?_, ?_⟩⟩
  · exact (le_max_right _ _).trans hn
  · have := h n ((le_max_left _ _).trans hn)
    linarith

lemma ro_logScale_ge (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log 4 ≤ Real.log (2 * (N : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := Real.log_two_gt_d9
  linarith

lemma ro_nat_log_le (hN : 2 ≤ N) : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log N := by
  have h := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma ro_eps_cube (β : ℝ) (hβ : BetaRange β) (hN : 1 ≤ N) : (N : ℝ) * (coreRadius β N) ^ 3 ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coreRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  rw [show (N : ℝ) * (N : ℝ) ^ (-β * ((3 : ℕ) : ℝ)) = (N : ℝ) ^ (1 + -β * ((3 : ℕ) : ℝ)) by
    rw [Real.rpow_add hN0, Real.rpow_one]]
  apply Real.rpow_le_one_of_one_le_of_nonpos hN1
  push_cast
  linarith [hβ.1]

lemma ro_eps_le (β : ℝ) (hβ : BetaRange β) (c : ℝ) (hc : -β ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    coreRadius β n ≤ sc c n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold coreRadius sc
  exact Real.rpow_le_rpow_of_exponent_le hn' hc

end Arith

section Disp

lemma ro_disp_nonsec {v : ℝ} (hL : ro_large N) (k : Cls) (hk : k ≠ Cls.secondary)
    (hv : v ≤ 2 * sc eH N * S3.guard N k) : v ≤ sc (-(1 / 3)) N := by
  have hN : 1 ≤ N := by have := hL.1; omega
  have hg := rg_guard_nonsec_le N hN k hk
  have hs : 0 ≤ sc eH N := (ro_sc_pos eH N hN).le
  have h1 : 2 * sc eH N * S3.guard N k ≤ 2 * sc eH N * (4 * sc (eD EStar) N) :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have h2 : sc eH N * sc (eD EStar) N = sc (eH + eD EStar) N := ro_sc_add _ _ N (by omega)
  have h3 : 2 * sc eH N * (4 * sc (eD EStar) N) = 8 * sc (eH + eD EStar) N := by
    rw [← h2]
    ring
  have := hL.2
  linarith

lemma ro_disp_sec {v : ℝ} (hN : 1 ≤ N) (hv : v ≤ 2 * sc eH N * S3.guard N Cls.secondary) : v ≤ 2 * sc ebs N := by
  have hg : S3.guard N Cls.secondary = sc eds N := rfl
  rw [hg] at hv
  have h2 : sc eH N * sc eds N = sc (eH + eds) N := ro_sc_add _ _ N (by omega)
  have hle : sc (eH + eds) N ≤ sc ebs N := rg_sc_le (by simp only [eH, eds, ebs, eta]; norm_num) N hN
  have h3 : 2 * sc eH N * sc eds N = 2 * sc (eH + eds) N := by
    rw [← h2]
    ring
  linarith

end Disp

section Main

variable {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma ro_eps_pos (β : ℝ) (hN : 1 ≤ N) : 0 < coreRadius β N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

lemma ro_scD_eq : scD N = sc (-(1 / 3)) N := rfl

lemma ro_sum_card (S : Finset (Fin N)) : (S.card : ℝ) ≤ N := by
  have h : S.card ≤ N := (Finset.card_le_univ S).trans (by simp)
  exact_mod_cast h

/-- **The occupation clause** `II:eq:occupation`, for a physical block with `D.tf < pad`, when `N` is large. -/
lemma ro_occupation (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {K CR : ℝ}
    (R : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O) (H : Entries N) (hH : H.IsHistory D)
    (hL : ro_large N) :
    ∀ u ∈ Icc 0 D.tf, ∀ x : Pos,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤
        (48000 * CR + 2) * logScale N ^ 4 := by
  intro u hu x
  have hN2 : 2 ≤ N := hL.1
  have hN : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hL3 : 1 ≤ logScale N ^ 3 := one_le_pow₀ hL1
  have hL4 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  have hu3 : u ∈ Icc 0 (3 * sc eH N) := ⟨hu.1, by linarith [hu.2, hD.range.2, ro_sc_pos eH N hN]⟩
  have hCR : 0 ≤ CR := by
    have h0 := R.ball u hu3 x
    have hc : (0 : ℝ) ≤ CR * logScale N ^ 3 := (Nat.cast_nonneg _).trans h0
    by_contra h
    push_neg at h
    have := mul_neg_of_neg_of_pos h (pow_pos (show (0 : ℝ) < logScale N by linarith) 3)
    linarith
  have hε : 0 < D.ε := ro_eps_pos D.β hN
  have hcube : (N : ℝ) * D.ε ^ 3 ≤ 1 := ro_eps_cube D.β hD.beta hN
  have hscD0 : 0 < scD N := by rw [ro_scD_eq]; exact ro_sc_pos _ N hN
  have hentry : ∀ j, j ∉ H.cur D u → u ≤ H.entry D j :=
    fun j hj => ((rg_notmem_cur_iff D H j hu.2).1 hj).2.le
  have hOut : ∀ j, j ∉ H.cur D u → j ∉ D.O :=
    fun j hj => ((rg_notmem_cur_iff D H j hu.2).1 hj).1
  -- the number of dyadic shells
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℕ, Kn = Nat.log 2 N + 1 := ⟨_, rfl⟩
  have hNlt : (N : ℝ) < 2 ^ Kn := by
    have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    rw [hKn]
    exact_mod_cast h1
  have hlogdef : logScale N = Real.log N + Real.log 2 := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) (by linarith)]
    ring
  have hKn1 : (Kn : ℝ) + 1 ≤ 4 * logScale N := by
    have hkn' : (Kn : ℝ) = (Nat.log 2 N : ℝ) + 1 := by rw [hKn]; push_cast; ring
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hl2 := Real.log_two_gt_d9
    linarith [ro_nat_log_le hN2]
  have hkn : ∀ c : ℝ, -1 ≤ c → c ≤ 0 → 2 + 2 * sc c N ≤ 2 ^ Kn * (8 * sc c N) := by
    intro c hc1 hc0
    have hsc := ro_sc_pos c N hN
    have hone := ro_one_le_mul c hc1 N hN
    have hle1 := ro_sc_le_one c hc0 N hN
    have hmul : (N : ℝ) * sc c N ≤ 2 ^ Kn * sc c N := mul_le_mul_of_nonneg_right hNlt.le hsc.le
    nlinarith
  -- the two classes of labels outside the current set
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N), F = Finset.univ.filter (fun j => j ∉ H.cur D u) := ⟨_, rfl⟩
  have hmemF : ∀ j, j ∈ F ↔ j ∉ H.cur D u := fun j => by rw [hF, Finset.mem_filter]; simp
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin N), S = F.filter (fun j => ¬ D.kind j = Cls.secondary) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (Fin N), S = F.filter (fun j => D.kind j = Cls.secondary) := ⟨_, rfl⟩
  have hmemS1 : ∀ j, j ∈ S1 ↔ j ∉ H.cur D u ∧ ¬ D.kind j = Cls.secondary := fun j => by
    rw [hS1, Finset.mem_filter, hmemF]
  have hmemS2 : ∀ j, j ∈ S2 ↔ j ∉ H.cur D u ∧ D.kind j = Cls.secondary := fun j => by
    rw [hS2, Finset.mem_filter, hmemF]
  -- the primary and medium labels
  have hdisp1 : ∀ j ∈ S1, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ scD N := by
    intro j hj
    obtain ⟨hjc, hk⟩ := (hmemS1 j).1 hj
    have hp := rg_position_clause D H hH hD hpad u hu j (hentry j hjc)
    rw [ro_scD_eq]
    exact ro_disp_nonsec hL (D.kind j) hk hp
  have hB1 : ∀ p : Pos, ((S1.filter fun j => ‖(D.bar u j).1 - p‖ ≤ 10 * scD N).card : ℝ) ≤
      CR * logScale N ^ 3 := by
    intro p
    have hsub : S1.filter (fun j => ‖(D.bar u j).1 - p‖ ≤ 10 * scD N) ⊆
        ballCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) u (10 * logScale N * scD N) p := by
      intro j hj
      obtain ⟨hjS, hd⟩ := Finset.mem_filter.1 hj
      obtain ⟨hjc, _⟩ := (hmemS1 j).1 hjS
      have hd' : ‖(D.bar u j).1 - p‖ ≤ 10 * logScale N * scD N := by
        nlinarith [hd, hL1, hscD0]
      simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hOut j hjc, trivial⟩, hd'⟩
    exact (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub) |>.trans (R.ball u hu3 p)
  have hbound1 : ∑ j ∈ S1, ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤
      6000 * (((Kn : ℕ) : ℝ) + 1) * (CR * logScale N ^ 3) + (S1.card : ℝ) * D.ε ^ 3 :=
    ro_class_bound (S := S1) (fun j => (D.bar u j).1) (fun j => (D.γ u j).1) x
      (ℓ := scD N) (δ := scD N) (ε := D.ε) (B := CR * logScale N ^ 3) (K := Kn)
      hscD0 hε (by rw [ro_scD_eq]; exact ro_eps_le D.β hD.beta (-(1 / 3)) (by linarith [hD.beta.1]) N hN)
      hscD0.le (by linarith) (mul_nonneg hCR (by linarith))
      (by rw [ro_scD_eq]; linarith [hkn (-(1 / 3)) (by norm_num) (by norm_num), ro_sc_pos (-(1 / 3)) N hN])
      hB1 hdisp1
  -- the secondary labels
  have hebs1 : -(7 / 10 : ℝ) ≤ ebs := by simp only [ebs, eta]; norm_num
  have hebs0 : ebs ≤ 0 := by simp only [ebs, eta]; norm_num
  have hdisp2 : ∀ j ∈ S2, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc ebs N := by
    intro j hj
    obtain ⟨hjc, hk⟩ := (hmemS2 j).1 hj
    have hp := rg_position_clause D H hH hD hpad u hu j (hentry j hjc)
    rw [hk] at hp
    exact ro_disp_sec hN hp
  have hB2 : ∀ p : Pos, ((S2.filter fun j => ‖(D.bar u j).1 - p‖ ≤ 10 * sc ebs N).card : ℝ) ≤ CR := by
    intro p
    have hsub : S2.filter (fun j => ‖(D.bar u j).1 - p‖ ≤ 10 * sc ebs N) ⊆
        ballCount D.φ D.t₀ (D.γ 0) (live D.O fun j => cls D.φ D.t₀ (D.γ 0) D.m₀ D.O j = .secondary)
          u (20 * sc ebs N) p := by
      intro j hj
      obtain ⟨hjS, hd⟩ := Finset.mem_filter.1 hj
      obtain ⟨hjc, hk⟩ := (hmemS2 j).1 hjS
      have hsc := ro_sc_pos ebs N hN
      simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hOut j hjc, hk⟩, hd.trans (by linarith)⟩
    exact (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub) |>.trans (R.ball_secondary u hu3 p)
  have hbound2 : ∑ j ∈ S2, ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤
      6000 * (((Kn : ℕ) : ℝ) + 1) * CR + (S2.card : ℝ) * D.ε ^ 3 :=
    ro_class_bound (S := S2) (fun j => (D.bar u j).1) (fun j => (D.γ u j).1) x
      (ℓ := sc ebs N) (δ := 2 * sc ebs N) (ε := D.ε) (B := CR) (K := Kn)
      (ro_sc_pos ebs N hN) hε
      (ro_eps_le D.β hD.beta ebs (by linarith [hD.beta.1]) N hN)
      (by linarith [ro_sc_pos ebs N hN]) (by linarith [ro_sc_pos ebs N hN]) hCR
      (by linarith [hkn ebs (by norm_num [ebs, eta]) hebs0, ro_sc_pos ebs N hN]) hB2 hdisp2
  -- the sum over the labels outside the current set
  have hsplit : ∑ j ∈ F, ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ =
      ∑ j ∈ S2, ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ + ∑ j ∈ S1, ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ := by
    rw [hS1, hS2]
    exact (Finset.sum_filter_add_sum_filter_not F (fun j => D.kind j = Cls.secondary) _).symm
  rw [← hF, hsplit]
  -- the arithmetic of the constants
  have hA1 : 6000 * (((Kn : ℕ) : ℝ) + 1) * (CR * logScale N ^ 3) ≤ 24000 * CR * logScale N ^ 4 := by
    have hCRL : 0 ≤ CR * logScale N ^ 3 := mul_nonneg hCR (pow_nonneg hL0 3)
    calc 6000 * (((Kn : ℕ) : ℝ) + 1) * (CR * logScale N ^ 3)
        = 6000 * ((((Kn : ℕ) : ℝ) + 1) * (CR * logScale N ^ 3)) := by ring
      _ ≤ 6000 * ((4 * logScale N) * (CR * logScale N ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKn1 hCRL) (by norm_num)
      _ = 24000 * CR * logScale N ^ 4 := by ring
  have hLL : logScale N ≤ logScale N ^ 4 := by
    have : logScale N ^ 4 = logScale N * logScale N ^ 3 := by ring
    rw [this]
    exact le_mul_of_one_le_right hL0 hL3
  have hA2 : 6000 * (((Kn : ℕ) : ℝ) + 1) * CR ≤ 24000 * CR * logScale N ^ 4 := by
    have t2a : (((Kn : ℕ) : ℝ) + 1) * CR ≤ 4 * logScale N * CR := mul_le_mul_of_nonneg_right hKn1 hCR
    have t2b : 4 * logScale N * CR ≤ 4 * logScale N ^ 4 * CR :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLL (by norm_num)) hCR
    nlinarith [t2a, t2b]
  have c1 : (S1.card : ℝ) * D.ε ^ 3 ≤ N * D.ε ^ 3 :=
    mul_le_mul_of_nonneg_right (ro_sum_card S1) (pow_nonneg hε.le 3)
  have c2 : (S2.card : ℝ) * D.ε ^ 3 ≤ N * D.ε ^ 3 :=
    mul_le_mul_of_nonneg_right (ro_sum_card S2) (pow_nonneg hε.le 3)
  nlinarith [hbound1, hbound2, c1, c2, hcube, hA1, hA2, hL4]

end Main

end ChaosF.Proofs
