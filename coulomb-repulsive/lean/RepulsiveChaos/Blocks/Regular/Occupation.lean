module
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Blocks.Launch.Grid

/-! Occupation from ball counts (RG3) and covering counts. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- Covering count: the number of labels within distance `R` of any point is at most
`(2R/g+2)^3` times the bound `c` on the labels in every `2g`-ball. -/
lemma cover_count {α : Type*} (g R c : ℝ) (hg : 0 < g) (hR : 0 ≤ R) (J : Finset α)
    (y : α → Pos)
    (hH : ∀ x : Pos, ((J.filter (fun j => ‖y j - x‖ ≤ 2*g)).card : ℝ) ≤ c) (x : Pos) :
    ((J.filter (fun j => ‖y j - x‖ ≤ R)).card : ℝ) ≤ (2*R/g + 2)^3 * c := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 3 → ℤ), P = Fintype.piFinset
      (fun i : Fin 3 => Finset.Icc ⌊(x i - R)/g + 1/2⌋ ⌊(x i + R)/g + 1/2⌋) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have h := hH x
    exact le_trans (by positivity) h
  have hsub : J.filter (fun j => ‖y j - x‖ ≤ R) ⊆
      P.biUnion (fun p => J.filter (fun j => ‖y j - gridPos g p‖ ≤ 2*g)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjJ, hjR⟩ := hj
    rw [Finset.mem_biUnion]
    refine ⟨fun i => ⌊y j i / g + 1/2⌋, ?_, ?_⟩
    · rw [hP, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hc : |y j i - x i| ≤ R := by
        have h := PiLp.norm_apply_le (y j - x) i
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h
        exact le_trans h hjR
      have hab := abs_le.1 hc
      constructor
      · apply Int.floor_mono
        have : (x i - R) / g ≤ y j i / g := div_le_div_of_nonneg_right (by linarith [hab.1]) hg.le
        linarith
      · apply Int.floor_mono
        have : y j i / g ≤ (x i + R) / g := div_le_div_of_nonneg_right (by linarith [hab.2]) hg.le
        linarith
    · rw [Finset.mem_filter]
      refine ⟨hjJ, ?_⟩
      have h := grid_round hg (y j)
      have h2 : ‖y j - gridPos g (fun i => ⌊y j i / g + 1/2⌋)‖ ≤ 2*g := by
        linarith
      exact h2
  have h1 := Finset.card_le_card hsub
  have h2 : (J.filter (fun j => ‖y j - x‖ ≤ R)).card ≤
      ∑ p ∈ P, (J.filter (fun j => ‖y j - gridPos g p‖ ≤ 2*g)).card :=
    le_trans h1 Finset.card_biUnion_le
  have h3 : ((J.filter (fun j => ‖y j - x‖ ≤ R)).card : ℝ) ≤ ∑ p ∈ P, c := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this
    exact le_trans this (Finset.sum_le_sum fun p _ => hH _)
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have hPcard : (P.card : ℝ) ≤ (2*R/g + 2)^3 := by
    rw [hP, Fintype.card_piFinset]
    push_cast
    have hfac : ∀ i : Fin 3, ((Finset.Icc ⌊(x i - R)/g + 1/2⌋ ⌊(x i + R)/g + 1/2⌋).card : ℝ) ≤
        2*R/g + 2 := by
      intro i
      rw [Int.card_Icc]
      have hab : ⌊(x i - R)/g + 1/2⌋ ≤ ⌊(x i + R)/g + 1/2⌋ := by
        apply Int.floor_mono
        have : (x i - R) / g ≤ (x i + R) / g := div_le_div_of_nonneg_right (by linarith) hg.le
        linarith
      have hu := Int.floor_le ((x i + R)/g + 1/2)
      have hl := Int.lt_floor_add_one ((x i - R)/g + 1/2)
      have e1 : (x i + R)/g + 1/2 - ((x i - R)/g + 1/2) = 2*R/g := by ring
      have hcast : (((⌊(x i + R)/g + 1/2⌋ + 1 - ⌊(x i - R)/g + 1/2⌋).toNat : ℕ) : ℝ) =
          ((⌊(x i + R)/g + 1/2⌋ : ℝ) + 1 - ⌊(x i - R)/g + 1/2⌋) := by
        have hnn : (0:ℤ) ≤ ⌊(x i + R)/g + 1/2⌋ + 1 - ⌊(x i - R)/g + 1/2⌋ := by linarith
        have := Int.toNat_of_nonneg hnn
        rw [← Int.cast_natCast, this]
        push_cast; ring
      rw [hcast]
      have hb : ((⌊(x i + R)/g + 1/2⌋ : ℤ) : ℝ) ≤ (x i + R)/g + 1/2 := hu
      have ha : ((x i - R)/g + 1/2) < ((⌊(x i - R)/g + 1/2⌋ : ℤ) : ℝ) + 1 := hl
      linarith
    have hA : (0:ℝ) ≤ 2*R/g + 2 := by
      have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR) hg.le
      linarith
    have hf0 := Nat.cast_nonneg (α := ℝ) (Finset.Icc ⌊(x 0 - R)/g + 1/2⌋ ⌊(x 0 + R)/g + 1/2⌋).card
    have hf1 := Nat.cast_nonneg (α := ℝ) (Finset.Icc ⌊(x 1 - R)/g + 1/2⌋ ⌊(x 1 + R)/g + 1/2⌋).card
    rw [Fin.prod_univ_three]
    calc ((Finset.Icc ⌊(x 0 - R)/g + 1/2⌋ ⌊(x 0 + R)/g + 1/2⌋).card : ℝ) *
          ((Finset.Icc ⌊(x 1 - R)/g + 1/2⌋ ⌊(x 1 + R)/g + 1/2⌋).card : ℝ) *
          ((Finset.Icc ⌊(x 2 - R)/g + 1/2⌋ ⌊(x 2 + R)/g + 1/2⌋).card : ℝ)
        ≤ (2*R/g + 2) * (2*R/g + 2) * (2*R/g + 2) :=
          mul_le_mul (mul_le_mul (hfac 0) (hfac 1) hf1 hA) (hfac 2)
            (Nat.cast_nonneg _) (mul_nonneg hA hA)
      _ = (2*R/g + 2)^3 := by ring
  have hfin : ((J.filter (fun j => ‖y j - x‖ ≤ R)).card : ℝ) ≤ (P.card : ℝ) * c := h3
  calc ((J.filter (fun j => ‖y j - x‖ ≤ R)).card : ℝ) ≤ (P.card : ℝ) * c := hfin
    _ ≤ (2*R/g + 2)^3 * c := mul_le_mul_of_nonneg_right hPcard hc0

/-- Weight comparison: for `ε, r > 0`, `(1 + r/ε)^{-3} ≤ (ε/r)^3`. -/
lemma weight_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ((1 + r/ε)⁻¹)^3 ≤ (ε/r)^3 := by
  apply pow_le_pow_left₀ (by positivity)
  rw [show (1 + r/ε)⁻¹ = ε/(ε+r) by field_simp]
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith

/-- Scale facts for the occupation sum, for `N ≥ 2`: `1 ≤ L`, `ε ≤ g`, `ε³ ≤ g⁴`, `N ε³ ≤ 1`. -/
lemma occ_scales (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ logScale N ∧ 0 < groupRadius N ∧ 0 < coreRadius δ N ∧ coreRadius δ N ≤ groupRadius N ∧
      (coreRadius δ N)^3 ≤ (groupRadius N)^4 ∧ (N:ℝ) * (coreRadius δ N)^3 ≤ 1 := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hL1 : 1 ≤ logScale N := by
    unfold logScale
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * N) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsp : spacingD N = (N:ℝ)^(-1/3:ℝ) := rfl
  have hsp_pos : 0 < spacingD N := by rw [hsp]; exact Real.rpow_pos_of_pos hN0 _
  have hg : groupRadius N = logScale N * spacingD N := rfl
  have hgpos : 0 < groupRadius N := by rw [hg]; exact mul_pos (by linarith) hsp_pos
  have hε : coreRadius δ N = (N:ℝ)^(-2/3+δ) := rfl
  have hεpos : 0 < coreRadius δ N := by rw [hε]; exact Real.rpow_pos_of_pos hN0 _
  have hεle : coreRadius δ N ≤ spacingD N := by
    rw [hε, hsp]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hεg : coreRadius δ N ≤ groupRadius N := by
    have : spacingD N ≤ groupRadius N := by rw [hg]; nlinarith
    linarith
  have hε3 : (coreRadius δ N)^3 = (N:ℝ)^(-2+3*δ) := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
    ring
  have hsp4 : (spacingD N)^4 = (N:ℝ)^(-4/3:ℝ) := by
    rw [hsp, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hE2 : (coreRadius δ N)^3 ≤ (groupRadius N)^4 := by
    have h1 : (N:ℝ)^(-2+3*δ) ≤ (N:ℝ)^(-4/3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : (spacingD N)^4 ≤ (groupRadius N)^4 := by
      apply pow_le_pow_left₀ hsp_pos.le
      rw [hg]; nlinarith
    rw [hε3]
    linarith [hsp4]
  have hE3 : (N:ℝ) * (coreRadius δ N)^3 ≤ 1 := by
    have e : (N:ℝ)^((1:ℝ) + (-2+3*δ)) = (N:ℝ) * (N:ℝ)^(-2+3*δ) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [hε3, ← e]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  exact ⟨hL1, hgpos, hεpos, hεg, hE2, hE3⟩


/-- Number of unit shells: `1/g ≤ 2^M` and `M ≤ 3L` for some natural `M`, for `N ≥ 2`. -/
lemma shell_scales {N : ℕ} (hN : 2 ≤ N) :
    ∃ M : ℕ, 1 / groupRadius N ≤ (2:ℝ)^M ∧ (M:ℝ) ≤ 3 * logScale N := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hL1 : 1 ≤ logScale N := by
    unfold logScale
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * N) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsp_pos : 0 < spacingD N := Real.rpow_pos_of_pos hN0 _
  have hg : groupRadius N = logScale N * spacingD N := rfl
  have hgpos : 0 < groupRadius N := by rw [hg]; exact mul_pos (by linarith) hsp_pos
  have hspg : spacingD N ≤ groupRadius N := by
    rw [hg]; exact le_mul_of_one_le_left hsp_pos.le hL1
  have hsN : (1:ℝ) ≤ spacingD N * N := by
    have e : spacingD N * (N:ℝ) = (N:ℝ)^(2/3:ℝ) := by
      show (N:ℝ)^(-1/3:ℝ) * (N:ℝ) = _
      rw [show (2/3:ℝ) = -1/3 + 1 by norm_num, Real.rpow_add hN0, Real.rpow_one]
    rw [e]; exact Real.one_le_rpow hN1 (by norm_num)
  have h1 : 1 / groupRadius N ≤ N := by
    rw [div_le_iff₀ hgpos]
    nlinarith [mul_le_mul_of_nonneg_right hspg hN0.le]
  have hexp : (N:ℝ) ≤ Real.exp (logScale N) := by
    have e : Real.exp (logScale N) = 2 * N := by
      unfold logScale; exact Real.exp_log (by linarith)
    rw [e]; linarith
  have hM3 : ∀ M : ℕ, 2 * logScale N ≤ M → (M:ℝ) ≤ 3 * logScale N → True := fun _ _ _ => trivial
  refine ⟨⌈2 * logScale N⌉₊, ?_, ?_⟩
  · have hMge : 2 * logScale N ≤ (⌈2 * logScale N⌉₊ : ℝ) := Nat.le_ceil _
    have hlog2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hpow : (2:ℝ)^(⌈2 * logScale N⌉₊) = Real.exp ((⌈2 * logScale N⌉₊ : ℕ) * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have hle : logScale N ≤ (⌈2 * logScale N⌉₊ : ℝ) * Real.log 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hMge (by linarith : (0:ℝ) ≤ Real.log 2),
        mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0:ℝ) ≤ 2 * logScale N)]
    calc 1 / groupRadius N ≤ N := h1
      _ ≤ Real.exp (logScale N) := hexp
      _ ≤ Real.exp ((⌈2 * logScale N⌉₊ : ℕ) * Real.log 2) := Real.exp_le_exp.2 hle
      _ = (2:ℝ)^(⌈2 * logScale N⌉₊) := hpow.symm
  · have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * logScale N by linarith)
    linarith

/-- One shell of the occupation sum: the labels at distance `≥ 2g` whose shell index is `k`
contribute at most `512 c (ε/g)^3`. -/
lemma shell_bound {α : Type*} (J : Finset α) (y : α → Pos) (x : Pos) (g ε c : ℝ) (k : ℕ)
    (hg : 0 < g) (hε : 0 < ε) (hεg : ε ≤ g) (hc : 0 ≤ c)
    (hH : ∀ x' : Pos, ((J.filter (fun j => ‖y j - x'‖ ≤ 2*g)).card : ℝ) ≤ c)
    (T : Finset α) (hT : T ⊆ J)
    (hTk : ∀ j ∈ T, 2*g ≤ ‖y j - x‖ ∧ Nat.log 2 ⌊‖y j - x‖/g⌋₊ = k) :
    ∑ j ∈ T, (1 + ‖y j - x‖/ε)⁻¹^3 ≤ 512 * c * (ε/g)^3 := by
  have hPpos : (0:ℝ) < (2:ℝ)^k := by positivity
  have hPg : ∀ j ∈ T, (2:ℝ)^k * g ≤ ‖y j - x‖ := by
    intro j hj
    obtain ⟨h2g, hlog⟩ := hTk j hj
    have h2 : (2:ℝ) ≤ ‖y j - x‖/g := by rw [le_div_iff₀ hg]; linarith
    have hfl : 2 ≤ ⌊‖y j - x‖/g⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hn0 : ⌊‖y j - x‖/g⌋₊ ≠ 0 := by omega
    have hpw := Nat.pow_log_le_self 2 hn0
    rw [hlog] at hpw
    have hpwR : (2:ℝ)^k ≤ (⌊‖y j - x‖/g⌋₊ : ℝ) := by exact_mod_cast hpw
    have hfr : (⌊‖y j - x‖/g⌋₊ : ℝ) ≤ ‖y j - x‖/g := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hg).1 (le_trans hpwR hfr)
  have hcard : ((T.card : ℕ) : ℝ) ≤ 512 * ((2:ℝ)^k)^3 * c := by
    have hsub : T ⊆ J.filter (fun j => ‖y j - x‖ ≤ 2^(k+1) * g) := by
      intro j hj
      obtain ⟨h2g, hlog⟩ := hTk j hj
      rw [Finset.mem_filter]
      refine ⟨hT hj, ?_⟩
      have h2 : (2:ℝ) ≤ ‖y j - x‖/g := by rw [le_div_iff₀ hg]; linarith
      have hfl : 2 ≤ ⌊‖y j - x‖/g⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hn0 : ⌊‖y j - x‖/g⌋₊ ≠ 0 := by omega
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖y j - x‖/g⌋₊
      rw [hlog] at hlt
      have hltR : (⌊‖y j - x‖/g⌋₊ : ℝ) + 1 ≤ (2:ℝ)^(k+1) := by
        have : ⌊‖y j - x‖/g⌋₊ + 1 ≤ 2^(k+1) := hlt
        exact_mod_cast this
      have hr : ‖y j - x‖/g < (2:ℝ)^(k+1) := lt_of_lt_of_le (Nat.lt_floor_add_one _) hltR
      exact (div_lt_iff₀ hg).1 hr |>.le
    have hR0 : (0:ℝ) ≤ 2^(k+1) * g := by positivity
    have hcov := cover_count g (2^(k+1) * g) c hg hR0 J y hH x
    have hfac : 2 * (2^(k+1) * g) / g + 2 = 4 * (2:ℝ)^k + 2 := by
      field_simp; ring
    have hone : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hle8 : 4 * (2:ℝ)^k + 2 ≤ 8 * (2:ℝ)^k := by linarith
    rw [hfac] at hcov
    have hcub : (4 * (2:ℝ)^k + 2)^3 ≤ (8 * (2:ℝ)^k)^3 :=
      pow_le_pow_left₀ (by positivity) hle8 3
    have hcard' : ((T.card : ℕ) : ℝ) ≤ (4 * (2:ℝ)^k + 2)^3 * c :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hcov
    calc ((T.card : ℕ) : ℝ) ≤ (4 * (2:ℝ)^k + 2)^3 * c := hcard'
      _ ≤ (8 * (2:ℝ)^k)^3 * c := mul_le_mul_of_nonneg_right hcub hc
      _ = 512 * ((2:ℝ)^k)^3 * c := by ring
  have hw : ∀ j ∈ T, (1 + ‖y j - x‖/ε)⁻¹^3 ≤ (ε/g)^3 / ((2:ℝ)^k)^3 := by
    intro j hj
    have hr := hPg j hj
    have hpos : 0 < ‖y j - x‖ := lt_of_lt_of_le (mul_pos hPpos hg) hr
    calc (1 + ‖y j - x‖/ε)⁻¹^3 ≤ (ε/‖y j - x‖)^3 := weight_le hε hpos
      _ ≤ (ε/((2:ℝ)^k * g))^3 :=
          pow_le_pow_left₀ (div_nonneg hε.le hpos.le)
            (div_le_div_of_nonneg_left hε.le (mul_pos hPpos hg) hr) 3
      _ = (ε/g)^3 / ((2:ℝ)^k)^3 := by field_simp
  calc ∑ j ∈ T, (1 + ‖y j - x‖/ε)⁻¹^3 ≤ ∑ j ∈ T, (ε/g)^3 / ((2:ℝ)^k)^3 := Finset.sum_le_sum hw
    _ = ((T.card : ℕ) : ℝ) * ((ε/g)^3 / ((2:ℝ)^k)^3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 * ((2:ℝ)^k)^3 * c) * ((ε/g)^3 / ((2:ℝ)^k)^3) :=
        mul_le_mul_of_nonneg_right hcard
          (div_nonneg (pow_nonneg (div_nonneg hε.le hg.le) 3) (by positivity))
    _ = 512 * c * (ε/g)^3 := by field_simp

/-- Core occupation bound for a finite family of labels, in abstract scale parameters. -/
lemma occupation_core {α : Type*} (J : Finset α) (y : α → Pos) (x : Pos)
    (g ε c Nr L : ℝ) (M : ℕ)
    (hg : 0 < g) (hε : 0 < ε) (hεg : ε ≤ g) (hc : 0 ≤ c) (hL : 1 ≤ L)
    (hM1 : 1 / g ≤ (2:ℝ)^M) (hM2 : (M:ℝ) ≤ 3 * L)
    (hNε : Nr * ε^3 ≤ 1) (hJN : (J.card:ℝ) ≤ Nr)
    (hH : ∀ x' : Pos, ((J.filter (fun j => ‖y j - x'‖ ≤ 2*g)).card : ℝ) ≤ c) :
    ∑ j ∈ J, (1 + ‖y j - x‖/ε)⁻¹^3 ≤ c + 1 + 1536 * L * c := by
  have hwnn : ∀ j, 0 ≤ 1 + ‖y j - x‖/ε := fun j => by
    have := div_nonneg (norm_nonneg (y j - x)) hε.le; linarith
  have hsplit : ∑ j ∈ J, (1 + ‖y j - x‖/ε)⁻¹^3 =
      ∑ j ∈ J.filter (fun j => ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3 +
      ∑ j ∈ J.filter (fun j => ¬ ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit2 : ∑ j ∈ J.filter (fun j => ¬ ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3 =
      ∑ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => 1 ≤ ‖y j - x‖),
        (1 + ‖y j - x‖/ε)⁻¹^3 +
      ∑ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => ¬ 1 ≤ ‖y j - x‖),
        (1 + ‖y j - x‖/ε)⁻¹^3 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- near part: at most `c` labels, each weight at most one
  have hA : ∑ j ∈ J.filter (fun j => ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3 ≤ c := by
    have hw1 : ∀ j ∈ J.filter (fun j => ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3 ≤ 1 := by
      intro j _
      exact pow_le_one₀ (inv_nonneg.2 (hwnn j))
        (inv_le_one_of_one_le₀ (by linarith [div_nonneg (norm_nonneg (y j - x)) hε.le]))
    have hcardA : ((J.filter (fun j => ‖y j - x‖ < 2*g)).card : ℝ) ≤ c :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card (fun j hj => by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.le⟩))) (hH x)
    calc ∑ j ∈ J.filter (fun j => ‖y j - x‖ < 2*g), (1 + ‖y j - x‖/ε)⁻¹^3
        ≤ ∑ j ∈ J.filter (fun j => ‖y j - x‖ < 2*g), (1:ℝ) := Finset.sum_le_sum hw1
      _ = ((J.filter (fun j => ‖y j - x‖ < 2*g)).card : ℝ) := by simp
      _ ≤ c := hcardA
  -- far part: labels at distance at least one, at most `N ε^3` in total
  have hB1 : ∑ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => 1 ≤ ‖y j - x‖),
      (1 + ‖y j - x‖/ε)⁻¹^3 ≤ 1 := by
    have hw : ∀ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => 1 ≤ ‖y j - x‖),
        (1 + ‖y j - x‖/ε)⁻¹^3 ≤ ε^3 := by
      intro j hj
      have h1 : 1 ≤ ‖y j - x‖ := (Finset.mem_filter.1 hj).2
      have hr : 0 < ‖y j - x‖ := by linarith
      calc (1 + ‖y j - x‖/ε)⁻¹^3 ≤ (ε/‖y j - x‖)^3 := weight_le hε hr
        _ ≤ ε^3 := pow_le_pow_left₀ (div_nonneg hε.le hr.le) (div_le_self hε.le h1) 3
    have hcardB : ((((J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter
        (fun j => 1 ≤ ‖y j - x‖)).card : ℕ) : ℝ) ≤ Nr :=
      le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))) hJN
    calc ∑ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => 1 ≤ ‖y j - x‖),
          (1 + ‖y j - x‖/ε)⁻¹^3
        ≤ ∑ j ∈ (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => 1 ≤ ‖y j - x‖),
            ε^3 := Finset.sum_le_sum hw
      _ = (((J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter
            (fun j => 1 ≤ ‖y j - x‖)).card : ℝ) * ε^3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nr * ε^3 := mul_le_mul_of_nonneg_right hcardB (pow_nonneg hε.le 3)
      _ ≤ 1 := hNε
  -- intermediate labels: distance in `[2g, 1)`, split into `M` shells
  set B2 := (J.filter (fun j => ¬ ‖y j - x‖ < 2*g)).filter (fun j => ¬ 1 ≤ ‖y j - x‖) with hB2def
  have hBJ : ∀ j ∈ B2, j ∈ J := fun j hj => (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1
  have hge : ∀ j ∈ B2, 2*g ≤ ‖y j - x‖ := fun j hj =>
    not_lt.1 ((Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2)
  have hr1 : ∀ j ∈ B2, ‖y j - x‖ < 1 := fun j hj => not_le.1 ((Finset.mem_filter.1 hj).2)
  have hmaps : ∀ j ∈ B2, Nat.log 2 ⌊‖y j - x‖/g⌋₊ ∈ Finset.range M := by
    intro j hj
    have h2 : (2:ℝ) ≤ ‖y j - x‖/g := by rw [le_div_iff₀ hg]; linarith [hge j hj]
    have hfl : 2 ≤ ⌊‖y j - x‖/g⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hn0 : ⌊‖y j - x‖/g⌋₊ ≠ 0 := by omega
    have hlt : (⌊‖y j - x‖/g⌋₊ : ℝ) < (2:ℝ)^M :=
      lt_of_le_of_lt (Nat.floor_le (div_nonneg (norm_nonneg _) hg.le))
        (lt_of_lt_of_le (div_lt_div_of_pos_right (hr1 j hj) hg) hM1)
    have hlt' : ⌊‖y j - x‖/g⌋₊ < 2^M := by exact_mod_cast hlt
    exact Finset.mem_range.2 (Nat.log_lt_of_lt_pow hn0 hlt')
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := fun j => Nat.log 2 ⌊‖y j - x‖/g⌋₊) hmaps (fun j => (1 + ‖y j - x‖/ε)⁻¹^3)
  have hE : (ε/g)^3 ≤ 1 := pow_le_one₀ (div_nonneg hε.le hg.le) (div_le_one_of_le₀ hεg hg.le)
  have hK0 : 0 ≤ 512 * c * (ε/g)^3 :=
    mul_nonneg (mul_nonneg (by norm_num) hc) (pow_nonneg (div_nonneg hε.le hg.le) 3)
  have hKle : 512 * c * (ε/g)^3 ≤ 512 * c := by
    have := mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 512 * c by linarith)
    linarith
  have hB2 : ∑ j ∈ B2, (1 + ‖y j - x‖/ε)⁻¹^3 ≤ 1536 * L * c := by
    calc ∑ j ∈ B2, (1 + ‖y j - x‖/ε)⁻¹^3
        = ∑ k ∈ Finset.range M, ∑ j ∈ B2.filter (fun j => Nat.log 2 ⌊‖y j - x‖/g⌋₊ = k),
            (1 + ‖y j - x‖/ε)⁻¹^3 := hfib.symm
      _ ≤ ∑ k ∈ Finset.range M, 512 * c * (ε/g)^3 :=
          Finset.sum_le_sum (fun k _ => shell_bound J y x g ε c k hg hε hεg hc hH _
            (fun j hj => hBJ j (Finset.mem_filter.1 hj).1)
            (fun j hj => ⟨hge j (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩))
      _ = (M:ℝ) * (512 * c * (ε/g)^3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 3 * L * (512 * c * (ε/g)^3) := mul_le_mul_of_nonneg_right hM2 hK0
      _ ≤ 3 * L * (512 * c) := mul_le_mul_of_nonneg_left hKle (by linarith)
      _ = 1536 * L * c := by ring
  rw [hsplit, hsplit2]
  linarith [hA, hB1, hB2]

/-- (RG3) Occupation from ball counts: with the ball-count hypothesis (`Cb L^3` labels in every
`2 gR`-ball), the far occupation sum over `J` is at most `C L^4`. -/
theorem occupation_from_ball_counts (δ Cb : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (J : Finset (Fin N)) (y : Fin N → Pos),
      (∀ x : Pos, ((J.filter (fun j => ‖y j-x‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
      ∀ x : Pos, (∑ j ∈ J, (1+‖x-y j‖/coreRadius δ N)⁻¹^3) ≤ C*(logScale N)^4 := by
  refine ⟨1537 * (|Cb| + 1), by positivity, 2, ?_⟩
  intro N hN J y hH x
  obtain ⟨hL1, hgpos, hεpos, hεg, -, hE3⟩ := occ_scales δ hδ hδ' hN
  obtain ⟨M, hM1, hM2⟩ := shell_scales hN
  have hJN : (J.card:ℝ) ≤ N := by
    have := Finset.card_le_univ J
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hsum : ∑ j ∈ J, (1 + ‖x - y j‖/coreRadius δ N)⁻¹^3
      = ∑ j ∈ J, (1 + ‖y j - x‖/coreRadius δ N)⁻¹^3 :=
    Finset.sum_congr rfl (fun j _ => by rw [norm_sub_rev])
  rw [hsum]
  have hc : 0 ≤ Cb * logScale N ^ 3 := le_trans (Nat.cast_nonneg _) (hH x)
  have hCb : 0 ≤ Cb := by
    by_contra hneg
    push Not at hneg
    have : Cb * logScale N ^ 3 < 0 := mul_neg_of_neg_of_pos hneg (pow_pos (by linarith) 3)
    linarith
  have hcore := occupation_core J y x (groupRadius N) (coreRadius δ N) (Cb * logScale N ^ 3)
    (N:ℝ) (logScale N) M hgpos hεpos hεg hc hL1 hM1 hM2 hE3 hJN hH
  have hL4 : logScale N ^ 3 ≤ logScale N ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL41 : 1 ≤ logScale N ^ 4 := one_le_pow₀ hL1
  have hcb4 : Cb * logScale N ^ 3 ≤ Cb * logScale N ^ 4 := mul_le_mul_of_nonneg_left hL4 hCb
  have hAbs : Cb * logScale N ^ 4 ≤ (|Cb| + 1) * logScale N ^ 4 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cb]) (by linarith)
  have e1 : 1536 * logScale N * (Cb * logScale N ^ 3) = 1536 * (Cb * logScale N ^ 4) := by ring
  have e3 : 1537 * (|Cb| + 1) * logScale N ^ 4 = 1537 * (|Cb| * logScale N ^ 4) + 1537 * logScale N ^ 4 := by ring
  have hAbs2 : Cb * logScale N ^ 4 ≤ |Cb| * logScale N ^ 4 :=
    mul_le_mul_of_nonneg_right (le_abs_self Cb) (by linarith)
  rw [e1] at hcore
  rw [e3]
  linarith [hcore, hcb4, hAbs2, hL41]

end RepulsiveChaos
