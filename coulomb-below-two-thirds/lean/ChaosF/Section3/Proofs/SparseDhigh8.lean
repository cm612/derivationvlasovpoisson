module

public import ChaosF.Section3.Proofs.SparseDhigh7
public import ChaosF.Section3.Proofs.SparseDlow4
public import ChaosF.Section3.Proofs.SparseDlow5

/-! # Part F, Section 3: the high part, eighth part (the box: mark bounds at the cover times)

The hypotheses `hM1`, `hM2` of `sh7_cover` are verified with `M = N^{M₀}` for `M₀ ≥ M₁`: the positions and
velocities are polynomially bounded (`Given.poly`), `P.H` and `P.HV` are polynomially bounded below, and
`R₀ ≤ N^{4m} R₁`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- A mark with a general offset `a`, where `0 ≤ t - a ≤ H' ≤ 1`: the norm is at most `2X/H'`. -/
lemma sh8_mark_gen (H' a t X : ℝ) (hH : 0 < H') (hH1 : H' ≤ 1) (hX : 0 ≤ X) (hs0 : 0 ≤ t - a)
    (hs1 : t - a ≤ H') (z : Phase) (hz : ‖z‖ ≤ X) : ‖mark H' a t z‖ ≤ 2 * X / H' := by
  have h1 : ‖z.1‖ ≤ X := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ X := (norm_snd_le z).trans hz
  have hs : t - a ≤ 1 := hs1.trans hH1
  have hinv : 0 < H'⁻¹ := inv_pos.2 hH
  have hsX : (t - a) * ‖z.2‖ ≤ X := by
    have := mul_le_mul hs h2 (norm_nonneg _) zero_le_one
    linarith
  unfold mark
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg hinv.le]
    have hb : ‖z.1 - (t - a) • z.2‖ ≤ 2 * X := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hs0]
      linarith
    calc H'⁻¹ * ‖z.1 - (t - a) • z.2‖ ≤ H'⁻¹ * (2 * X) := mul_le_mul_of_nonneg_left hb hinv.le
      _ = 2 * X / H' := by ring
  · show ‖z.2‖ ≤ 2 * X / H'
    rw [le_div_iff₀ hH]
    nlinarith

/-- Power bounds of the parameters, with `X = N^m`. -/
lemma sh8_pow_facts (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    ((N : ℝ) ^ m)⁻¹ ≤ P.p ∧ P.p ≤ (N : ℝ) ^ m ∧ ((N : ℝ) ^ m)⁻¹ ≤ P.k ∧ P.k ≤ (N : ℝ) ^ m ∧
    ((N : ℝ) ^ m)⁻¹ ≤ P.H ∧ P.H ≤ (N : ℝ) ^ m ∧ ((N : ℝ) ^ m)⁻¹ ≤ P.Wr ∧ P.Wr ≤ (N : ℝ) ^ m ∧
    ((N : ℝ) ^ m)⁻¹ ≤ P.W ∧ P.W ≤ (N : ℝ) ^ m := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have key : ∀ x ∈ ({P.p, P.k, P.ε, P.H, P.Wr, P.W} : Set ℝ), ((N : ℝ) ^ m)⁻¹ ≤ x ∧ x ≤ (N : ℝ) ^ m := by
    intro x hx
    obtain ⟨h1, h2⟩ := hA.poly x hx
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast] at h1
    rw [Real.rpow_natCast] at h2
    exact ⟨h1, h2⟩
  obtain ⟨a1, a2⟩ := key P.p (by simp)
  obtain ⟨b1, b2⟩ := key P.k (by simp)
  obtain ⟨d1, d2⟩ := key P.H (by simp)
  obtain ⟨e1, e2⟩ := key P.Wr (by simp)
  obtain ⟨f1, f2⟩ := key P.W (by simp)
  exact ⟨a1, a2, b1, b2, d1, d2, e1, e2, f1, f2⟩

/-- `R₀ = k W²/(N^ν p W_r)` and `R₀ ≤ N^{4m} R₁`. -/
lemma sh8_R0_le (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) : P.R0 N ≤ (N : ℝ) ^ (4 * m) * P.R1 N := by
  obtain ⟨hp1, hp2, -, hk2, -, -, hWr1, hWr2, -, hW2⟩ := sh8_pow_facts P N hN hA
  obtain ⟨hp, hk, -, hH, hWr, hW⟩ := hA.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs1 : 1 ≤ (N : ℝ) ^ P.ν := Real.one_le_rpow hN1 hν
  have hsq : Real.sqrt P.p ^ 2 = P.p := Real.sq_sqrt hp.le
  have hR0 : P.R0 N = P.k * P.W ^ 2 / ((N : ℝ) ^ P.ν * P.p * P.Wr) := by
    unfold Params.R0 Params.sup
    rw [div_pow, mul_pow, hsq, Real.rpow_neg hN0.le]
    have h1 : ((N : ℝ) ^ P.ν) ≠ 0 := by positivity
    field_simp
  have hR1 : P.R1 N = (N : ℝ) ^ P.ν * P.W := rfl
  rw [hR0, hR1, div_le_iff₀ (by positivity)]
  have hA0 : (0 : ℝ) < (N : ℝ) ^ m := by positivity
  have hpW : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ ≤ P.p * P.Wr := mul_le_mul hp1 hWr1 (by positivity) hp.le
  have hkW : P.k * P.W ^ 2 ≤ (N : ℝ) ^ m * (N : ℝ) ^ m * P.W := by
    have hw2 : P.W ^ 2 ≤ (N : ℝ) ^ m * P.W := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hW2 hW.le
    calc P.k * P.W ^ 2 ≤ (N : ℝ) ^ m * P.W ^ 2 := mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ ≤ (N : ℝ) ^ m * ((N : ℝ) ^ m * P.W) := mul_le_mul_of_nonneg_left hw2 hA0.le
      _ = (N : ℝ) ^ m * (N : ℝ) ^ m * P.W := by ring
  have hT : (N : ℝ) ^ (4 * m) = (N : ℝ) ^ m * (N : ℝ) ^ m * (N : ℝ) ^ m * (N : ℝ) ^ m := by
    rw [show 4 * m = m + m + m + m by ring, pow_add, pow_add, pow_add]
  have hAA : ((N : ℝ) ^ m) * ((N : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hA0.ne'
  have hs2 : 1 ≤ (N : ℝ) ^ P.ν * (N : ℝ) ^ P.ν := one_le_mul_of_one_le_of_one_le hs1 hs1
  have hQ : (N : ℝ) ^ m * (N : ℝ) ^ m * P.W ≤
      (N : ℝ) ^ (4 * m) * ((N : ℝ) ^ P.ν * P.W) * ((N : ℝ) ^ P.ν * P.p * P.Wr) := by
    have hX : (N : ℝ) ^ (4 * m) * P.W * (P.p * P.Wr) ≥ (N : ℝ) ^ m * (N : ℝ) ^ m * P.W := by
      have hm : (N : ℝ) ^ (4 * m) * ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ = (N : ℝ) ^ m * (N : ℝ) ^ m := by
        rw [hT]
        field_simp
      have := mul_le_mul_of_nonneg_left hpW (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (4 * m) * P.W)
      nlinarith
    have hfin : (N : ℝ) ^ (4 * m) * ((N : ℝ) ^ P.ν * P.W) * ((N : ℝ) ^ P.ν * P.p * P.Wr) =
        (N : ℝ) ^ (4 * m) * P.W * (P.p * P.Wr) * ((N : ℝ) ^ P.ν * (N : ℝ) ^ P.ν) := by ring
    rw [hfin]
    have hpos : 0 ≤ (N : ℝ) ^ (4 * m) * P.W * (P.p * P.Wr) := by positivity
    nlinarith
  linarith

/-- The HV lower bound: for `0 < V ≤ 2 R₀`, `H_V ≥ N^{-(5m+1)}`. -/
lemma sh8_HV_lower (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m)
    (hν : 0 ≤ P.ν) (V : ℝ) (hV : 0 < V) (hV2 : V ≤ 2 * P.R0 N) :
    (((N : ℝ) ^ (5 * m + 1))⁻¹) ≤ P.HV N V := by
  obtain ⟨-, -, -, -, hH1, -, -, -, -, -⟩ := sh8_pow_facts P N hN hA
  obtain ⟨-, -, -, hH0, hWr, hW⟩ := hA.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR1 : 0 < P.R1 N := sn_R1_pos P N hN hW
  have hR0le := sh8_R0_le P N hN hA hν
  have hR0pos : 0 < P.R0 N := sn_R0_pos P N hN hA.pos.1 (by linarith [hA.pos.2.1]) hW hWr
  have hA0 : (0 : ℝ) < (N : ℝ) ^ m := by positivity
  have hstep : ((N : ℝ) ^ (4 * m + 1))⁻¹ ≤ P.R1 N / V := by
    have h1 : P.R1 N / (2 * P.R0 N) ≤ P.R1 N / V := div_le_div_of_nonneg_left hR1.le hV hV2
    have h2 : ((N : ℝ) ^ (4 * m + 1))⁻¹ ≤ P.R1 N / (2 * P.R0 N) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : (N : ℝ) ^ (4 * m + 1) = (N : ℝ) ^ (4 * m) * (N : ℝ) := by rw [pow_succ]
      calc ((N : ℝ) ^ (4 * m + 1))⁻¹ * (2 * P.R0 N)
          ≤ ((N : ℝ) ^ (4 * m + 1))⁻¹ * (2 * ((N : ℝ) ^ (4 * m) * P.R1 N)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 / (N : ℝ)) * P.R1 N := by rw [hpow]; field_simp
        _ ≤ P.R1 N := mul_le_of_le_one_left hR1.le (by rw [div_le_one (by positivity)]; linarith)
    linarith
  have hmin : ((N : ℝ) ^ (4 * m + 1))⁻¹ ≤ min 1 (P.R1 N / V) := by
    refine le_min ?_ hstep
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by linarith)
  have hHV : P.HV N V = P.H * min 1 (P.R1 N / V) := rfl
  rw [hHV]
  have hmin0 : (0 : ℝ) ≤ ((N : ℝ) ^ (4 * m + 1))⁻¹ := by positivity
  calc (((N : ℝ) ^ (5 * m + 1))⁻¹) = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ (4 * m + 1))⁻¹ := by
        rw [← mul_inv, ← pow_add]
        congr 1
        ring
    _ ≤ P.H * min 1 (P.R1 N / V) := mul_le_mul hH1 hmin hmin0 hH0.le

/-- **The box**: for `M₀ ≥ M₁` the hypotheses `hM1`, `hM2` of `sh7_cover` hold with `M = N^{M₀}`. -/
theorem sh8_box (ζ : ℝ → ℝ) (ν c C₁ C₀ : ℝ) (m : ℕ) (hν : 0 ≤ ν) (hc : 0 ≤ c) :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m → ∀ t ∈ Icc (0 : ℝ) tf,
      (∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.Rmax N ≤ (N : ℝ) ^ M₀) ∧
      (∀ e ∈ A, ∀ V : ℝ, 0 < V → V ≤ 2 * P.R0 N →
        ‖mark (P.HV N V) (((⌊t / P.HV N V⌋₊ : ℕ) : ℝ) * P.HV N V) t (γ t e)‖ + V ≤ (N : ℝ) ^ M₀) := by
  refine ⟨6 * m + ⌈ν⌉₊ + 4, fun M₀ hM₀ => ⟨⌈3 * C₁⌉₊ + 4, fun N hN hN4 P hP hA tf htf A entry γ f hG t ht => ?_⟩⟩
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hbig : 3 * C₁ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 * C₁⌉₊ ≤ N))
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hH1 := hA.H_one
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν
  have hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := sd_Rmax_le P hc hN2 hA hbig
  have hR0 := sh8_R0_le P N hN2 hA hPν
  have hR1 : P.R1 N = (N : ℝ) ^ P.ν * P.W := rfl
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  obtain ⟨-, -, -, -, hHl, -, -, hWr2, -, hW2⟩ := sh8_pow_facts P N hN2 hA
  have hX0 : (0 : ℝ) < (N : ℝ) ^ m := by positivity
  have hνN : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (⌈ν⌉₊) := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1
      (show P.ν ≤ ((⌈ν⌉₊ : ℕ) : ℝ) by rw [hP]; exact Nat.le_ceil ν)
    rwa [Real.rpow_natCast] at h
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ tf := ht.2
  have htH : t ≤ 2 := by linarith [htf.2, hH1, ht.2]
  have hz : ∀ e ∈ A, ‖γ t e‖ ≤ (N : ℝ) ^ m := fun e he => by
    have h := hG.poly e he t ht
    rwa [Real.rpow_natCast] at h
  have hXH : 1 ≤ (N : ℝ) ^ m * P.H := by
    have := mul_le_mul_of_nonneg_left hHl hX0.le
    rwa [mul_inv_cancel₀ hX0.ne'] at this
  have hXX : (N : ℝ) ^ m * (N : ℝ) ^ m ≤ (N : ℝ) ^ (3 * m + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hN1 (by omega)
  have hB : (N : ℝ) ^ (3 * m + 2) * 5 ≤ (N : ℝ) ^ (3 * m + 4) := by
    have e5 : (N : ℝ) ^ (3 * m + 4) = (N : ℝ) ^ (3 * m + 2) * (N : ℝ) ^ 2 := by
      rw [← pow_add]
    rw [e5]
    have hp2 : (0 : ℝ) < (N : ℝ) ^ (3 * m + 2) := by positivity
    have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hN16 : (16 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hN4' 2
      norm_num at this ⊢
      linarith
    nlinarith
  have hMle : (N : ℝ) ^ (3 * m + 4) ≤ (N : ℝ) ^ M₀ :=
    pow_le_pow_right₀ hN1 (by omega)
  have hM1 : ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.Rmax N ≤ (N : ℝ) ^ M₀ := by
    intro e he
    have h1 : ‖mark P.H 0 t (γ t e)‖ ≤ 3 * (N : ℝ) ^ m / P.H :=
      sd_mark_norm P.H t ((N : ℝ) ^ m) hH hH1 hX0.le ht0 htH (γ t e) (hz e he)
    have h2 : 3 * (N : ℝ) ^ m / P.H ≤ 3 * ((N : ℝ) ^ m * (N : ℝ) ^ m) := by
      rw [div_le_iff₀ hH]
      nlinarith
    have h3 : 2 * P.Rmax N ≤ 2 * (N : ℝ) ^ (3 * m + 2) := by
      have : (N : ℝ) ^ (2 * (m + 1)) * P.Wr ≤ (N : ℝ) ^ (3 * m + 2) := by
        have e2 : (N : ℝ) ^ (3 * m + 2) = (N : ℝ) ^ (2 * (m + 1)) * (N : ℝ) ^ m := by
          rw [← pow_add]; congr 1; ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left hWr2 (by positivity)
      linarith
    nlinarith
  refine ⟨hM1, ?_⟩
  intro e he V hV hV2
  have hHVlow := sh8_HV_lower P N hN2 hA hPν V hV hV2
  have hHVpos : 0 < P.HV N V := lt_of_lt_of_le (by positivity) hHVlow
  have hHV1 : P.HV N V ≤ 1 := by
    have hm : min 1 (P.R1 N / V) ≤ 1 := min_le_left _ _
    have hm0 : 0 ≤ min 1 (P.R1 N / V) := le_min zero_le_one (div_nonneg hR1pos.le hV.le)
    have hHV : P.HV N V = P.H * min 1 (P.R1 N / V) := rfl
    rw [hHV]
    nlinarith
  have hfl : (⌊t / P.HV N V⌋₊ : ℝ) ≤ t / P.HV N V := Nat.floor_le (div_nonneg ht0 hHVpos.le)
  have hs0 : 0 ≤ t - ((⌊t / P.HV N V⌋₊ : ℝ) * P.HV N V) := by
    have := mul_le_mul_of_nonneg_right hfl hHVpos.le
    rw [div_mul_cancel₀ _ hHVpos.ne'] at this
    linarith
  have hs1 : t - ((⌊t / P.HV N V⌋₊ : ℝ) * P.HV N V) ≤ P.HV N V := by
    have hlt : t / P.HV N V < (⌊t / P.HV N V⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have := mul_lt_mul_of_pos_right hlt hHVpos
    rw [div_mul_cancel₀ _ hHVpos.ne'] at this
    have e3 : ((⌊t / P.HV N V⌋₊ : ℝ) + 1) * P.HV N V = (⌊t / P.HV N V⌋₊ : ℝ) * P.HV N V + P.HV N V := by ring
    linarith
  have hb := sh8_mark_gen (P.HV N V) _ t ((N : ℝ) ^ m) hHVpos hHV1 hX0.le hs0 hs1 (γ t e) (hz e he)
  have hinvb : 2 * (N : ℝ) ^ m / P.HV N V ≤ 2 * (N : ℝ) ^ m * (N : ℝ) ^ (5 * m + 1) := by
    rw [div_le_iff₀ hHVpos]
    have h1 : 1 ≤ (N : ℝ) ^ (5 * m + 1) * P.HV N V := by
      have := mul_le_mul_of_nonneg_left hHVlow (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (5 * m + 1))
      rwa [mul_inv_cancel₀ (by positivity)] at this
    nlinarith
  have hR0b : P.R0 N ≤ (N : ℝ) ^ (5 * m + ⌈ν⌉₊) := by
    calc P.R0 N ≤ (N : ℝ) ^ (4 * m) * P.R1 N := hR0
      _ = (N : ℝ) ^ (4 * m) * ((N : ℝ) ^ P.ν * P.W) := by rw [hR1]
      _ ≤ (N : ℝ) ^ (4 * m) * ((N : ℝ) ^ (⌈ν⌉₊) * (N : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hνN hW2 hW.le (by positivity)) (by positivity)
      _ = (N : ℝ) ^ (5 * m + ⌈ν⌉₊) := by ring
  have hK1 : (N : ℝ) ^ (6 * m + 1) ≤ (N : ℝ) ^ (6 * m + ⌈ν⌉₊ + 1) :=
    pow_le_pow_right₀ hN1 (by omega)
  have hK2 : (N : ℝ) ^ (5 * m + ⌈ν⌉₊) ≤ (N : ℝ) ^ (6 * m + ⌈ν⌉₊ + 1) :=
    pow_le_pow_right₀ hN1 (by omega)
  have hK3 : (N : ℝ) ^ (6 * m + ⌈ν⌉₊ + 1) * 4 ≤ (N : ℝ) ^ M₀ := by
    have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have e4 : (N : ℝ) ^ (6 * m + ⌈ν⌉₊ + 1) * 4 ≤ (N : ℝ) ^ (6 * m + ⌈ν⌉₊ + 1 + 1) := by
      rw [pow_succ (N : ℝ) (6 * m + ⌈ν⌉₊ + 1)]
      exact mul_le_mul_of_nonneg_left hN4' (by positivity)
    exact e4.trans (pow_le_pow_right₀ hN1 (by omega))
  have hX5 : 2 * (N : ℝ) ^ m * (N : ℝ) ^ (5 * m + 1) = 2 * (N : ℝ) ^ (6 * m + 1) := by ring
  linarith

/-- Each family integrand `shFam` at fixed `(V, q)` is interval integrable on `[0, t_f]`. -/
lemma sh8_fam_int (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (N : ℕ) {A : Finset (Fin N)} (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {tf : ℝ} (h0 : 0 ≤ tf) (hε : 0 < P.ε)
    (hsys : IsSystem ζ P.ε A 0 tf γ f) (V : ℝ) (q : Phase) :
    IntervalIntegrable (fun t => shFam ζ P A entry γ tf t V q) volume 0 tf := by
  unfold shFam
  split_ifs with h1
  · exact sh_ite_ii2 h0 ((shPhi_int ζ hζ.smooth.continuousOn hε hsys P.H 0 V q h0).const_mul
      (2 / (V * P.Wr)))
  · have hterm : ∀ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1),
        IntervalIntegrable (fun t => if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
          2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) volume 0 tf :=
      fun n _ => sh_ite_ii2 h0 ((shPhi_int ζ hζ.smooth.continuousOn hε hsys (P.HV N V)
        ((n : ℝ) * P.HV N V) V q h0).const_mul (2 / (V * P.Wr)))
    have := IntervalIntegrable.sum _ hterm
    convert this using 1
    funext t
    simp only [Finset.sum_apply]

end ChaosF.Proofs
