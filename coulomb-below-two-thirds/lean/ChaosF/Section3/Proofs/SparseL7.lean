module

public import ChaosF.Section3.Proofs.SparseL6

/-! # Part F, Section 3: the sum over the dyadic sizes, and `sk_L` -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- **`sk_L`**: the first family `calL` is at most `C L^{m'} N^{-ν} (k + calZ(L^{12} R))`. -/
theorem sk_L (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        calL ζ P A entry γ f tf M₀ R ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  refine ⟨2 * m + ⌈ν⌉₊ + 3, fun M₀ hM₀ => ?_⟩
  obtain ⟨K, hK, e, N₀s, hsize⟩ := sk_size ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA M₀ hM₀
  have hQ : 0 < 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := by
    have h1 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3' : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 := div_nonneg (by linarith) h1.le
    linarith
  refine ⟨(2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * K, mul_pos hQ hK, e + 1,
    N₀s + ⌈3 * C₁⌉₊ + 5, fun N hN hN4 P hP hA tf htf A entry γ f hG R hR hL => ?_⟩
  have hN5 : 5 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNNs : N₀s ≤ N := by omega
  have hN3C : ⌈3 * C₁⌉₊ ≤ N := by omega
  have hbig : 3 * C₁ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN3C)
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hk : 0 < P.k := by linarith
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hLpos : 0 < logScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0 : 0 ≤ tf := htf.1
  have hR0 : 0 ≤ R := le_trans hWr.le hR
  have hRR1 : R ≤ P.R1 N := by
    have : R ≤ logScale N ^ 15 * R := le_mul_of_one_le_left hR0 (one_le_pow₀ hL1)
    linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hR1R0 : P.R1 N ≤ P.R0 N := sk_R1_le_R0 P hN2 hc.le hPν hA
  have hR0pos : 0 < P.R0 N := sn_R0_pos P N hN2 hp hk hW hWr
  have hRmaxpos : 0 < P.Rmax N := mul_pos (sn_pow_pos hN2 _) hR0pos
  have hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := sd_Rmax_le P hc.le hN2 hA hbig
  have hcard : ((ss_sizes P N R).card : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N :=
    ss_card P N hN2 R (m + 1) hWr hRmaxpos hRm
  have hRmaxR1 : P.R1 N ≤ P.Rmax N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ P.ν := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hPν
    rw [show P.Rmax N = (N : ℝ) ^ P.ν * P.R0 N from rfl]
    exact le_trans hR1R0 (le_mul_of_one_le_left hR0pos.le h1)
  have hWV : ∀ V : ℝ, P.IsSize N V → P.Wr ≤ V := by
    intro V hV
    obtain ⟨l, hlV, -⟩ := hV
    rw [hlV]
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hY0 : 0 ≤ P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    add_nonneg hk.le (calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0)
  have hDn : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hN0.le _
  have hb : 0 ≤ K * logScale N ^ e * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK.le (pow_nonneg hLpos.le _)) hDn) hY0
  have hterm : ∀ V ∈ ss_sizes P N R,
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
        K * logScale N ^ e * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    intro V hV
    obtain ⟨hVs, hVR⟩ := (ss_mem P N R V hWr).1 hV
    have hL3V : logScale N ^ 3 * V ≤ P.R1 N := by
      have d1 : logScale N ^ 3 * V ≤ logScale N ^ 3 * R :=
        mul_le_mul_of_nonneg_left hVR (pow_nonneg hLpos.le 3)
      have d2 : logScale N ^ 3 * R ≤ logScale N ^ 15 * R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hR0
      linarith
    have h1 : P.Wr ≤ logScale N ^ 3 * V :=
      le_trans (hWV V hVs) (le_mul_of_one_le_left (le_trans hWr.le (hWV V hVs)) (one_le_pow₀ hL1))
    obtain ⟨V', hV'Is, hV'1, hV'2⟩ := sp_size_exists P N hWr h1 (le_trans hL3V hRmaxR1)
    exact hsize N hNNs hN4 P hP hA tf htf A entry γ f hG R hR hL V hVs hVR V' hV'Is hV'1 hV'2
  calc calL ζ P A entry γ f tf M₀ R
      = ∑ V ∈ ss_sizes P N R, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
          budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) := rfl
    _ ≤ ∑ V ∈ ss_sizes P N R, K * logScale N ^ e * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
        Finset.sum_le_sum fun V hV => hterm V hV
    _ = ((ss_sizes P N R).card : ℝ) * (K * logScale N ^ e * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N) * (K * logScale N ^ e * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
        mul_le_mul_of_nonneg_right hcard hb
    _ = (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * K * logScale N ^ (e + 1) * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring

end ChaosF.Proofs
