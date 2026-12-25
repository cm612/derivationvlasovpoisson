module

public import ChaosF.Section3.Proofs.SparseDhigh9
public import ChaosF.Section3.Proofs.SparseL7
public import ChaosF.Section3.Proofs.SparseIter
public import ChaosF.Section3.Proofs.SparsePoly

/-! # Part F, Section 3: the sparse estimate `sparse_part`, final assembly

The step bound of `calZ` is the sum of the bounds `sh9_total` (sparse sum `D(R)`) and `sk_L`
(first family `calL R`); the polynomial bound is `sp9_poly`. Then `si_assemble` gives the
conclusion with the constant `C₁' = max C₁ 1` (only `k_p` of `Admissible` depends on `C₁`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The step bound `calZ R ≤ C L^{m_S} N^{-ν} (k + calZ(L^{12} R))` of `si_assemble`. -/
theorem sf_hstep (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ mS N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Wr ≤ R → P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        calZ ζ P A entry γ f tf M₀ R ≤
          C * logScale N ^ mS * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨M1, h1⟩ := sh9_total ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  obtain ⟨M2, h2⟩ := sk_L ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  refine ⟨max M1 M2, fun M₀ hM₀ => ?_⟩
  obtain ⟨C1, hC1, m1, N1, hh1⟩ := h1 M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨C2, hC2, m2, N2, hh2⟩ := h2 M₀ (le_trans (le_max_right _ _) hM₀)
  refine ⟨C1 + C2, by linarith, max m1 m2, max N1 N2, fun N hN hN4 P hPν hA tf htf A entry γ f hG R hWR hRf hLR => ?_⟩
  have hN1 := hh1 N (le_trans (le_max_left _ _) hN) hN4 P hPν hA tf htf A entry γ f hG R hWR hRf hLR
  have hN2 := hh2 N (le_trans (le_max_right _ _) hN) hN4 P hPν hA tf htf A entry γ f hG R hWR hLR
  obtain ⟨hp, hk1, hε, hH, hWr, hW⟩ := hA.pos
  have h0 : 0 ≤ tf := htf.1
  have hR1 : 0 < P.R1 N := sn_R1_pos P N (by omega) hW
  have hZ : 0 ≤ calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1 hε h0
  have hL1 : 1 ≤ logScale N := st_logScale_one (by omega)
  have hW0 : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg (by positivity) _
  have hY : 0 ≤ P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) := by linarith
  have hpow1 : logScale N ^ m1 ≤ logScale N ^ max m1 m2 :=
    pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hpow2 : logScale N ^ m2 ≤ logScale N ^ max m1 m2 :=
    pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hA1 : C1 * logScale N ^ m1 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))
      ≤ C1 * logScale N ^ max m1 m2 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    apply mul_le_mul_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hC1.le) hW0
  have hA2 : C2 * logScale N ^ m2 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))
      ≤ C2 * logScale N ^ max m1 m2 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    apply mul_le_mul_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hC2.le) hW0
  have hsplit : (C1 + C2) * logScale N ^ max m1 m2 * (N : ℝ) ^ (-ν) *
      (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) =
      C1 * logScale N ^ max m1 m2 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) +
      C2 * logScale N ^ max m1 m2 * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    ring
  unfold calZ at *
  rw [hsplit]
  linarith [hN1, hN2, hA1, hA2]

/-- `sparse_part` (`Sparse.sparse_part`) from the line action hypothesis `hLA`, through `si_assemble`. -/
theorem sf_sparse_part_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (m mf : ℕ)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
        sparseSum ζ P A entry γ tf (logScale N ^ mf * P.Rflat N) ≤ (N : ℝ) ^ (-c') * P.k := by
  have hC₁' : (1 : ℝ) ≤ max C₁ 1 := le_max_right _ _
  obtain ⟨c', hc', N₀, hS⟩ := si_assemble ζ hζ ν c C₀ (max C₁ 1) m mf hν hc hC₀.le hC₁'
    (sf_hstep ζ hζ ν c C₀ (max C₁ 1) m hν hc hC₀.le hC₁' hLA)
    (fun M₀ => sp9_poly ζ hζ ν c C₀ (max C₁ 1) m hc hC₀.le hC₁' M₀)
  refine ⟨c', hc', N₀, fun N hN hN2 P hPν hA tf htf A entry γ f hG => ?_⟩
  have hpos := hA.pos
  have hk0 : 0 ≤ P.k := zero_le_one.trans hpos.2.1
  have hA' : P.Admissible N c (max C₁ 1) m :=
    { hA with
      k_p := ⟨hA.k_p.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.1.le),
        hA.k_p.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hk0)⟩ }
  exact hS N hN hN2 P hPν hA' tf htf A entry γ f hG

end ChaosF.Proofs
