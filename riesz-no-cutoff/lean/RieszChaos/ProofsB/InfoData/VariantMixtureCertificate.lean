module
public import RieszChaos.ProofsB.InfoData.VariantMixtureFisher
public import RieszChaos.ProofsB.InfoGram.SpectralMixture
public import RieszChaos.ProofsB.InfoGram.GapStable

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Matrix
open scoped Topology

/-- The optional W-mixture preserves both spectral positivity and the
full Fisher gap after its dimension-free squared error is absorbed. -/
theorem w1_variant_mixture_certificate {ell : ℕ}
    (H₀ H M : Matrix (Fin ell) (Fin ell) ℝ)
    {c C G : ℝ} (hc : 0<c)
    (h0 : matrixSpectralBounds c C H₀) (hH : matrixSpectralBounds c C H)
    (hgap : G≤matrixHSSq (H-H₀))
    (hsmall₁ : matrixHSSq (M-H)≤(c/2)^2)
    (hsmall₂ : matrixHSSq (M-H)≤G/4) :
    matrixSpectralBounds (c/2) (C+c/2) H₀ ∧
    matrixSpectralBounds (c/2) (C+c/2) M ∧ G/4≤matrixHSSq (M-H₀) := by
  have h0' := infoGram_spectral_hs_stable H₀ H₀ hc h0 (by simpa [matrixHSSq] using (sq_nonneg (c/2)))
  have hM := infoGram_spectral_hs_stable M H hc hH hsmall₁
  have he : M-H₀-(H-H₀)=M-H := by ext i j; simp only [Matrix.sub_apply]; ring
  exact ⟨h0',hM,infoGram_gap_stable (M-H₀) (H-H₀) G hgap (by rwa [he])⟩

/-- The posterior mesh cap makes the squared mixture error vanish
uniformly even after the O(m^6) matrix dimension is counted. -/
theorem w1_variant_mixture_error_eventually (K C : ℝ) (hK : 0≤K) (hC : 0≤C)
    (m : ℕ→ℕ) (hm : ∀ᶠ N : ℕ in atTop,(m N:ℝ)≤(N:ℝ)^((1:ℝ)/10000))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ {ell : ℕ},(ell:ℝ)≤K*(m N:ℝ)^6→
      ∀ (A H : Matrix (Fin ell) (Fin ell) ℝ),
      (∀ i j,|A i j-H i j|≤C*(m N:ℝ)^18/N)→matrixHSSq (A-H)≤ε := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge ((K*C)^2/ε)
  filter_upwards [hm,eventually_ge_atTop (max 2 N₀)] with N hmesh hN
  intro ell hell A H herr
  have hN2 : 2≤N := (le_max_left _ _).trans hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hmp : (0:ℝ)≤m N := Nat.cast_nonneg _
  have hbd : (m N:ℝ)^48≤N := by
    calc
      _≤((N:ℝ)^((1:ℝ)/10000))^48 := pow_le_pow_left₀ hmp hmesh _
      _=(N:ℝ)^((48:ℝ)/10000) := by rw [←Real.rpow_mul_natCast hN0.le]; norm_num
      _≤_ := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have H := infoGram_mixture_HS_bound A H K C (m N) N hK hC hmp hN0 hell herr
  refine H.trans ?_
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hN0)).mpr
  have h1 : (K*C)^2≤ε*N := by
    have hNN : (N₀:ℝ) ≤ (N:ℝ) := by exact_mod_cast ((le_max_right 2 N₀).trans hN)
    have hh := hN₀.trans hNN
    exact (div_le_iff₀ hε).mp hh |>.trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hbd (sq_nonneg (K*C))
  have h3 := mul_le_mul_of_nonneg_right h1 hN0.le
  calc
    _=(K*C)^2*(m N:ℝ)^48 := by ring
    _≤(K*C)^2*N := h2
    _≤_ := h3.trans_eq (by ring)

end RieszChaos.ProofsB
