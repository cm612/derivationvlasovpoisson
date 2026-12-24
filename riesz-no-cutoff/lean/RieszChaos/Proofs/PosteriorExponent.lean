module
public import RieszChaos.Proofs.PosteriorGlobalDensity

@[expose] public section
namespace RieszChaos.Proofs
open Matrix Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem spectralBounds_relax {ell : ℕ} (B : Mat ell) (c C c' C' : ℝ)
    (hc : c'≤c) (hC : C≤C') (hB : matrixSpectralBounds c C B) :
    matrixSpectralBounds c' C' B := by
  constructor
  · intro x
    have h := hB.1 x
    rw [matrixQuad_smul_one] at h ⊢
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h
  · intro x
    have h := hB.2 x
    rw [matrixQuad_smul_one] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right hC (by positivity))

theorem posteriorB_spectral {ell N k : ℕ} (D : ParameterizedLaw ell) (a t c C : ℝ)
    (hc : 0<c) (hC : 0<C) (hN : 0<N) (hk : k≤N)
    (hp : (1/2:ℝ)≤posteriorP N k) (hS : FisherSpectralBounds D a N t c C)
    (x : Euc ell) (hx : x∈doubledParameterBox a ell) :
    matrixSpectralBounds (c/2) C (fisherInitial D a x) ∧
    matrixSpectralBounds (c/2) C (posteriorP N k • fisherTime D a N t x) := by
  have hp' : posteriorP N k≤1 := by
    unfold posteriorP; apply (div_le_iff₀ (by exact_mod_cast hN)).2
    simpa using (show (k:ℝ)≤N by exact_mod_cast hk)
  refine ⟨spectralBounds_relax _ _ _ _ _ (by linarith) le_rfl (hS x hx).1,?_⟩
  have hh := spectralBounds_smul_pos (posteriorP N k) c C (by linarith) _ (hS x hx).2
  exact spectralBounds_relax _ _ _ _ _ (by nlinarith) (by nlinarith) hh

theorem hsSq_le_dim_norm {ell : ℕ} (B : Mat ell) : matrixHSSq B ≤ (ell:ℝ)*‖B‖^2 := by
  have h := hsSq_mul_left B (1:Mat ell)
  rw [mul_one,show matrixHSSq (1:Mat ell)=(ell:ℝ) by
    rw [←Matrix.diagonal_one,hsSq_diagonal]; simp] at h
  simpa only [mul_comm] using h

theorem posterior_exponent_upper {ell N k : ℕ} (D : ParameterizedLaw ell) (a t c C : ℝ)
    (hc : 0<c) (hC : 0<C) (ha : 0≤a) (hN : 0<N) (hk : k≤N)
    (hp : (1/2:ℝ)≤posteriorP N k) (hS : FisherSpectralBounds D a N t c C) :
    posteriorInfExponent D a N k t ≤ (ell:ℝ)*(2*C)^2 ∧
    posteriorFullInfExponent D a N t ≤ (ell:ℝ)*(2*C)^2 := by
  let x : Euc ell := 0
  have hx : x∈doubledParameterBox a ell := zero_mem_doubledParameterBox ha
  let B₀ := fisherInitial D a x
  let B₁ := posteriorP N k • fisherTime D a N t x
  let Bt := fisherTime D a N t x
  obtain ⟨hB₀,hB₁⟩ := posteriorB_spectral D a t c C hc hC hN hk hp hS x hx
  have hBt := (hS x hx).2
  have ht₀ : B₀.transpose=B₀ := fisherInitial_transpose _ _ _
  have ht₁ : B₁.transpose=B₁ := by simp [B₁,Matrix.transpose_smul,fisherTime_transpose]
  have htt : Bt.transpose=Bt := fisherTime_transpose _ _ _ _ _
  have hp₀ := spectral_posDef B₀ ht₀ _ _ (by positivity : 0<c/2) hB₀
  have hp₁ := spectral_posDef B₁ ht₁ _ _ (by positivity : 0<c/2) hB₁
  have hpt := spectral_posDef Bt htt c C hc hBt
  have hnorm₀ := spectral_norm_bound B₀ hp₀ _ _ hC.le hB₀
  have hnorm₁ := spectral_norm_bound B₁ hp₁ _ _ hC.le hB₁
  have hnormt := spectral_norm_bound Bt hpt _ _ hC.le hBt
  constructor
  · refine (posteriorInfExponent_le D a N k t hx).trans ?_
    change matrixHSSq (matrixPositivePart (B₁-B₀))≤_
    have hs : IsSelfAdjoint (B₁-B₀) := by
      apply Matrix.isHermitian_iff_isSelfAdjoint.mp
      rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,ht₁,ht₀]
    have hyx : (B₁-(B₁-B₀)).PosSemidef := by rw [show B₁-(B₁-B₀)=B₀ by abel]; exact hp₀.posSemidef
    calc
      _ ≤ matrixHSSq B₁ := hsSq_positivePart_le _ _ hs hp₁.posSemidef hyx
      _ ≤ (ell:ℝ)*‖B₁‖^2 := hsSq_le_dim_norm _
      _ ≤ _ := by gcongr; linarith
  · refine (posteriorFullInfExponent_le D a N t hx).trans ?_
    change matrixHSSq (Bt-B₀)≤_
    calc
      _ ≤ (ell:ℝ)*‖Bt-B₀‖^2 := hsSq_le_dim_norm _
      _ ≤ _ := by gcongr; exact (norm_sub_le _ _).trans (by linarith)

end RieszChaos.Proofs
