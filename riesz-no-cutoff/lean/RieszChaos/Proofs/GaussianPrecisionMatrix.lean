module
public import RieszChaos.Proofs.GaussianCoordinates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator
theorem spectral_posDef {ell : ℕ} (B : Mat ell) (hB : B.transpose=B)
    (c C : ℝ) (hc : 0<c) (hbound : matrixSpectralBounds c C B) : B.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change Bᴴ=B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  · intro x hx
    have hx' : (WithLp.toLp 2 x : Space ell) ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
    have h := matrixSpectralBounds_pos hc hbound hx'
    simpa [matrixQuad_eq_dotProduct] using h

theorem spectral_norm_bound {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (c C : ℝ) (hC : 0≤C) (hbound : matrixSpectralBounds c C B) : ‖B‖≤C := by
  let U := hB.isHermitian.eigenvectorUnitary
  let e := hB.isHermitian.eigenvalues
  have hspec : B = (U:Mat ell)*Matrix.diagonal e*star (U:Mat ell) := by
    simpa [U,e,Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have hEi (i : Fin ell) : |e i|≤C := by
    have h := hbound.2 (hB.isHermitian.eigenvectorBasis i)
    rw [matrixQuad_smul_one,←EuclideanSpace.real_norm_sq_eq,matrixQuad_eq_dotProduct] at h
    have heq := hB.isHermitian.eigenvalues_eq i
    rw [abs_of_pos (hB.eigenvalues_pos i)]
    have heq' : e i = (hB.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ (B *ᵥ (hB.isHermitian.eigenvectorBasis i).ofLp) := by
      simpa only [e,RCLike.re_to_real,star_trivial] using heq
    change e i ≤ C
    rw [heq']
    simpa only [hB.isHermitian.eigenvectorBasis.orthonormal.1 i,one_pow,mul_one] using h
  rw [hspec,show star (U:Mat ell)=((star U:unitary (Mat ell)):Mat ell) from rfl,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr hEi

theorem spectral_inverse_norm_bound {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (c C : ℝ) (hc : 0<c) (hbound : matrixSpectralBounds c C B) : ‖B⁻¹‖≤c⁻¹ := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := clm B⁻¹ x
  have hy : clm B y = x := by
    change (clm B * clm B⁻¹) x = _
    rw [←map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),map_one]
    rfl
  have h := hbound.1 y
  rw [matrixQuad_smul_one,←EuclideanSpace.real_norm_sq_eq,matrixQuad_eq_dotProduct,
    ←Matrix.inner_toEuclideanCLM,hy] at h
  have h' := h.trans (real_inner_le_norm _ _)
  change ‖y‖≤c⁻¹*‖x‖
  by_cases hz : ‖y‖=0
  · rw [hz]; positivity
  · have hp : 0<‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (le_of_mul_le_mul_right _ hp)
    have hc0 : c ≠0 := hc.ne'
    calc
      ‖y‖*‖y‖ ≤ c⁻¹*(c*‖y‖^2) := by field_simp; ring_nf; rfl
      _ ≤ c⁻¹*(‖y‖*‖x‖) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring

/-- Simultaneous diagonal coordinates for the two precision Gaussians. The
whitening matrix R has RᴴR=B₀ and sends their covariances to I and diag(v). -/
theorem precision_coordinates {ell : ℕ} (B₀ B₁ : Mat ell)
    (h₀ : B₀.PosDef) (h₁ : B₁.PosDef) (c C : ℝ) (hc : 0<c) (hC : 0<C)
    (hb₀ : matrixSpectralBounds c C B₀) (hb₁ : matrixSpectralBounds c C B₁) :
    ∃ (R : Mat ell) (v : Fin ell → ℝ≥0),
      IsUnit R ∧ (∀ i, 0<v i) ∧ (∀ i, (v i:ℝ)≤C/c) ∧
      (∀ i, c/C≤(v i:ℝ)) ∧ Rᴴ*R=B₀ ∧
      R*B₀⁻¹*Rᴴ=1 ∧ R*B₁⁻¹*Rᴴ=Matrix.diagonal (fun i => (v i:ℝ)) ∧
      B₁=Rᴴ*Matrix.diagonal (fun i => (v i:ℝ)⁻¹)*R ∧ ‖R‖^2≤C := by
  let S := CFC.sqrt B₀
  have hS : S.PosDef := (h₀.isStrictlyPositive.sqrt B₀).posDef
  have hSstar : Sᴴ=S := hS.isHermitian
  have hS2 : S*S=B₀ := CFC.sqrt_mul_sqrt_self _ h₀.posSemidef.nonneg
  let A := S*B₁⁻¹*S
  have hA : A.PosDef := by
    change (S*B₁⁻¹*S).PosDef
    nth_rw 1 [←hSstar]
    exact h₁.inv.conjTranspose_mul_mul_same (B := S) hS.mulVec_injective
  let U := hA.isHermitian.eigenvectorUnitary
  let R : Mat ell := (star U : Matrix (Fin ell) (Fin ell) ℝ)*S
  let v := fun i => (hA.isHermitian.eigenvalues i).toNNReal
  have hvpos (i : Fin ell) : 0<hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have hv (i : Fin ell) : (v i:ℝ)=hA.isHermitian.eigenvalues i := Real.coe_toNNReal _ (hvpos i).le
  have hu : IsUnit (U : Mat ell) := Unitary.isUnit_coe
  have hR : IsUnit R := (IsUnit.star hu).mul hS.isUnit
  have hRstar : Rᴴ=S*(U : Mat ell) := by
    change star ((star U:Mat ell)*S) = _
    rw [star_mul,star_star,star_eq_conjTranspose,hSstar]
  have hUU : (U:Mat ell)*(star U:Mat ell)=1 := Unitary.coe_mul_star_self U
  have hU'U : (star U:Mat ell)*(U:Mat ell)=1 := Unitary.coe_star_mul_self U
  have hR2 : Rᴴ*R=B₀ := by
    rw [hRstar,show R = (star U:Mat ell)*S from rfl,←mul_assoc, mul_assoc S (U:Mat ell),
      hUU,mul_one,hS2]
  have hR0 : R*B₀⁻¹*Rᴴ=1 := by
    have he := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₀.isUnit)
    rw [←hR2,Matrix.mul_inv_rev]
    have hRhd : IsUnit Rᴴ.det := (Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit Rᴴ from hR.star)
    rw [←mul_assoc R R⁻¹ Rᴴ⁻¹,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),one_mul,
      Matrix.nonsing_inv_mul _ hRhd]
  have hR1 : R*B₁⁻¹*Rᴴ=Matrix.diagonal (fun i => (v i:ℝ)) := by
    have hdiag := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hdiag
    simp only [star_star,Unitary.coe_star,RCLike.ofReal_real_eq_id,Function.id_comp] at hdiag
    rw [hRstar,show R = (star U:Mat ell)*S from rfl]
    simp only [mul_assoc]
    have he : (star U:Mat ell)*(S*(B₁⁻¹*(S*(U:Mat ell)))) =
        (star U:Mat ell)*A*(U:Mat ell) := by dsimp [A]; noncomm_ring
    rw [he,hdiag]
    congr 1
    funext i
    exact (hv i).symm
  have hB1 : B₁=Rᴴ*Matrix.diagonal (fun i => (v i:ℝ)⁻¹)*R := by
    have hd : (Matrix.diagonal (fun i => (v i:ℝ)))⁻¹ = Matrix.diagonal (fun i => (v i:ℝ)⁻¹) := by
      rw [Matrix.inv_diagonal]
      congr 1
      funext i
      have hfun : IsUnit (fun i => (v i:ℝ)) := Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (by rw [hv]; exact (hvpos i).ne'))
      have heq := congrFun (Ring.mul_inverse_cancel _ hfun) i
      change (v i:ℝ)*Ring.inverse (fun i => (v i:ℝ)) i=1 at heq
      field_simp [show (v i:ℝ)≠0 by rw [hv]; exact (hvpos i).ne']
      linarith
    rw [←hd,←hR1,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₁.isUnit)]
    simp only [←mul_assoc]
    have hRhd : IsUnit Rᴴ.det := (Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit Rᴴ from hR.star)
    rw [Matrix.mul_nonsing_inv _ hRhd,one_mul]
    rw [mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),mul_one]
  have hRnorm : ‖R‖^2≤C := by
    rw [CStarRing.norm_sq,star_eq_conjTranspose,hR2]
    exact spectral_norm_bound B₀ h₀ c C hC.le hb₀
  have hAupper : ‖A‖≤C/c := by
    have hSsq : ‖S‖^2≤C := by rw [CStarRing.norm_sq,star_eq_conjTranspose,hSstar,hS2]; exact spectral_norm_bound B₀ h₀ c C hC.le hb₀
    calc
      _ ≤ (‖S‖*‖B₁⁻¹‖)*‖S‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖S‖^2*‖B₁⁻¹‖ := by ring
      _ ≤ C*c⁻¹ := mul_le_mul hSsq (spectral_inverse_norm_bound B₁ h₁ c C hc hb₁) (norm_nonneg _) hC.le
      _ = _ := by rw [div_eq_mul_inv]
  have hAinvupper : ‖A⁻¹‖≤C/c := by
    have hSsq : ‖S⁻¹‖^2≤c⁻¹ := by
      rw [CStarRing.norm_sq,star_eq_conjTranspose,Matrix.conjTranspose_nonsing_inv,hSstar,
        ←Matrix.mul_inv_rev,hS2]
      exact spectral_inverse_norm_bound B₀ h₀ c C hc hb₀
    rw [show A = S*B₁⁻¹*S from rfl,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₁.isUnit)]
    calc
      _ ≤ ‖S⁻¹‖*(‖B₁‖*‖S⁻¹‖) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖S⁻¹‖^2*‖B₁‖ := by ring
      _ ≤ c⁻¹*C := mul_le_mul hSsq (spectral_norm_bound B₁ h₁ c C hC.le hb₁) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hEig (i : Fin ell) : (v i:ℝ)≤‖A‖ := by
    have heig := hA.isHermitian.mulVec_eigenvectorBasis i
    have h := Matrix.l2_opNorm_mulVec A (hA.isHermitian.eigenvectorBasis i).ofLp
    rw [heig] at h
    simpa [hv,norm_smul,Real.norm_eq_abs,abs_of_pos (hvpos i),hA.isHermitian.eigenvectorBasis.orthonormal.1 i] using h
  have hEigInv (i : Fin ell) : (v i:ℝ)⁻¹≤‖A⁻¹‖ := by
    have heig := hA.isHermitian.mulVec_eigenvectorBasis i
    have heigInv : A⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
        (hA.isHermitian.eigenvalues i)⁻¹ • (hA.isHermitian.eigenvectorBasis i).ofLp := by
      have h := congrArg (fun z => A⁻¹ *ᵥ z) heig
      change A⁻¹ *ᵥ (A *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) = _ at h
      rw [Matrix.mulVec_mulVec _ A⁻¹ A,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),Matrix.one_mulVec,Matrix.mulVec_smul] at h
      calc
        _ = (hA.isHermitian.eigenvalues i)⁻¹ • ((hA.isHermitian.eigenvalues i) • (A⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp)) := by rw [smul_smul,inv_mul_cancel₀ (hvpos i).ne',one_smul]
        _ = _ := congrArg (fun z => (hA.isHermitian.eigenvalues i)⁻¹ • z) h.symm
    have h := Matrix.l2_opNorm_mulVec A⁻¹ (hA.isHermitian.eigenvectorBasis i).ofLp
    rw [heigInv] at h
    simpa [hv,norm_smul,Real.norm_eq_abs,abs_of_pos (hvpos i),hA.isHermitian.eigenvectorBasis.orthonormal.1 i] using h
  refine ⟨R,v,hR,fun i => by exact_mod_cast (show 0<(v i:ℝ) by rw [hv]; exact hvpos i),
    fun i => (hEig i).trans hAupper,?_,hR2,hR0,hR1,hB1,hRnorm⟩
  intro i
  have h := (hEigInv i).trans hAinvupper
  have hv' : 0<(v i:ℝ) := by rw [hv]; exact hvpos i
  rw [←one_div] at h
  apply (div_le_iff₀ hC).2
  have h' := (div_le_iff₀ hv').1 h
  have h'' := (le_div_iff₀ hc).mp (show (1:ℝ) ≤ C*(v i:ℝ)/c by simpa [div_mul_eq_mul_div] using h')
  linarith

end RieszChaos.Proofs
