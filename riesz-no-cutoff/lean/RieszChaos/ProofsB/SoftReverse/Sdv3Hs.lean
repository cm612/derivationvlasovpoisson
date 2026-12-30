module

public import RieszChaos.Infra.TraceLog
public import RieszChaos.ProofsB.SchattenReduction

/-! # G1: the abstract Hilbert--Schmidt identity `B = U U* - 1` versus `A = U* U - 1` (prefix `sdv3_`)

For an invertible bounded operator `U` with inverse `V` on a real Hilbert space `H`, and a spectral
resolution `res` of `A = U* U - 1`, the operator `B = U U* - 1` has the spectral resolution with the
same eigenvalues (eigenbasis `f i = (1 + λ i)^{-1/2} U (e i)`), and `‖B‖_HS = ‖A‖_HS`. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section Abstract

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma sdv3_alg (c s : ℝ) (hs : 0 < s) (h : s * s = c) : s⁻¹ * (s⁻¹ * (c * 1)) = 1 := by
  subst h
  field_simp

/-- A family of unit vectors which is a basis (injective, indexed by `ι`) gives a
Hilbert--Schmidt operator as soon as the squared image norms are summable. -/
lemma sdv3_isHS_of_basis {ι : Type u} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H)
    (hs : Summable fun i => ‖A (b i)‖ ^ 2) : IsHilbertSchmidt A := by
  classical
  have hinj : Function.Injective b := b.orthonormal.linearIndependent.injective
  refine ⟨Set.range b, HilbertBasis.mk ((orthonormal_subtype_range hinj).2 b.orthonormal) ?_, ?_⟩
  · rw [Subtype.range_coe]
    exact le_of_eq (b.dense_span).symm
  · simp only [HilbertBasis.coe_mk]
    exact (Equiv.summable_iff (Equiv.ofInjective b hinj)).mp hs

/-- A spectral resolution gives a Hilbert--Schmidt operator. -/
lemma sdv3_isHS_of_res {A : H →L[ℝ] H} (res : HasSpectralResolution A) : IsHilbertSchmidt A := by
  refine sdv3_isHS_of_basis res.b A ?_
  refine res.summable_sq.congr (fun i => ?_)
  rw [res.eigen i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, res.b.orthonormal.norm_eq_one i,
    one_pow, mul_one]

/-- Intertwining: `B (U x) = U (A x)` for `B = U U* - 1` and `A = U* U - 1`. -/
lemma sdv3_B_comp_U (U : H →L[ℝ] H) (x : H) :
    (U ∘L ContinuousLinearMap.adjoint U - 1) (U x) = U ((ContinuousLinearMap.adjoint U ∘L U - 1) x) := by
  simp [map_sub]

/-- **G1, part 1.** Let `U` be invertible with inverse `V`, and let `res` be a spectral
resolution of `A = U* U - 1`. Then `B = U U* - 1` has a spectral resolution with the same
eigenvalues. -/
noncomputable def sdv3_B_res (U V : H →L[ℝ] H) (hUV : U ∘L V = 1) (_hVU : V ∘L U = 1)
    {A : H →L[ℝ] H} (hA : A = ContinuousLinearMap.adjoint U ∘L U - 1)
    (res : HasSpectralResolution A) :
    HasSpectralResolution (U ∘L ContinuousLinearMap.adjoint U - 1) := by
  classical
  have eigen' : ∀ i, (ContinuousLinearMap.adjoint U ∘L U - 1) (res.b i) = res.lam i • res.b i :=
    fun i => by rw [← hA]; exact res.eigen i
  -- U* U e_i = (1 + λ_i) e_i
  have heig : ∀ i, ContinuousLinearMap.adjoint U (U (res.b i)) = (1 + res.lam i) • res.b i := by
    intro i
    have h := eigen' i
    have h' : ContinuousLinearMap.adjoint U (U (res.b i)) - res.b i = res.lam i • res.b i := by
      simpa using h
    rw [add_smul, one_smul, ← h']
    abel
  -- ⟪U e_i, U e_j⟫ = (1 + λ_i) ⟪e_i, e_j⟫
  have hinner : ∀ i j, ⟪U (res.b i), U (res.b j)⟫_ℝ = (1 + res.lam i) * ⟪res.b i, res.b j⟫_ℝ := by
    intro i j
    rw [← ContinuousLinearMap.adjoint_inner_left, heig i, real_inner_smul_left]
  have hpos : ∀ i, 0 < Real.sqrt (1 + res.lam i) := fun i =>
    Real.sqrt_pos.2 (res.one_add_pos i)
  have hsq : ∀ i, Real.sqrt (1 + res.lam i) * Real.sqrt (1 + res.lam i) = 1 + res.lam i :=
    fun i => Real.mul_self_sqrt (le_of_lt (res.one_add_pos i))
  -- the orthonormal family f i = (√(1+λ_i))⁻¹ • U e_i
  let f : res.ι → H := fun i => (Real.sqrt (1 + res.lam i))⁻¹ • U (res.b i)
  have hO : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb := (orthonormal_iff_ite.mp res.b.orthonormal) i j
    simp only [f, real_inner_smul_left, real_inner_smul_right, hinner, hb]
    split_ifs with h
    · subst h
      exact sdv3_alg _ _ (hpos i) (hsq i)
    · simp
  -- completeness: x ⟂ all f i ⇒ U* x = 0 ⇒ x = 0
  have hsp : (Submodule.span ℝ (Set.range f))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hU : ∀ i, ⟪res.b i, ContinuousLinearMap.adjoint U x⟫_ℝ = 0 := by
      intro i
      have h1 : ⟪f i, x⟫_ℝ = 0 := hx _ (Submodule.subset_span ⟨i, rfl⟩)
      simp only [f, real_inner_smul_left] at h1
      have h2 : ⟪U (res.b i), x⟫_ℝ = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h (inv_ne_zero (hpos i).ne')
        · exact h
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact h2
    have hy0 : ContinuousLinearMap.adjoint U x = 0 := by
      have hy := res.b.tsum_norm_inner_sq (ContinuousLinearMap.adjoint U x)
      simp only [hU, norm_zero, zero_pow two_ne_zero, tsum_zero] at hy
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hy.symm)
    have h := congrArg ContinuousLinearMap.adjoint hUV
    have h1 : ContinuousLinearMap.adjoint (1 : H →L[ℝ] H) = 1 := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id, ← ContinuousLinearMap.one_def]
    rw [ContinuousLinearMap.adjoint_comp, h1] at h
    have hx' := congrArg (fun L : H →L[ℝ] H => L x) h
    have hx0 : (0 : H) = x := by simpa [hy0] using hx'
    exact hx0.symm
  -- the Hilbert basis f
  let bF : HilbertBasis res.ι ℝ H := HilbertBasis.mkOfOrthogonalEqBot hO hsp
  have hbF : ∀ i, bF i = f i := fun i => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hO hsp) i
  have hBeig : ∀ i, (U ∘L ContinuousLinearMap.adjoint U - 1) (bF i) = res.lam i • bF i := by
    intro i
    rw [hbF]
    show (U ∘L ContinuousLinearMap.adjoint U - 1)
        ((Real.sqrt (1 + res.lam i))⁻¹ • U (res.b i))
      = res.lam i • ((Real.sqrt (1 + res.lam i))⁻¹ • U (res.b i))
    rw [map_smul, sdv3_B_comp_U, eigen' i, map_smul, smul_comm]
  exact
    { ι := res.ι
      b := bF
      lam := res.lam
      eigen := hBeig
      summable_sq := res.summable_sq
      one_add_pos := res.one_add_pos }

/-- Parseval form: the squared Hilbert--Schmidt norm is the sum of the squared eigenvalues. -/
lemma sdv3_hsNorm_sq_eq_lam {T : H →L[ℝ] H} (r : HasSpectralResolution T) :
    hsNorm T (sdv3_isHS_of_res r) ^ 2 = ∑' i, (r.lam i) ^ 2 := by
  rw [hsNorm_sq_eq_tsum_basis r.b (sdv3_isHS_of_res r)]
  refine tsum_congr (fun i => ?_)
  rw [r.eigen i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, r.b.orthonormal.norm_eq_one i,
    one_pow, mul_one]

/-- **G1.** For `U` invertible with inverse `V`, and `A = U* U - 1` with spectral resolution `res`,
the operator `B = U U* - 1` has a spectral resolution (`sdv3_B_res`, same eigenvalues), and
`‖B‖_HS = ‖A‖_HS`. -/
theorem sdv3_hsNorm_eq (U V : H →L[ℝ] H) (hUV : U ∘L V = 1) (hVU : V ∘L U = 1)
    {A : H →L[ℝ] H} (hA : A = ContinuousLinearMap.adjoint U ∘L U - 1)
    (res : HasSpectralResolution A) :
    hsNorm (U ∘L ContinuousLinearMap.adjoint U - 1)
        (sdv3_isHS_of_res (sdv3_B_res U V hUV hVU hA res))
      = hsNorm A (sdv3_isHS_of_res res) := by
  have h2 : hsNorm (U ∘L ContinuousLinearMap.adjoint U - 1)
        (sdv3_isHS_of_res (sdv3_B_res U V hUV hVU hA res)) ^ 2
      = hsNorm A (sdv3_isHS_of_res res) ^ 2 := by
    rw [sdv3_hsNorm_sq_eq_lam (sdv3_B_res U V hUV hVU hA res), sdv3_hsNorm_sq_eq_lam res]
    rfl
  exact (pow_left_inj₀ (hsNorm_nonneg _ _) (hsNorm_nonneg _ _) two_ne_zero).mp h2

end Abstract

end RieszChaos.ProofsB
