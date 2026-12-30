module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlowVar

/-!
# S9 velocity shell: determinant bounds and the change of variables

Elementary lower bounds for `3 × 3` determinants near the identity, and
the coordinate-change map `micJVelPsi`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma det_three_explicit_ge (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ)
    (h00 : |a00| ≤ 1/10) (h01 : |a01| ≤ 1/10) (h02 : |a02| ≤ 1/10)
    (h10 : |a10| ≤ 1/10) (h11 : |a11| ≤ 1/10) (h12 : |a12| ≤ 1/10)
    (h20 : |a20| ≤ 1/10) (h21 : |a21| ≤ 1/10) (h22 : |a22| ≤ 1/10) :
    (1/2 : ℝ) ≤
      (1 + a00) * (1 + a11) * (1 + a22)
      - (1 + a00) * a12 * a21
      - a01 * a10 * (1 + a22)
      + a01 * a12 * a20
      + a02 * a10 * a21
      - a02 * (1 + a11) * a20 := by
  have hb00 := abs_le.mp h00
  have hb01 := abs_le.mp h01
  have hb02 := abs_le.mp h02
  have hb10 := abs_le.mp h10
  have hb11 := abs_le.mp h11
  have hb12 := abs_le.mp h12
  have hb20 := abs_le.mp h20
  have hb21 := abs_le.mp h21
  have hb22 := abs_le.mp h22
  have h999 : (9/10 : ℝ) ≤ 1 + a00 := by linarith [hb00.1]
  have h999' : (9/10 : ℝ) ≤ 1 + a11 := by linarith [hb11.1]
  have h999'' : (9/10 : ℝ) ≤ 1 + a22 := by linarith [hb22.1]
  have h111 : (1 + a00 : ℝ) ≤ 11/10 := by linarith [hb00.2]
  have h111' : (1 + a11 : ℝ) ≤ 11/10 := by linarith [hb11.2]
  have h111'' : (1 + a22 : ℝ) ≤ 11/10 := by linarith [hb22.2]
  have hd00 : 0 ≤ 1 + a00 := by linarith
  have hd11 : 0 ≤ 1 + a11 := by linarith
  have hd22 : 0 ≤ 1 + a22 := by linarith
  have hd01 : 0 ≤ 1 + a01 := by linarith [hb01.1]
  have hd10 : 0 ≤ 1 + a10 := by linarith [hb10.1]
  -- products
  have hdiag01 : (81/100 : ℝ) ≤ (1 + a00) * (1 + a11) := by
    nlinarith [mul_le_mul h999 h999' (by norm_num) hd00]
  have hdiag : (729/1000 : ℝ) ≤ (1 + a00) * (1 + a11) * (1 + a22) := by
    have h := mul_le_mul hdiag01 h999'' (by norm_num) (by linarith)
    calc (729/1000 : ℝ) = (81/100) * (9/10) := by norm_num
      _ ≤ ((1 + a00) * (1 + a11)) * (1 + a22) := h
  -- absolute bounds of the five off-diagonal terms
  have h1 : |(1 + a00) * a12 * a21| ≤ 11/1000 := by
    rw [abs_mul, abs_mul]
    have h1a : |1 + a00| ≤ 11/10 := by
      rw [abs_of_nonneg hd00]; exact h111
    have : |1 + a00| * |a12| ≤ (11/10) * (1/10) := by
      exact mul_le_mul h1a h12 (abs_nonneg _) (by norm_num)
    calc |1 + a00| * |a12| * |a21| ≤ ((11/10) * (1/10)) * (1/10) := by
          exact mul_le_mul this h21 (abs_nonneg _) (by norm_num)
      _ = 11/1000 := by norm_num
  have h2 : |a01 * a10 * (1 + a22)| ≤ 11/1000 := by
    rw [abs_mul, abs_mul]
    have h2a : |1 + a22| ≤ 11/10 := by
      rw [abs_of_nonneg hd22]; exact h111''
    have : |a01| * |a10| ≤ (1/10) * (1/10) := by
      exact mul_le_mul h01 h10 (abs_nonneg _) (by norm_num)
    calc |a01| * |a10| * |1 + a22| ≤ ((1/10) * (1/10)) * (11/10) := by
          exact mul_le_mul this h2a (abs_nonneg _) (by norm_num)
      _ = 11/1000 := by norm_num
  have h3 : |a01 * a12 * a20| ≤ 1/1000 := by
    rw [abs_mul, abs_mul]
    calc |a01| * |a12| * |a20| ≤ ((1/10) * (1/10)) * (1/10) := by
          exact mul_le_mul (mul_le_mul h01 h12 (abs_nonneg _) (by norm_num)) h20
            (abs_nonneg _) (by norm_num)
      _ = 1/1000 := by norm_num
  have h4 : |a02 * a10 * a21| ≤ 1/1000 := by
    rw [abs_mul, abs_mul]
    calc |a02| * |a10| * |a21| ≤ ((1/10) * (1/10)) * (1/10) := by
          exact mul_le_mul (mul_le_mul h02 h10 (abs_nonneg _) (by norm_num)) h21
            (abs_nonneg _) (by norm_num)
      _ = 1/1000 := by norm_num
  have h5 : |a02 * (1 + a11) * a20| ≤ 11/1000 := by
    rw [abs_mul, abs_mul]
    have h5a : |1 + a11| ≤ 11/10 := by
      rw [abs_of_nonneg hd11]; exact h111'
    have hA : |a02| * |1 + a11| ≤ (1/10) * (11/10) :=
      mul_le_mul h02 h5a (abs_nonneg _) (by norm_num)
    calc |a02| * |1 + a11| * |a20| ≤ ((1/10) * (11/10)) * (1/10) :=
          mul_le_mul hA h20 (abs_nonneg _) (by norm_num)
      _ = 11/1000 := by norm_num
  have e1 := abs_le.mp h1
  have e2 := abs_le.mp h2
  have e3 := abs_le.mp h3
  have e4 := abs_le.mp h4
  have e5 := abs_le.mp h5
  nlinarith [hdiag, e1.1, e2.1, e3.1, e4.1, e5.1]


lemma det_three_one_add_ge (a : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, |a i j| ≤ 1/10) :
    (1/2 : ℝ) ≤ (1 + a).det := by
  rw [Matrix.det_fin_three]
  simp (config := { decide := true }) [Matrix.add_apply, Matrix.one_apply]
  simpa only [one_div] using det_three_explicit_ge (a 0 0) (a 0 1) (a 0 2) (a 1 0) (a 1 1) (a 1 2) (a 2 0) (a 2 1) (a 2 2)
    (h 0 0) (h 0 1) (h 0 2) (h 1 0) (h 1 1) (h 1 2) (h 2 0) (h 2 1) (h 2 2)


noncomputable def micJVelBasis : Module.Basis (Fin 3) ℝ Pos :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Determinant of the block-triangular derivative `(x, v) ↦ (x, A x + B v)`. -/
lemma det_fst_prod_lin (A B : Pos →L[ℝ] Pos) :
    LinearMap.det (((ContinuousLinearMap.fst ℝ Pos Pos).prod
        ((A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
         (B.comp (ContinuousLinearMap.snd ℝ Pos Pos)))) : Phase →ₗ[ℝ] Phase) =
      LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
  let b := micJVelBasis
  let b2 : Module.Basis (Sum (Fin 3) (Fin 3)) ℝ Phase := b.prod b
  rw [← LinearMap.det_toMatrix b2, ← LinearMap.det_toMatrix b]
  set Bm : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (B : Pos →ₗ[ℝ] Pos)
  set Am : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (A : Pos →ₗ[ℝ] Pos)
  have hmat : LinearMap.toMatrix b2 b2
      (((ContinuousLinearMap.fst ℝ Pos Pos).prod
        ((A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
         (B.comp (ContinuousLinearMap.snd ℝ Pos Pos)))) : Phase →ₗ[ℝ] Phase) =
      Matrix.fromBlocks 1 0 Am Bm := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [b2, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl,
          Matrix.one_apply]
        change (Finsupp.single j (1 : ℝ)) i = if i = j then 1 else 0
        rw [Finsupp.single_apply]
      | inr j => simp [b2, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl]
    | inr i =>
      cases j with
      | inl j => simp [Am, Bm, b, b2, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr]
      | inr j => simp [Am, Bm, b, b2, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Every matrix entry of an operator on `Pos` is bounded by its operator norm. -/
lemma toMatrix_entry_le (B : Pos →L[ℝ] Pos) (i j : Fin 3) :
    |LinearMap.toMatrix micJVelBasis micJVelBasis (B : Pos →ₗ[ℝ] Pos) i j| ≤ ‖B‖ := by
  let o : OrthonormalBasis (Fin 3) ℝ Pos := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : micJVelBasis = o.toBasis := rfl
  rw [LinearMap.toMatrix_apply, hb, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [OrthonormalBasis.repr_apply_apply]
  have hinner : |inner ℝ (o i) (B (micJVelBasis j))| ≤ ‖o i‖ * ‖B (micJVelBasis j)‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (o i) (B (micJVelBasis j))
    simpa [Real.norm_eq_abs] using h1
  calc |inner ℝ (o i) (B (micJVelBasis j))|
      ≤ ‖o i‖ * ‖B (micJVelBasis j)‖ := hinner
    _ = ‖B (micJVelBasis j)‖ := by rw [OrthonormalBasis.norm_eq_one]; ring
    _ ≤ ‖B‖ * ‖micJVelBasis j‖ := B.le_opNorm _
    _ = ‖B‖ := by
        have h : ‖micJVelBasis j‖ = 1 := by
          simp [micJVelBasis, o, EuclideanSpace.basisFun]
        rw [h, mul_one]

/-- Crude determinant bound by the operator norm in dimension three. -/
lemma abs_det_le_of_opNorm_le (B : Pos →L[ℝ] Pos) :
    |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| ≤ 6 * ‖B‖ ^ 3 := by
  let b := micJVelBasis
  rw [← LinearMap.det_toMatrix b]
  set M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (B : Pos →ₗ[ℝ] Pos)
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 3), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin 3), ‖B‖ ^ 3 := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        rw [abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin 3, |M (σ i) i|
            ≤ ∏ _i : Fin 3, ‖B‖ := by
              refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
              exact toMatrix_entry_le B (σ i) i
          _ = ‖B‖ ^ 3 := by simp
    _ = 6 * ‖B‖ ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
        norm_num

/-- Lower bound for the determinant of `1 + C` with `‖C‖ ≤ 1/10`. -/
lemma det_one_add_lower (C : Pos →L[ℝ] Pos) (hC : ‖C‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) ≤ LinearMap.det ((1 + C : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) := by
  let b := micJVelBasis
  set Mc : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (C : Pos →ₗ[ℝ] Pos)
  have hM : LinearMap.toMatrix b b ((1 + C : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) = 1 + Mc := by
    have hlin : ((1 + C : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) =
        (1 : Pos →ₗ[ℝ] Pos) + (C : Pos →ₗ[ℝ] Pos) := by
      ext x
      simp [ContinuousLinearMap.one_def]
    rw [hlin, map_add, LinearMap.toMatrix_one]
  rw [← LinearMap.det_toMatrix b, hM]
  refine det_three_one_add_ge Mc (fun i j => ?_)
  have h := toMatrix_entry_le C i j
  exact h.trans hC


/-- The coordinate-change map `(x', v') ↦ (x', v'_u)` of TeX 1596–1608. -/
noncomputable def micJVelPsi (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) : Phase → Phase :=
  fun z => (position z, velocity (independentPath Φ s u z))

end RieszChaos
