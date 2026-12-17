module

public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S3Shift.Domination
public import CoulombCutoff.Long.S3Shift.LogDet
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Auxiliary lemmas for the Jacobian expansion `eq:det` (rev3 §3.3, B.3.8)

Pieces of the proof of `det_expansion` (rev3 L1020-1036, R3.3.8). Notation: `S(Z̃) = Z̃ - (0, d(Z̃))`
(`shiftInverse`), `Z = S(Z̃)` the original configuration, `d̃_{ik} = d_{ik}(z̃_i, z̃_k)`.

* Linear algebra: `s3Det_det_one_sub_comp_comm` (Sylvester, `det(1 - g f) = det(1 - f g)`);
  the block operator `s3DetBlockMap A` on `(ℝ³)^N`, its trace (`s3Det_trace_blockMap`) and the
  log-determinant expansion `s3Det_logdet_blockMap_le`
  (`|log det(1 - A) + tr A| ≤ 4 ∑ |A_{ik}|²` for row and column sums `≤ 1/4`).
* The derivative of `S`: `DS(Z̃) = 1 - ι ∘ Dd`, `ι` the velocity embedding
  (`s3Det_hasFDerivAt_shiftInverse`); by Sylvester `det DS = det(1 - D_v d)`, `D_v d` the block
  operator of the velocity derivatives `∂_{v_i} d_{ik}` (`AvgCtx.dvFst`), `∂_{v_k} d_{ik}`
  (`AvgCtx.dvSnd`) (`s3Det_det_fderiv_shiftInverse`); `s3Det_det_part` collects the determinant
  half of `eq:det`.
* The density half: second-order Taylor bound for `log g_t` along `v ↦ v - d`
  (`s3Det_log_taylor`, `s3Det_density_part`).
* Estimates at the new points: `s3Det_pair_enl` (`|d̃_{ik}| + |∂_v d̃_{ik}| ≲ B^{enl}_{ik} + J^{enl}_{ik}`
  at the original pair, from `shift_domination` and the comparison of paths
  `s3Det_pair_le_three_enl`, a copy of `AvgCtx.pair_le_three_enl` which cannot be imported here);
  `s3Det_pair_ball` (`|∂_v d̃_{ik}| ≲ (m/ε) B^+_{ik}`, from `dPair_ball_lipschitz`);
  `s3Det_score_lip` (`ψ_t` is `C L^a`-Lipschitz in `v`, from `referenceDensity_bounds`).

Main declarations: `s3Det_det_part`, `s3Det_density_part`, `s3Det_pair_enl`, `s3Det_pair_ball`,
`s3Det_score_lip`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Linear algebra -/

/-- Sylvester's determinant identity for linear maps: `det(1 - g ∘ f) = det(1 - f ∘ g)`. -/
theorem s3Det_det_one_sub_comp_comm {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] E) :
    LinearMap.det (1 - g ∘ₗ f) = LinearMap.det (1 - f ∘ₗ g) := by
  classical
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  rw [← LinearMap.det_toMatrix bE, ← LinearMap.det_toMatrix bF, map_sub, map_sub,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp bE bF bE,
    LinearMap.toMatrix_comp bF bE bF, Matrix.det_one_sub_mul_comm]

/-- The block operator `(w_k)_k ↦ (∑_k A_{ik} w_k)_i` on `(ℝ³)^N`. -/
noncomputable def s3DetBlockMap {N : ℕ} (A : Fin N → Fin N → (Pos →L[ℝ] Pos)) :
    (Fin N → Pos) →ₗ[ℝ] (Fin N → Pos) :=
  ∑ i, ∑ k, LinearMap.single ℝ (fun _ : Fin N => Pos) i ∘ₗ (A i k).toLinearMap ∘ₗ
    LinearMap.proj k

theorem s3DetBlockMap_apply {N : ℕ} (A : Fin N → Fin N → (Pos →L[ℝ] Pos)) (w : Fin N → Pos)
    (i : Fin N) : s3DetBlockMap A w i = ∑ k, A i k (w k) := by
  simp [s3DetBlockMap, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]

/-- `tr (s3DetBlockMap A) = ∑_i tr A_{ii}`. -/
theorem s3Det_trace_blockMap {N : ℕ} (A : Fin N → Fin N → (Pos →L[ℝ] Pos)) :
    LinearMap.trace ℝ (Fin N → Pos) (s3DetBlockMap A) =
      ∑ i, LinearMap.trace ℝ Pos (A i i).toLinearMap := by
  unfold s3DetBlockMap
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
      LinearMap.comp_id]
  · intro k _ hki
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
      LinearMap.proj_comp_single_ne ℝ _ k i hki, LinearMap.comp_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Log-determinant expansion** (rev3 L1029-1032: `log det(I - D_v d) = -tr D_v d +
O(‖D_v d‖²_HS)` when `‖D_v d‖_op ≪ 1`): for blocks with row and column sums of operator norms at most
`1/4`, `det(1 - A) > 0` and `|log det(1 - A) + tr A| ≤ 4 ∑_{i,k} ‖A_{ik}‖²`.
Informal proof: by the Schur test the `ℓ²` operator norm of `A` is `≤ 1/4`, so every complex
eigenvalue `λ` of `A` has `|λ| ≤ 1/4` and `det(1 - A) = ∏ (1 - λ) > 0` (conjugate pairs); with
`log det(1 - A) = -∑_{j ≥ 1} tr(A^j)/j` and `|tr A^j| ≤ ‖A‖²_HS ‖A‖_op^{j-2}` (`j ≥ 2`,
`|tr(XY)| ≤ ‖X‖_HS ‖Y‖_HS`), `|log det(1 - A) + tr A| ≤ ‖A‖²_HS ∑_{j≥2} 4^{2-j}/j ≤ (2/3) ‖A‖²_HS`,
and `‖A‖²_HS ≤ 3 ∑ ‖A_{ik}‖²` (`ℝ³`). Lean route (differs from the series argument): Jacobi's
formula along `s ↦ 1 - sA` and the mean value theorem (`logDet_le_of_resolvent`); `1 - sA` is
injective by the sup-norm row bound, and `|tr((1 - sA)⁻¹ A A)| ≤ ∑_{i,k} 3 ‖Y_{ki}‖ ‖A_{ik}‖ ≤
4 ∑ ‖A_{ik}‖²` for the blocks `Y_{ik}` of `(1 - sA)⁻¹ A` (`Y = A + s A Y`, Schur test
`logDet_sum_mul_le`, `|tr T| ≤ 3 ‖T‖` on `ℝ³`). -/
theorem s3Det_logdet_blockMap_le {N : ℕ} (A : Fin N → Fin N → (Pos →L[ℝ] Pos))
    (hrow : ∀ i, ∑ k, ‖A i k‖ ≤ 1 / 4) (hcol : ∀ k, ∑ i, ‖A i k‖ ≤ 1 / 4) :
    0 < LinearMap.det (1 - s3DetBlockMap A) ∧
      |Real.log (LinearMap.det (1 - s3DetBlockMap A)) +
          LinearMap.trace ℝ (Fin N → Pos) (s3DetBlockMap A)| ≤
        4 * ∑ i, ∑ k, ‖A i k‖ ^ 2 := by
  classical
  have ha : ∀ i k, 0 ≤ ‖A i k‖ := fun _ _ => norm_nonneg _
  refine logDet_le_of_resolvent (s3DetBlockMap A) _ ?_ ?_
  · -- `1 - s B` is injective: `‖w_i‖ ≤ ∑_k ‖A_{ik}‖ ‖w‖ ≤ ‖w‖ / 4` in the sup norm.
    intro s hs w hw
    have hle : ‖w‖ ≤ 1 / 4 * ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hwi : w i = s • ∑ k, A i k (w k) := by
        rw [← s3DetBlockMap_apply]; exact (congrFun hw i).symm
      rw [hwi, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖∑ k, A i k (w k)‖ ≤ 1 * ∑ k, ‖A i k‖ * ‖w‖ := by
            refine mul_le_mul hs.2 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
              (norm_nonneg _) zero_le_one
            exact (A i k).le_opNorm_of_le (norm_le_pi_norm w k)
        _ ≤ 1 / 4 * ‖w‖ := by
            rw [one_mul, ← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)
    have : ‖w‖ ≤ 0 := by linarith [norm_nonneg w]
    exact norm_le_zero_iff.mp this
  · -- the resolvent trace bound
    intro s hs Y hY
    -- the blocks `Y_{ik} = π_i Y ι_k` of `Y = (1 - s B)⁻¹ B`
    let Yb : Fin N → Fin N → (Pos →L[ℝ] Pos) := fun i k =>
      LinearMap.toContinuousLinearMap
        (LinearMap.proj i ∘ₗ Y ∘ₗ LinearMap.single ℝ (fun _ : Fin N => Pos) k)
    have hYb : ∀ i k v, Yb i k v = Y (Pi.single k v) i := fun i k v => rfl
    -- `tr(Y B) = ∑_{i,k} tr(Y_{ki} A_{ik})`
    have htr : LinearMap.trace ℝ (Fin N → Pos) (Y * s3DetBlockMap A) =
        ∑ i, ∑ k, LinearMap.trace ℝ Pos (((Yb k i).comp (A i k) : Pos →L[ℝ] Pos) :
          Pos →ₗ[ℝ] Pos) := by
      unfold s3DetBlockMap
      simp only [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        LinearMap.trace_comp_comm']
      rfl
    -- `Y_{ik} = A_{ik} + s ∑_j A_{ij} Y_{jk}`
    have hrec : ∀ i k, ‖Yb i k‖ ≤ ‖A i k‖ + s * ∑ j, ‖A i j‖ * ‖Yb j k‖ := by
      intro i k
      have hb : 0 ≤ ‖A i k‖ + s * ∑ j, ‖A i j‖ * ‖Yb j k‖ :=
        add_nonneg (ha i k) (mul_nonneg hs.1 (Finset.sum_nonneg fun j _ =>
          mul_nonneg (ha i j) (norm_nonneg _)))
      refine ContinuousLinearMap.opNorm_le_bound _ hb fun v => ?_
      have hx := LinearMap.congr_fun hY (Pi.single k v)
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
        LinearMap.smul_apply] at hx
      have hYi : Y (Pi.single k v) i = A i k v + s • ∑ j, A i j (Yb j k v) := by
        have := congrFun hx i
        rw [Pi.sub_apply, Pi.smul_apply, s3DetBlockMap_apply, s3DetBlockMap_apply] at this
        have hsingle : ∑ j, A i j ((Pi.single k v : Fin N → Pos) j) = A i k v := by
          rw [Finset.sum_eq_single k (fun j _ hjk => by rw [Pi.single_eq_of_ne hjk, map_zero])
            (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same]
        rw [hsingle] at this
        simp only [hYb]
        rw [← this]; abel
      rw [hYb, hYi]
      calc ‖A i k v + s • ∑ j, A i j (Yb j k v)‖
          ≤ ‖A i k‖ * ‖v‖ + s * ∑ j, ‖A i j‖ * ‖Yb j k‖ * ‖v‖ := by
            refine (norm_add_le _ _).trans (add_le_add ((A i k).le_opNorm v) ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ => ?_)) hs.1
            refine ((A i j).le_opNorm _).trans ?_
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left ((Yb j k).le_opNorm v) (ha i j)
        _ = (‖A i k‖ + s * ∑ j, ‖A i j‖ * ‖Yb j k‖) * ‖v‖ := by
            rw [add_mul, mul_assoc, Finset.sum_mul]
    have hsum := logDet_sum_mul_le (fun i k => ‖A i k‖) (fun i k => ‖Yb i k‖) ha hrow hcol
      (fun _ _ => norm_nonneg _) hs.2 hrec
    rw [htr]
    calc |∑ i, ∑ k, LinearMap.trace ℝ Pos (((Yb k i).comp (A i k) : Pos →L[ℝ] Pos) :
            Pos →ₗ[ℝ] Pos)|
        ≤ ∑ i, ∑ k, 3 * (‖Yb k i‖ * ‖A i k‖) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          refine (logDet_abs_trace_le _).trans ?_
          push_cast
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ = 3 * ∑ i, ∑ k, ‖Yb i k‖ * ‖A k i‖ := by
          rw [Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ 3 * (4 / 3 * ∑ i, ∑ k, ‖A i k‖ ^ 2) := by
          gcongr
      _ = 4 * ∑ i, ∑ k, ‖A i k‖ ^ 2 := by ring

/-! ### The derivative of `S` -/

/-- `∂_{v} d(z, z')`, the derivative of `d_{ik}` in the velocity of the first point. -/
noncomputable def AvgCtx.dvFst (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => c.dPair Kε N m t (z.1, v) z') z.2

/-- `∂_{v'} d(z, z')`, the derivative of `d_{ik}` in the velocity of the second point. -/
noncomputable def AvgCtx.dvSnd (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => c.dPair Kε N m t z (z'.1, v)) z'.2

/-- The blocks of `D_v d(Z)`: `∑_{k' ≠ i} ∂_{v_i} d_{ik'}` on the diagonal, `∂_{v_k} d_{ik}` off it. -/
noncomputable def s3DetShiftBlocks (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i k : Fin N) : Pos →L[ℝ] Pos :=
  if i = k then ∑ k' ∈ Finset.univ.erase i, c.dvFst Kε N m t (Z i) (Z k')
  else c.dvSnd Kε N m t (Z i) (Z k)

/-- Row majorant `∑_{k ≠ i} (|∂_{v_i} d_{ik}| + |∂_{v_k} d_{ik}|)`. -/
noncomputable def s3DetRow (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, (‖c.dvFst Kε N m t (Z i) (Z k)‖ + ‖c.dvSnd Kε N m t (Z i) (Z k)‖)

/-- Column majorant `∑_{i ≠ k} (|∂_{v_k} d_{ki}| + |∂_{v_k} d_{ik}|)`. -/
noncomputable def s3DetCol (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (k : Fin N) : ℝ :=
  ∑ i ∈ Finset.univ.erase k, (‖c.dvFst Kε N m t (Z k) (Z i)‖ + ‖c.dvSnd Kε N m t (Z i) (Z k)‖)

theorem s3Det_shiftBlocks_row (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ∑ k, ‖s3DetShiftBlocks c Kε m t Z i k‖ ≤ s3DetRow c Kε m t Z i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ‖s3DetShiftBlocks c Kε m t Z i i‖ ≤
      ∑ k ∈ Finset.univ.erase i, ‖c.dvFst Kε N m t (Z i) (Z k)‖ := by
    simp only [s3DetShiftBlocks, ↓reduceIte]; exact norm_sum_le _ _
  have h2 : ∑ k ∈ Finset.univ.erase i, ‖s3DetShiftBlocks c Kε m t Z i k‖ =
      ∑ k ∈ Finset.univ.erase i, ‖c.dvSnd Kε N m t (Z i) (Z k)‖ :=
    Finset.sum_congr rfl fun k hk => by
      simp only [s3DetShiftBlocks, (Finset.ne_of_mem_erase hk).symm, ↓reduceIte]
  rw [h2, s3DetRow, Finset.sum_add_distrib]; linarith

theorem s3Det_shiftBlocks_col (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (k : Fin N) : ∑ i, ‖s3DetShiftBlocks c Kε m t Z i k‖ ≤ s3DetCol c Kε m t Z k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h1 : ‖s3DetShiftBlocks c Kε m t Z k k‖ ≤
      ∑ i ∈ Finset.univ.erase k, ‖c.dvFst Kε N m t (Z k) (Z i)‖ := by
    simp only [s3DetShiftBlocks, ↓reduceIte]; exact norm_sum_le _ _
  have h2 : ∑ i ∈ Finset.univ.erase k, ‖s3DetShiftBlocks c Kε m t Z i k‖ =
      ∑ i ∈ Finset.univ.erase k, ‖c.dvSnd Kε N m t (Z i) (Z k)‖ :=
    Finset.sum_congr rfl fun i hi => by
      simp only [s3DetShiftBlocks, Finset.ne_of_mem_erase hi, ↓reduceIte]
  rw [h2, s3DetCol, Finset.sum_add_distrib]; linarith

theorem s3Det_shiftBlocks_hs (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N) :
    ∑ i, ∑ k, ‖s3DetShiftBlocks c Kε m t Z i k‖ ^ 2 ≤ ∑ i, s3DetRow c Kε m t Z i ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => norm_nonneg _)
    (s3Det_shiftBlocks_row c Kε m t Z i) 2

/-- The velocity embedding `w ↦ ((0, w_i))_i`. -/
noncomputable def s3DetVelEmbed (N : ℕ) : (Fin N → Pos) →L[ℝ] Config N :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.inr ℝ Pos Pos).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Pos) i)

/-- The derivative of `Z ↦ d(Z)` at `Z̃`: `H ↦ (∑_{k ≠ i} Dd_{ik}(H_i, H_k))_i`. -/
noncomputable def s3DetDShift (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Zt : Config N) :
    Config N →L[ℝ] (Fin N → Pos) :=
  ContinuousLinearMap.pi fun i => ∑ k ∈ Finset.univ.erase i,
    (fderiv ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Zt i, Zt k)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k))

/-- `DS(Z̃) = 1 - ι ∘ Dd(Z̃)` where every pair map is differentiable. -/
theorem s3Det_hasFDerivAt_shiftInverse (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ)
    (Zt : Config N)
    (hdiff : ∀ i k, i ≠ k → DifferentiableAt ℝ
      (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Zt i, Zt k)) :
    HasFDerivAt (shiftInverse c Kε m t)
      (ContinuousLinearMap.id ℝ (Config N) - (s3DetVelEmbed N).comp (s3DetDShift c Kε m t Zt))
      Zt := by
  have hS : shiftInverse c Kε m t =
      fun Z => Z - s3DetVelEmbed N (fun i => velocityShift c Kε m t Z i) := by
    funext Z i
    refine Prod.ext ?_ ?_ <;> simp [shiftInverse, s3DetVelEmbed]
  have hd : HasFDerivAt (fun Z : Config N => fun i => velocityShift c Kε m t Z i)
      (s3DetDShift c Kε m t Zt) Zt := by
    unfold s3DetDShift
    rw [hasFDerivAt_pi]
    intro i
    unfold velocityShift
    refine HasFDerivAt.fun_sum fun k hk => ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    have h1 : HasFDerivAt (fun Z : Config N => (Z i, Z k))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k)) Zt :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k)).hasFDerivAt
    exact (hdiff i k hik).hasFDerivAt.comp Zt h1
  rw [hS]
  exact (hasFDerivAt_id Zt).sub ((s3DetVelEmbed N).hasFDerivAt.comp Zt hd)

/-- At a point where `d` is differentiable, `Dd(z, z')((0, a), (0, b)) = ∂_v d a + ∂_{v'} d b`. -/
theorem s3Det_fderiv_pair_split (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase)
    (hF : DifferentiableAt ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (z, z'))
    (a b : Pos) :
    fderiv ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (z, z') ((0, a), (0, b)) =
      c.dvFst Kε N m t z z' a + c.dvSnd Kε N m t z z' b := by
  set D := fderiv ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (z, z')
  have hF' : HasFDerivAt (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) D
      ((z.1, z.2), z') := hF.hasFDerivAt
  have hF'' : HasFDerivAt (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) D
      (z, (z'.1, z'.2)) := hF.hasFDerivAt
  have h1 : HasFDerivAt (fun v : Pos => (((z.1, v) : Phase), z'))
      ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 := by
    have := ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z' z.2)
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have h2 : HasFDerivAt (fun v : Pos => (z, ((z'.1, v) : Phase)))
      ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z'.2 := by
    have := (hasFDerivAt_const (𝕜 := ℝ) z z'.2).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) z'.1 z'.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z'.2))
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have e1 : c.dvFst Kε N m t z z' = D.comp
      ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    have h : HasFDerivAt (fun v : Pos => c.dPair Kε N m t (z.1, v) z') (D.comp
        ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))) z.2 := by
      have h0 := hF'.comp z.2 h1
      exact h0
    unfold AvgCtx.dvFst; exact h.fderiv
  have e2 : c.dvSnd Kε N m t z z' = D.comp
      ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    have h : HasFDerivAt (fun v : Pos => c.dPair Kε N m t z (z'.1, v)) (D.comp
        ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))) z'.2 := by
      have h0 := hF''.comp z'.2 h2
      exact h0
    unfold AvgCtx.dvSnd; exact h.fderiv
  rw [e1, e2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]
  congr 1
  ext <;> simp

/-- `det DS(Z̃) = det(1 - D_v d(Z̃))` (Sylvester with the velocity embedding). -/
theorem s3Det_det_fderiv_shiftInverse (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ)
    (Zt : Config N)
    (hdiff : ∀ i k, i ≠ k → DifferentiableAt ℝ
      (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Zt i, Zt k)) :
    (fderiv ℝ (shiftInverse c Kε m t) Zt).det =
      LinearMap.det (1 - s3DetBlockMap (s3DetShiftBlocks c Kε m t Zt)) := by
  rw [(s3Det_hasFDerivAt_shiftInverse c Kε m t Zt hdiff).fderiv]
  have hcomp : (s3DetDShift c Kε m t Zt).toLinearMap ∘ₗ (s3DetVelEmbed N).toLinearMap =
      s3DetBlockMap (s3DetShiftBlocks c Kε m t Zt) := by
    apply LinearMap.ext; intro w; funext i
    rw [s3DetBlockMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      s3DetDShift, s3DetVelEmbed, ContinuousLinearMap.pi_apply]
    rw [sum_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.inr_apply]
    rw [Finset.sum_congr rfl fun k hk => s3Det_fderiv_pair_split c Kε N m t (Zt i) (Zt k)
      (hdiff i k (Finset.ne_of_mem_erase hk).symm) (w i) (w k)]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp only [s3DetShiftBlocks, ↓reduceIte]; rw [sum_apply]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [s3DetShiftBlocks, (Finset.ne_of_mem_erase hk).symm, ↓reduceIte]
  change LinearMap.det ((ContinuousLinearMap.id ℝ (Config N) -
    (s3DetVelEmbed N).comp (s3DetDShift c Kε m t Zt)) : Config N →ₗ[ℝ] Config N) = _
  have h1 : ((ContinuousLinearMap.id ℝ (Config N) -
      (s3DetVelEmbed N).comp (s3DetDShift c Kε m t Zt)) : Config N →ₗ[ℝ] Config N) =
      1 - (s3DetVelEmbed N).toLinearMap ∘ₗ (s3DetDShift c Kε m t Zt).toLinearMap :=
    LinearMap.ext fun H => by simp
  rw [h1, s3Det_det_one_sub_comp_comm, hcomp]

/-- **The determinant half of `eq:det`** (rev3 L1029-1034): where every pair map is
differentiable and the row and column majorants are `≤ 1/4`, `det DS(Z̃) > 0` and
`|log det DS(Z̃) + ∑_{i ≠ k} div_{v_i} d_{ik}| ≤ 4 ∑_i (row_i)²`. -/
theorem s3Det_det_part (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Zt : Config N)
    (hdiff : ∀ i k, i ≠ k → DifferentiableAt ℝ
      (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Zt i, Zt k))
    (hrow : ∀ i, s3DetRow c Kε m t Zt i ≤ 1 / 4) (hcol : ∀ k, s3DetCol c Kε m t Zt k ≤ 1 / 4) :
    0 < (fderiv ℝ (shiftInverse c Kε m t) Zt).det ∧
      |Real.log (fderiv ℝ (shiftInverse c Kε m t) Zt).det +
          ∑ i, ∑ k ∈ Finset.univ.erase i,
            LinearMap.trace ℝ Pos (c.dvFst Kε N m t (Zt i) (Zt k)).toLinearMap| ≤
        4 * ∑ i, s3DetRow c Kε m t Zt i ^ 2 := by
  rw [s3Det_det_fderiv_shiftInverse c Kε m t Zt hdiff]
  obtain ⟨h1, h2⟩ := s3Det_logdet_blockMap_le (s3DetShiftBlocks c Kε m t Zt)
    (fun i => (s3Det_shiftBlocks_row c Kε m t Zt i).trans (hrow i))
    (fun k => (s3Det_shiftBlocks_col c Kε m t Zt k).trans (hcol k))
  refine ⟨h1, ?_⟩
  have htr : LinearMap.trace ℝ (Fin N → Pos) (s3DetBlockMap (s3DetShiftBlocks c Kε m t Zt)) =
      ∑ i, ∑ k ∈ Finset.univ.erase i,
        LinearMap.trace ℝ Pos (c.dvFst Kε N m t (Zt i) (Zt k)).toLinearMap := by
    rw [s3Det_trace_blockMap]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s3DetShiftBlocks, ↓reduceIte]
    rw [ContinuousLinearMap.toLinearMap_sum, map_sum]
  rw [← htr]
  refine h2.trans ?_
  have := s3Det_shiftBlocks_hs c Kε m t Zt
  linarith

/-! ### The density half -/

/-- Second-order Taylor bound: if `∇u` is `L`-Lipschitz at `v` then
`|u(v - d) - u(v) + ⟨∇u(v), d⟩| ≤ L |d|²`. -/
theorem s3Det_log_taylor {u : Pos → ℝ} (hu : Differentiable ℝ u) {L : ℝ} (hL0 : 0 ≤ L)
    (v d : Pos) (hL : ∀ w, ‖gradient u w - gradient u v‖ ≤ L * ‖w - v‖) :
    |u (v - d) - u v + inner ℝ (gradient u v) d| ≤ L * ‖d‖ ^ 2 := by
  have hF : ∀ w, HasFDerivAt (fun w => u w - inner ℝ (gradient u v) w)
      (InnerProductSpace.toDual ℝ Pos (gradient u w - gradient u v)) w := by
    intro w
    have h1 := (hu w).hasFDerivAt.sub ((innerSL ℝ (gradient u v)).hasFDerivAt (x := w))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    rw [sub_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
    congr 1
    exact (InnerProductSpace.toDual_symm_apply).symm
  have hb : ∀ w ∈ Metric.closedBall v ‖d‖,
      ‖InnerProductSpace.toDual ℝ Pos (gradient u w - gradient u v)‖ ≤ L * ‖d‖ := by
    intro w hw
    rw [LinearIsometryEquiv.norm_map]
    refine (hL w).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    simpa [dist_eq_norm] using hw
  have key := (convex_closedBall v ‖d‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ => (hF w).hasFDerivWithinAt) hb (Metric.mem_closedBall_self (norm_nonneg d))
    (by simp : v - d ∈ Metric.closedBall v ‖d‖)
  have e : (u (v - d) - inner ℝ (gradient u v) (v - d)) - (u v - inner ℝ (gradient u v) v) =
      u (v - d) - u v + inner ℝ (gradient u v) d := by
    rw [inner_sub_right]; ring
  rw [e, Real.norm_eq_abs] at key
  calc _ ≤ L * ‖d‖ * ‖v - d - v‖ := key
    _ = L * ‖d‖ ^ 2 := by rw [sub_sub_cancel_left, norm_neg]; ring

/-- **The density half of `eq:det`** (rev3 L1026-1028): with `ψ_t = ∇_v log g_t` `L`-Lipschitz in
`v`, `|∑_i [log g_t(S(Z̃)_i) - log g_t(z̃_i) + ψ_t(z̃_i)·d_i(Z̃)]| ≤ L ∑_i |d_i(Z̃)|²`. -/
theorem s3Det_density_part (c : AvgCtx) (Kε : Pos → Pos) (g : ℝ → Phase → ℝ) {N : ℕ}
    (m t Lψ : ℝ) (hL : 0 ≤ Lψ) (Zt : Config N)
    (hgd : ∀ x : Pos, Differentiable ℝ fun v : Pos => Real.log (g t (x, v)))
    (hψ : ∀ x v w : Pos, ‖score g t (x, w) - score g t (x, v)‖ ≤ Lψ * ‖w - v‖) :
    |∑ i, (Real.log (g t (shiftInverse c Kε m t Zt i)) - Real.log (g t (Zt i)) +
        inner ℝ (score g t (Zt i)) (velocityShift c Kε m t Zt i))| ≤
      Lψ * ∑ i, ‖velocityShift c Kε m t Zt i‖ ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact s3Det_log_taylor (u := fun v => Real.log (g t ((Zt i).1, v))) (hgd (Zt i).1) hL (Zt i).2
    (velocityShift c Kε m t Zt i) (fun w => hψ (Zt i).1 (Zt i).2 w)

/-! ### Estimates at the new points -/

/-- The integrand of `B_{ik}`, `J_{ik}` is nonnegative (copy of `ite_rpow_nonneg`, whose module
imports `Det.lean`). -/
theorem s3Det_ite_rpow_nonneg {ε K p : ℝ} (hε : 0 ≤ ε) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (if r ≤ K then (ε + r) ^ (-p) else 0) := by
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

/-- Comparison of the truncated kernel integrals along two paths at distance `≤ ε/4` (copy of
`ite_rpow_integral_le_enl`, whose module imports `Det.lean`). -/
theorem s3Det_ite_rpow_integral_le_enl {R R' : ℝ → Pos} (hR : Continuous R) (hR' : Continuous R')
    {ε m p : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (hεm : ε ≤ 16 * m) (hp : 0 ≤ p)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖R' s - R s‖ ≤ ε / 4) :
    ∫ s in (0 : ℝ)..m, (if ‖R' s‖ ≤ 4 * m then (ε + ‖R' s‖) ^ (-p) else 0) ≤
      (4 / 3) ^ p * ∫ s in (0 : ℝ)..m, (if ‖R s‖ ≤ 8 * m then (ε + ‖R s‖) ^ (-p) else 0) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hm
    (intervalIntegrable_ite_rpow hR' hε hp _ _)
    ((intervalIntegrable_ite_rpow hR hε hp _ _).const_mul _) fun s hs => ?_
  have hd' := hd s hs
  have h1 : ‖R s‖ ≤ ‖R' s‖ + ε / 4 := by
    have := norm_sub_norm_le (R s) (R' s)
    rw [norm_sub_rev] at this
    linarith
  have h2 : ‖R' s‖ ≤ ‖R s‖ + ε / 4 := by
    have := norm_sub_norm_le (R' s) (R s)
    linarith
  have hR0 := norm_nonneg (R s)
  have hR0' := norm_nonneg (R' s)
  by_cases h : ‖R' s‖ ≤ 4 * m
  · have h8 : ‖R s‖ ≤ 8 * m := by linarith
    simp only [h, h8, ite_true]
    have hlow : 3 / 4 * (ε + ‖R s‖) ≤ ε + ‖R' s‖ := by linarith
    have hpos : 0 < ε + ‖R s‖ := by positivity
    calc (ε + ‖R' s‖) ^ (-p) ≤ (3 / 4 * (ε + ‖R s‖)) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = (3 / 4) ^ (-p) * (ε + ‖R s‖) ^ (-p) := Real.mul_rpow (by norm_num) hpos.le
      _ = (4 / 3) ^ p * (ε + ‖R s‖) ^ (-p) := by
          congr 1
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
          norm_num
  · simp only [h, ite_false]
    exact mul_nonneg (by positivity) (s3Det_ite_rpow_nonneg hε.le _ hR0)

theorem s3Det_four_thirds_rpow_two : (4 / 3 : ℝ) ^ (2 : ℝ) ≤ 3 := by
  rw [Real.rpow_two]; norm_num

theorem s3Det_four_thirds_rpow_three : (4 / 3 : ℝ) ^ (3 : ℝ) ≤ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

/-- `B + J` of a pair is at most `3 (B^{enl} + J^{enl})` of a pair whose relative path is within
`ε/4` on `[0, m]` (copy of `AvgCtx.pair_le_three_enl`, whose module imports `Det.lean`). -/
theorem s3Det_pair_le_three_enl (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ)
    {m : ℝ} (hm : 0 < m) (hεm : ε ≤ 16 * m) (t : ℝ) (z y z' y' : Phase)
    (h1 : Continuous fun s : ℝ => c.relPos t (-s) z y)
    (h2 : Continuous fun s : ℝ => c.relPos t (-s) z' y')
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖c.relPos t (-s) z y - c.relPos t (-s) z' y'‖ ≤ ε / 4) :
    c.bPair Cb ε N m t z y + c.jPair Cb ε N m t z y ≤
      3 * (c.bPairEnl Cb ε N m t z' y' + c.jPairEnl Cb ε N m t z' y') := by
  have hB := s3Det_ite_rpow_integral_le_enl h2 h1 hε hm.le hεm (by norm_num : (0 : ℝ) ≤ 2) hd
  have hJ := s3Det_ite_rpow_integral_le_enl h2 h1 hε hm.le hεm (by norm_num : (0 : ℝ) ≤ 3) hd
  have hB0 : 0 ≤ ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z' y'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z' y'‖) ^ (-(2 : ℝ))
        else 0) :=
    intervalIntegral.integral_nonneg hm.le fun s _ => s3Det_ite_rpow_nonneg hε.le _ (norm_nonneg _)
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z' y'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z' y'‖) ^ (-(3 : ℝ))
        else 0) :=
    intervalIntegral.integral_nonneg hm.le fun s _ => s3Det_ite_rpow_nonneg hε.le _ (norm_nonneg _)
  have e1 : c.bPair Cb ε N m t z y ≤ 3 * c.bPairEnl Cb ε N m t z' y' := by
    unfold AvgCtx.bPair AvgCtx.bPairEnl
    have h3 := mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_right
      s3Det_four_thirds_rpow_two hB0)) (by positivity : (0 : ℝ) ≤ Cb / N)
    linarith
  have e2 : c.jPair Cb ε N m t z y ≤ 3 * c.jPairEnl Cb ε N m t z' y' := by
    unfold AvgCtx.jPair AvgCtx.jPairEnl
    have h3 := mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_right
      s3Det_four_thirds_rpow_three hJ0)) (by positivity : (0 : ℝ) ≤ Cb * m / N)
    linarith
  linarith

/-- `B^{enl}` is linear in the constant `C`. -/
theorem s3Det_bPairEnl_scale (c : AvgCtx) {Cb : ℝ} (hCb : 0 < Cb) (C' ε : ℝ) (N : ℕ) (m t : ℝ)
    (z z' : Phase) : c.bPairEnl C' ε N m t z z' = C' / Cb * c.bPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.bPairEnl
  rw [← mul_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hCb.ne']

/-- `J^{enl}` is linear in the constant `C`. -/
theorem s3Det_jPairEnl_scale (c : AvgCtx) {Cb : ℝ} (hCb : 0 < Cb) (C' ε : ℝ) (N : ℕ) (m t : ℝ)
    (z z' : Phase) : c.jPairEnl C' ε N m t z z' = C' / Cb * c.jPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.jPairEnl
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hCb.ne']

/-- `B^+_{ik}` is symmetric in the two points. -/
theorem s3Det_bPlusPair_symm (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    c.bPlusPair Cb ε N m t z z' = c.bPlusPair Cb ε N m t z' z := by
  have h : ∀ s, ‖c.relPos t (-s) z z'‖ = ‖c.relPos t (-s) z' z‖ := fun s => by
    unfold AvgCtx.relPos; exact norm_sub_rev _ _
  unfold AvgCtx.bPlusPair
  simp_rw [h]

/-- **Values and velocity derivatives at the new points** (rev3 L1033-1034, "the rows at `Z̃` are
controlled by the enlarged rows at `Z`"): for `z̃ = (x, ṽ)`, `z = (x, v)`, `|ṽ - v| ≤ η` (and the
same for the second point), `|d̃| + |∂_v d̃| + |∂_{v'} d̃| ≤ K (B^{enl} + J^{enl})(z, z')`. Route:
`shift_domination` at `(z̃, z̃')`, the paths move by `≤ 4 m η ≤ ε/4` (`relPos_disp`,
`m η ≤ L^{-c} ε`), `s3Det_pair_le_three_enl`. -/
theorem s3Det_pair_enl :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ Kd : ℝ, 0 ≤ Kd ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' zt zt' : Phase, zt.1 = z.1 → zt'.1 = z'.1 →
      ‖zt.2 - z.2‖ ≤ etaScale β N → ‖zt'.2 - z'.2‖ ≤ etaScale β N →
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t zt zt'‖ +
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dvFst Kε N (mLong β κ N) t
            zt zt'‖ +
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dvSnd Kε N (mLong β κ N) t
            zt zt'‖ ≤
        Kd * ((shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N)
            N (mLong β κ N) t z z' +
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPairEnl Cb (cutoffScale β N) N
            (mLong β κ N) t z z') := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Nr, Hr⟩ := relPos_disp ω T β c κ W n fin ϕ Cg hD χ
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow 16 hcL
  set C' : ℝ := max Cd Cb with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le hCb (le_max_right _ _)
  refine ⟨6 * (C' / Cb), by positivity, max (max Nd Nr) (max N₁ 1), ?_⟩
  intro f φ hsol N hN Kε hK t ht z z' zt zt' h1 h1' hη hη'
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNd, hNr⟩, hN1, hN1'⟩ := hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL0 : 0 < lScale N := Real.rpow_pos_of_pos hNp _
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  obtain ⟨hdv, hdd1, hdd2⟩ := Hd f φ hsol N hNd Kε hK t ht zt zt'
  have hb : ‖cx.dPair Kε N (mLong β κ N) t zt zt'‖ ≤
      cx.bPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' :=
    (le_add_of_nonneg_right (mul_nonneg hm.le (norm_nonneg _))).trans
      (hdv.trans (cx.bPair_mono (le_max_left _ _) hε.le N hm.le t zt zt'))
  have hj1 : ‖cx.dvFst Kε N (mLong β κ N) t zt zt'‖ ≤
      cx.jPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' :=
    (le_add_of_nonneg_right (mul_nonneg hm.le (norm_nonneg _))).trans
      (hdd1.trans (cx.jPair_mono (le_max_left _ _) hε.le N hm.le t zt zt'))
  have hj2 : ‖cx.dvSnd Kε N (mLong β κ N) t zt zt'‖ ≤
      cx.jPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' :=
    (le_add_of_nonneg_right (mul_nonneg hm.le (norm_nonneg _))).trans
      (hdd2.trans (cx.jPair_mono (le_max_left _ _) hε.le N hm.le t zt zt'))
  have hLc : lScale N ^ (-cL) ≤ 1 / 16 := by
    rw [Real.rpow_neg hL0.le, one_div]; exact inv_anti₀ (by norm_num) (hN₁ N hN1)
  have hmη : mLong β κ N * etaScale β N ≤ cutoffScale β N / 16 := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := HL N hN1'
    have := mul_le_mul_of_nonneg_right hLc hε.le
    linarith
  have hdisp : ∀ s ∈ Set.Icc (0 : ℝ) (mLong β κ N),
      ‖cx.relPos t (-s) zt zt' - cx.relPos t (-s) z z'‖ ≤ cutoffScale β N / 4 := by
    intro s hs
    have h := Hr f φ hsol N hNr t ht z.1 z'.1 zt.2 zt'.2 z.2 z'.2 s hs
    have e1 : zt = (z.1, zt.2) := Prod.ext h1 rfl
    have e2 : zt' = (z'.1, zt'.2) := Prod.ext h1' rfl
    have h3 : 2 * mLong β κ N * (‖zt.2 - z.2‖ + ‖zt'.2 - z'.2‖) ≤
        2 * mLong β κ N * (etaScale β N + etaScale β N) := by gcongr
    calc ‖cx.relPos t (-s) zt zt' - cx.relPos t (-s) z z'‖ =
          ‖cx.relPos t (-s) (z.1, zt.2) (z'.1, zt'.2) -
            cx.relPos t (-s) (z.1, z.2) (z'.1, z'.2)‖ := by rw [← e1, ← e2]
      _ ≤ 2 * mLong β κ N * (‖zt.2 - z.2‖ + ‖zt'.2 - z'.2‖) := h
      _ ≤ cutoffScale β N / 4 := by nlinarith
  have hεm : cutoffScale β N ≤ 16 * mLong β κ N := by
    have := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem hN1'
    linarith
  have hcmp := s3Det_pair_le_three_enl cx hC'0.le hε N hm hεm t zt zt' z z'
    (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t zt zt')
    (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z z') hdisp
  rw [s3Det_bPairEnl_scale cx hCb C', s3Det_jPairEnl_scale cx hCb C'] at hcmp
  have hb0 := (norm_nonneg _).trans hb
  have hj0 := (norm_nonneg _).trans hj1
  calc _ ≤ cx.bPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' +
        2 * cx.jPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' := by linarith
    _ ≤ 2 * (cx.bPair C' (cutoffScale β N) N (mLong β κ N) t zt zt' +
        cx.jPair C' (cutoffScale β N) N (mLong β κ N) t zt zt') := by linarith
    _ ≤ 2 * (3 * (C' / Cb * cx.bPairEnl Cb (cutoffScale β N) N (mLong β κ N) t z z' +
        C' / Cb * cx.jPairEnl Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by linarith
    _ = _ := by ring

/-- **Velocity derivatives at the new points by `B^+`** (rev3 L1011-1013, B.3.7): for
`|ṽ - v|, |ṽ' - v'| ≤ η`, `|∂_v d̃| + |∂_{v'} d̃| ≤ K (m/ε) B^+(z, z')`. Route:
`dPair_ball_lipschitz` on the ball of radius `ε/(64 m)` around `ṽ` (inside the ball of radius
`ε/(32 m)` around `v` since `η ≤ ε/(64 m)`), `norm_fderiv_le_of_lip_near`. -/
theorem s3Det_pair_ball :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ Kl : ℝ, 0 ≤ Kl ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' zt zt' : Phase, zt.1 = z.1 → zt'.1 = z'.1 →
      ‖zt.2 - z.2‖ ≤ etaScale β N → ‖zt'.2 - z'.2‖ ≤ etaScale β N →
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dvFst Kε N (mLong β κ N) t zt zt'‖ +
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dvSnd Kε N (mLong β κ N) t
            zt zt'‖ ≤
        Kl * (mLong β κ N / cutoffScale β N) *
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusPair Cb (cutoffScale β N) N
            (mLong β κ N) t z z' := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨K₂, hK₂, N₂, H₂⟩ := dPair_ball_lipschitz ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow 64 hcL
  refine ⟨2 * K₂, by positivity, max (max N₂ N₁) 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht z z' zt zt' h1 h1' hη hη'
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN2, hN1⟩, hN1'⟩ := hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hL0 : 0 < lScale N := Real.rpow_pos_of_pos hNp _
  have hLc : lScale N ^ (-cL) ≤ 1 / 64 := by
    rw [Real.rpow_neg hL0.le, one_div]; exact inv_anti₀ (by norm_num) (hN₁ N hN1)
  have hmη : mLong β κ N * etaScale β N ≤ cutoffScale β N / 64 := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := HL N hN1'
    have := mul_le_mul_of_nonneg_right hLc hε.le
    linarith
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hBp : 0 ≤ cx.bPlusPair Cb (cutoffScale β N) N (mLong β κ N) t z z' :=
    cx.bPlusPair_nonneg hχ hCb.le _ N hm.le t z z'
  set r : ℝ := cutoffScale β N / (64 * mLong β κ N) with hr
  have hr0 : 0 < r := by positivity
  have hηr : etaScale β N ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]; linarith
  have h2r : r + r = cutoffScale β N / (32 * mLong β κ N) := by
    rw [hr]; field_simp; ring
  have hball : ∀ (p : Phase) (w u : Pos), ‖w - u‖ ≤ r → ‖u - p.2‖ ≤ etaScale β N →
      ‖w - p.2‖ ≤ cutoffScale β N / (32 * mLong β κ N) := by
    intro p w u hwu hu
    calc ‖w - p.2‖ ≤ ‖w - u‖ + ‖u - p.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ r + r := add_le_add hwu (hu.trans hηr)
      _ = _ := h2r
  have h0r : ∀ u : Pos, ‖u - u‖ ≤ r := fun u => by rw [sub_self, norm_zero]; exact hr0.le
  obtain ⟨xt, vt⟩ := zt
  obtain ⟨xt', vt'⟩ := zt'
  simp only at h1 h1' hη hη'
  subst h1 h1'
  have hK0 : 0 ≤ K₂ * (mLong β κ N / cutoffScale β N) *
      cx.bPlusPair Cb (cutoffScale β N) N (mLong β κ N) t z z' := by positivity
  have hfst : ‖cx.dvFst Kε N (mLong β κ N) t (z.1, vt) (z'.1, vt')‖ ≤
      K₂ * (mLong β κ N / cutoffScale β N) *
        cx.bPlusPair Cb (cutoffScale β N) N (mLong β κ N) t z z' := by
    unfold AvgCtx.dvFst
    refine norm_fderiv_le_of_lip_near hr0 hK0 fun w hw => ?_
    have := H₂ f φ hsol N hN2 Kε hK t ht z z' w vt' vt vt' (hball z w vt hw hη)
      (hball z' vt' vt' (h0r _) hη') (hball z vt vt (h0r _) hη) (hball z' vt' vt' (h0r _) hη')
    simpa using this
  have hsnd : ‖cx.dvSnd Kε N (mLong β κ N) t (z.1, vt) (z'.1, vt')‖ ≤
      K₂ * (mLong β κ N / cutoffScale β N) *
        cx.bPlusPair Cb (cutoffScale β N) N (mLong β κ N) t z z' := by
    unfold AvgCtx.dvSnd
    refine norm_fderiv_le_of_lip_near hr0 hK0 fun w hw => ?_
    have := H₂ f φ hsol N hN2 Kε hK t ht z z' vt w vt vt' (hball z vt vt (h0r _) hη)
      (hball z' w vt' hw hη') (hball z vt vt (h0r _) hη) (hball z' vt' vt' (h0r _) hη')
    simpa using this
  linarith

/-- **The score is `C L^a`-Lipschitz in `v`** (`eq:score`, `|∇ψ_t| ≤ C_σ N^σ` with `σ = a/42`;
`referenceDensity_bounds`), and `log g_t(x, ·)` is differentiable (`g_t` positive, `C²`). -/
theorem s3Det_score_lip :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ a : ℝ, 0 < a → ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z) ∧
      (∀ x : Pos, Differentiable ℝ fun v : Pos =>
        Real.log (referenceDensity ϕ Cg W fin φ N t (x, v))) ∧
      ∀ x v w : Pos, ‖score (referenceDensity ϕ Cg W fin φ N) t (x, w) -
          score (referenceDensity ϕ Cg W fin φ N) t (x, v)‖ ≤ Cψ * lScale N ^ a * ‖w - v‖ := by
  intro ω T β c κ W n fin ϕ Cg hD a ha
  obtain ⟨C, Cσ, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  refine ⟨|Cσ (a / 42)|, abs_nonneg _, 2, ?_⟩
  intro f φ hsol N hN t ht
  obtain ⟨-, hψd, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hT := hD.time_pos
  obtain ⟨hC2, hpos, -, -, -, -, -, hsc, -⟩ := hRt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hpos, fun x v => ?_, fun x v w => ?_⟩
  · have hd : Differentiable ℝ (referenceDensity ϕ Cg W fin φ N t) :=
      hC2.differentiable (by norm_num)
    exact ((hd (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)).log
      (hpos _).ne'
  · set g := referenceDensity ϕ Cg W fin φ N with hg
    have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpow : (N : ℝ) ^ (a / 42) = lScale N ^ a := by
      rw [lScale, ← Real.rpow_mul hNp.le]; ring_nf
    have hdiffψ : ∀ z, DifferentiableAt ℝ (score g t) z := fun z => by
      have h0 := hψd t ⟨by linarith [ht.1], by linarith [ht.2]⟩ z
      have h1 := h0.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
      exact h1
    have hL0 : 0 ≤ lScale N ^ a := Real.rpow_nonneg (Real.rpow_nonneg hNp.le _) _
    have hbd : ∀ z, ‖fderiv ℝ (score g t) z‖ ≤ |Cσ (a / 42)| * lScale N ^ a := fun z => by
      have h := hsc (a / 42) (by positivity) z
      rw [hpow] at h
      calc ‖fderiv ℝ (score g t) z‖ ≤ Cσ (a / 42) * lScale N ^ a := by
            linarith [norm_nonneg (score g t z)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) hL0
    have key := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiffψ z)
      (fun z _ => hbd z) convex_univ (Set.mem_univ ((x, v) : Phase))
      (Set.mem_univ ((x, w) : Phase))
    have hn : ‖((x, w) : Phase) - (x, v)‖ = ‖w - v‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    rw [hn] at key
    exact key

/-! ### Parameter inequalities -/

/-- `K C L^σ x ≤ 1/16` for `x ≤ L^{-c}`, `σ ≤ c/2`, `L^{c/2} ≥ 16 K |C|`. -/
theorem s3Det_param_small {L x Kl C σ cL : ℝ} (hL : 1 ≤ L) (hKl : 0 ≤ Kl) (hx0 : 0 ≤ x)
    (hx : x ≤ L ^ (-cL)) (hσ : σ ≤ cL / 2) (hbig : 16 * Kl * |C| ≤ L ^ (cL / 2)) :
    Kl * (C * L ^ σ * x) ≤ 1 / 16 := by
  have hL0 : 0 < L := by linarith
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le σ
  have h1 : C * L ^ σ * x ≤ |C| * L ^ (-(cL / 2)) := by
    calc C * L ^ σ * x ≤ |C| * L ^ σ * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLσ) hx0
      _ ≤ |C| * L ^ σ * L ^ (-cL) :=
          mul_le_mul_of_nonneg_left hx (mul_nonneg (abs_nonneg C) hLσ)
      _ = |C| * L ^ (σ - cL) := by rw [mul_assoc, ← Real.rpow_add hL0, sub_eq_add_neg]
      _ ≤ |C| * L ^ (-(cL / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
            (abs_nonneg _)
  have hp : 0 < L ^ (cL / 2) := Real.rpow_pos_of_pos hL0 _
  have h2 : Kl * (|C| * L ^ (-(cL / 2))) ≤ 1 / 16 := by
    rw [Real.rpow_neg hL0.le, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  exact (mul_le_mul_of_nonneg_left h1 hKl).trans h2

/-- `(A L^{c/2} + 4) K² S ≤ δ p` for `S ≤ L^{-c} p`, `L^{c/2} ≥ (A + 4) K²/δ`. -/
theorem s3Det_param_final {L p A K δ c₀ S : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hS0 : 0 ≤ S) (hS : S ≤ L ^ (-c₀) * p)
    (hbig : (A + 4) * K ^ 2 / δ ≤ L ^ (c₀ / 2)) :
    (A * L ^ (c₀ / 2) + 4) * (K ^ 2 * S) ≤ δ * p := by
  have hL0 : 0 < L := by linarith
  set q := L ^ (c₀ / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hL0 _
  have e : L ^ (-c₀) = q⁻¹ * q⁻¹ := by
    rw [hq, ← mul_inv, ← Real.rpow_add hL0, Real.rpow_neg hL0.le]; ring_nf
  have hX : (A + 4) * K ^ 2 ≤ δ * q := by
    rw [div_le_iff₀ hδ] at hbig; linarith
  have hSq : S ≤ q⁻¹ * q⁻¹ * p := by rw [← e]; exact hS
  have hK : 0 ≤ (A + 4) * K ^ 2 := mul_nonneg (by linarith) (sq_nonneg K)
  have hqge : 1 ≤ q := Real.one_le_rpow hL (by positivity)
  have h1 : A * q + 4 ≤ (A + 4) * q := by nlinarith
  calc (A * q + 4) * (K ^ 2 * S) ≤ ((A + 4) * q) * (K ^ 2 * S) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg K) hS0)
    _ = (A + 4) * K ^ 2 * q * S := by ring
    _ ≤ (A + 4) * K ^ 2 * q * (q⁻¹ * q⁻¹ * p) :=
        mul_le_mul_of_nonneg_left hSq (mul_nonneg hK hq0.le)
    _ = (A + 4) * K ^ 2 * q⁻¹ * p := by field_simp
    _ ≤ δ * q * q⁻¹ * p := by
        gcongr
    _ = δ * p := by field_simp

end CoulombCutoff
