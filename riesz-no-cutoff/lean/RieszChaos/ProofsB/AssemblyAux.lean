module

public import RieszChaos.ProofsB.GaussianLossAssembly
public import RieszChaos.ProofsB.SmallTimeTubes
public import RieszChaos.Loss.PathLossGaussianSupport
public import RieszChaos.Proofs.TbGram3
public import RieszChaos.ProofsB.GaussianEmpiricalMoments
public import RieszChaos.ProofsB.GaussianCLTOperator
public import Mathlib.Analysis.Matrix.Normed

/-!
# Auxiliary estimates for the Gaussian path-loss headline assembly
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- The test-size sequence `m = floor N^{1/500}` used in the path-loss proof,
clamped at `2`. -/
noncomputable def gaussianHeadlineM (N : ℕ) : ℕ :=
  max 2 ⌊((N : ℝ) ^ (1 / 500 : ℝ))⌋₊

lemma gaussianHeadlineM_ge_two (N : ℕ) : 2 ≤ gaussianHeadlineM N :=
  le_max_left _ _

lemma gaussianHeadlineM_cast (N : ℕ) :
    (gaussianHeadlineM N : ℝ) =
      max (2 : ℝ) ((⌊((N : ℝ) ^ (1 / 500 : ℝ))⌋₊ : ℕ) : ℝ) := by
  unfold gaussianHeadlineM
  rw [Nat.cast_max]
  norm_num

lemma gaussianHeadlineM_le_rpow {N : ℕ} (hN : 1 ≤ N)
    (h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ)) :
    (gaussianHeadlineM N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 0 ≤ N by omega)
  have hfloor : ((⌊((N : ℝ) ^ (1 / 500 : ℝ))⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
    Nat.floor_le (by positivity)
  rw [gaussianHeadlineM, Nat.cast_max]
  exact max_le_iff.mpr ⟨h2, hfloor⟩

lemma gaussianHeadlineM_le_max {N : ℕ} (hN : 1 ≤ N) :
    (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hfloor : ((⌊((N : ℝ) ^ (1 / 500 : ℝ))⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
    Nat.floor_le (by positivity)
  rw [gaussianHeadlineM, Nat.cast_max]
  exact max_le_max le_rfl hfloor

/-- The tube data packaged for reuse. -/
structure GaussianTubeData {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)] where
  m0 : ℕ
  c : ℝ
  tStar : ℝ
  C6 : ℝ
  Cj : ℕ → ℝ
  hm0 : 2 ≤ m0
  hc : 0 < c
  htStar : 0 < tStar
  htStarT : tStar ≤ T
  hstart : smallTubeStart m0 ≤ tStar
  hC6 : 0 < C6
  hCj : ∀ j : ℕ, 0 < Cj j
  family : ∀ m : ℕ, m0 ≤ m →
    ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
      (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
      (l : ℝ) ≤ C6 * (m : ℝ) ^ 6 ∧
      Orthonormal ℝ
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
      (∀ j : ℕ, ∀ a : Fin l,
        tubeCbNorm j (φ a) ≤ ENNReal.ofReal (Cj j * (m : ℝ) ^ (3 + j))) ∧
      ∀ (choice : TubeOperatorChoice) (t : ℝ),
        smallTubeStart m ≤ t → t ≤ tStar →
        c * t * Real.log (m : ℝ) ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
            (fun a : Fin l =>
              centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))

theorem exists_gaussianTubeData {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Nonempty (GaussianTubeData D) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨m0, c, tStar, C6, Cj, hm0, hc, htStar, htStarT, hstart, hC6, hCj, hfam⟩ :=
    lemma_tubes_smallTime_proof hbase D
  exact ⟨⟨m0, c, tStar, C6, Cj, hm0, hc, htStar, htStarT, hstart, hC6, hCj, hfam⟩⟩

/-- A tube family at `m` also gives the real `C_b^3` and `C_b^1` bounds needed
by the quadratic-loss and pathwise-comparison estimates. -/
lemma gaussianTubeData_family_bounds {T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedPropagatorData 2 T f} [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) {m : ℕ} (hm : Gd.m0 ≤ m) :
    ∃ (l : ℕ) (φ : Fin l → Phase → ℝ)
      (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
      (l : ℝ) ≤ Gd.C6 * (m : ℝ) ^ 6 ∧
      Orthonormal ℝ
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) ∧
      (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (m : ℝ) ^ 6)) ∧
      (∀ a : Fin l, IsCbOneBound (φ a) (2 * (Gd.Cj 1 * (m : ℝ) ^ 4))) ∧
      (∀ (choice : TubeOperatorChoice) (t : ℝ),
        smallTubeStart m ≤ t → t ≤ Gd.tStar →
        Gd.c * t * Real.log (m : ℝ) ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t)
            (fun a : Fin l =>
              centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))) := by
  obtain ⟨l, φ, hφ, hl, horth, hcb, hlow⟩ := Gd.family m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have hpos : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans Gd.hm0 hm)
    exact_mod_cast hpos
  have hpowpos : ∀ j : ℕ, 0 < (m : ℝ) ^ (3 + j) := fun j => pow_pos hmpos _
  have hcb3 : ∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (m : ℝ) ^ 6) := by
    intro a
    have hB : 0 ≤ Gd.Cj 3 * (m : ℝ) ^ 6 :=
      mul_nonneg (le_of_lt (Gd.hCj 3)) (pow_nonneg hmpos.le 6)
    have hnorm := hcb 3 a
    simpa [show (3 : ℕ) + 3 = 6 by norm_num] using
      tb_isCbBound_of_tubeCbNorm (j := 3) (B := Gd.Cj 3 * (m : ℝ) ^ 6) hB
        (hφ a).smoothBounded.contDiff hnorm
  have hcb1 : ∀ a : Fin l, IsCbOneBound (φ a) (2 * (Gd.Cj 1 * (m : ℝ) ^ 4)) := by
    intro a
    have hB : 0 ≤ Gd.Cj 1 * (m : ℝ) ^ 4 :=
      mul_nonneg (le_of_lt (Gd.hCj 1)) (pow_nonneg hmpos.le 4)
    have hnorm := hcb 1 a
    have h1bound : IsCbBound 1 (φ a) (Gd.Cj 1 * (m : ℝ) ^ 4) := by
      simpa [show (1 : ℕ) + 3 = 4 by norm_num] using
        tb_isCbBound_of_tubeCbNorm (j := 1) (B := Gd.Cj 1 * (m : ℝ) ^ 4) hB
          (hφ a).smoothBounded.contDiff hnorm
    refine ⟨by positivity, h1bound.contDiff.of_le (by simp), ?_⟩
    intro z
    have h0 := h1bound.bound 0 (by norm_num : 0 ≤ 1) z
    have h1 := h1bound.bound 1 (by norm_num : 1 ≤ 1) z
    have h0' : |φ a z| ≤ Gd.Cj 1 * (m : ℝ) ^ 4 := by
      simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h0
    have h1' : ‖fderiv ℝ (φ a) z‖ ≤ Gd.Cj 1 * (m : ℝ) ^ 4 := by
      rw [← norm_iteratedFDeriv_one]
      exact h1
    linarith [abs_nonneg (φ a z), norm_nonneg (fderiv ℝ (φ a) z)]
  exact ⟨l, φ, hφ, hl, horth, hcb3, hcb1, hlow⟩

/-- Absolute difference of the Gaussian quadratic form under a change of
the vector. -/
lemma abs_gaussPLQuadraticForm_sub_le {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (x y : Fin l → ℝ) :
    |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| ≤
      ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ *
        (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) := by
  let vx : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 x
  let vy : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 y
  let L : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B
  have hL : ∀ z : EuclideanSpace ℝ (Fin l), ‖L z‖ ≤ ‖B‖ * ‖z‖ :=
    fun z => RieszChaos.PathLossMixture.toEuclideanCLM_norm_le_of_matrix_norm B z
  have hpx : gaussPLQuadraticForm B x = RieszChaos.PathLossMixture.matQuad B vx - B.trace := by
    rw [gaussPLQuadraticForm_eq_euclidQuad]
    exact RieszChaos.PathLossMixture.euclidQuad_eq_matQuad_sub_trace B vx
  have hpy : gaussPLQuadraticForm B y = RieszChaos.PathLossMixture.matQuad B vy - B.trace := by
    rw [gaussPLQuadraticForm_eq_euclidQuad]
    exact RieszChaos.PathLossMixture.euclidQuad_eq_matQuad_sub_trace B vy
  have hmat : RieszChaos.PathLossMixture.matQuad B vx - RieszChaos.PathLossMixture.matQuad B vy =
      ⟪vx - vy, L vx⟫_ℝ + ⟪vy, L (vx - vy)⟫_ℝ := by
    unfold RieszChaos.PathLossMixture.matQuad L
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hstep : |RieszChaos.PathLossMixture.matQuad B vx - RieszChaos.PathLossMixture.matQuad B vy| ≤
      ‖vx - vy‖ * (‖B‖ * ‖vx‖) + ‖vy‖ * (‖B‖ * ‖vx - vy‖) := by
    rw [hmat]
    calc |⟪vx - vy, L vx⟫_ℝ + ⟪vy, L (vx - vy)⟫_ℝ|
        ≤ |⟪vx - vy, L vx⟫_ℝ| + |⟪vy, L (vx - vy)⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖vx - vy‖ * ‖L vx‖ + ‖vy‖ * ‖L (vx - vy)‖ := by
            exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ ‖vx - vy‖ * (‖B‖ * ‖vx‖) + ‖vy‖ * (‖B‖ * ‖vx - vy‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (hL vx) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hL (vx - vy)) (norm_nonneg _))
  have hdiff : gaussPLQuadraticForm B x - gaussPLQuadraticForm B y =
      RieszChaos.PathLossMixture.matQuad B vx - RieszChaos.PathLossMixture.matQuad B vy := by rw [hpx, hpy]; ring
  rw [hdiff]
  calc |RieszChaos.PathLossMixture.matQuad B vx - RieszChaos.PathLossMixture.matQuad B vy|
      ≤ ‖B‖ * ‖vx - vy‖ * ‖vx‖ + ‖B‖ * ‖vx - vy‖ * ‖vy‖ := by
        calc |RieszChaos.PathLossMixture.matQuad B vx - RieszChaos.PathLossMixture.matQuad B vy|
            ≤ ‖vx - vy‖ * (‖B‖ * ‖vx‖) + ‖vy‖ * (‖B‖ * ‖vx - vy‖) := hstep
          _ = ‖B‖ * ‖vx - vy‖ * ‖vx‖ + ‖B‖ * ‖vx - vy‖ * ‖vy‖ := by ring
    _ = ‖B‖ * ‖vx - vy‖ * (‖vx‖ + ‖vy‖) := by ring

/-- The Euclidean norm of a vector is at most the sum of the absolute values
of its coordinates. -/
lemma euclid_norm_toLp_le_sum_abs {l : ℕ} (x : Fin l → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ ∑ a : Fin l, |x a| := by
  have h := euc_norm_le_sum_abs_coord (WithLp.toLp 2 x)
  simpa using h

/-- Pointwise comparison of the quadratic form when the vector difference is
small and the comparison vector is not too large. -/
lemma gaussPLQuadraticForm_close {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) {MB : ℝ} (hBnorm : ‖B‖ ≤ MB) (hMB0 : 0 ≤ MB)
    {x y : Fin l → ℝ} {ρ Ybound S : ℝ}
    (hρ0 : 0 ≤ ρ) (hY0 : 0 ≤ Ybound) (hS1 : 1 ≤ S)
    (hsum : ∑ a : Fin l, |x a - y a| ≤ ρ)
    (hy : ‖WithLp.toLp 2 y‖ ≤ Ybound)
    (hsmall : MB * ρ * (2 * Ybound + ρ) < S / 3) :
    |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| < S / 3 := by
  have hdx : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ ρ := by
    have heq : WithLp.toLp 2 x - WithLp.toLp 2 y = WithLp.toLp 2 (x - y) := by
      apply WithLp.ofLp_injective
      simp
    rw [heq]
    exact (euclid_norm_toLp_le_sum_abs (x - y)).trans (by simpa [Pi.sub_apply] using hsum)
  have hx : ‖WithLp.toLp 2 x‖ ≤ Ybound + ρ := by
    have htri : WithLp.toLp 2 x = (WithLp.toLp 2 x - WithLp.toLp 2 y) + WithLp.toLp 2 y := by abel
    rw [htri]
    have hadd := add_le_add hdx hy
    linarith [norm_add_le (WithLp.toLp 2 x - WithLp.toLp 2 y) (WithLp.toLp 2 y)]
  have hle := abs_gaussPLQuadraticForm_sub_le B x y
  have hBnonneg : 0 ≤ ‖B‖ := norm_nonneg _
  have hMBle : ‖B‖ ≤ MB := hBnorm
  have hprod1 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ *
      (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) ≤
      MB * ρ * (2 * Ybound + ρ) := by
    have hdx0 : 0 ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := norm_nonneg _
    have hsum0 : 0 ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ := by positivity
    have hsumle : ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ ≤ 2 * Ybound + ρ := by
      have := add_le_add hx hy
      linarith
    have h1 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ MB * ρ :=
      mul_le_mul hMBle hdx hdx0 hMB0
    have h2 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ *
        (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) ≤
        (MB * ρ) * (2 * Ybound + ρ) :=
      mul_le_mul h1 hsumle hsum0 (mul_nonneg hMB0 hρ0)
    simpa [mul_assoc] using h2
  exact lt_of_le_of_lt (hle.trans hprod1) hsmall


lemma eventually_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
  have hlit : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ δ :=
    isLittleO_log_rpow_atTop hδ
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ δ := by
    filter_upwards [hlit.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow : 0 ≤ x ^ δ := Real.rpow_nonneg (by linarith) δ
    rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs, abs_of_nonneg hpow] at hx
    linarith
  exact (tendsto_natCast_atTop_atTop).eventually hev

lemma eventually_log_gaussianHeadlineM_ge :
    ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) / 1000 ≤ Real.log (gaussianHeadlineM N : ℝ) := by
  have htend_y : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop
  have hy4 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    htend_y.eventually (eventually_ge_atTop 4)
  filter_upwards [hy4, eventually_ge_atTop (1 : ℕ)] with N hy hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let y : ℝ := (N : ℝ) ^ (1 / 1000 : ℝ)
  let x : ℝ := (N : ℝ) ^ (1 / 500 : ℝ)
  have hx_eq : x = y ^ 2 := by
    dsimp [x, y]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 1000 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
    congr 1; norm_num
  have hx_ge : x ≥ 4 * y := by
    rw [hx_eq]
    dsimp [y] at hy ⊢
    nlinarith [hy, sq_nonneg ((N : ℝ) ^ (1 / 1000 : ℝ))]
  have hx_ge1 : x ≥ 2 := by nlinarith [hy]
  have hfloor : x - 1 < ((⌊x⌋₊ : ℕ) : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hfloor_ge : x / 2 ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by linarith
  have hm_cast : (gaussianHeadlineM N : ℝ) =
      max (2 : ℝ) ((⌊x⌋₊ : ℕ) : ℝ) := by
    simpa [x] using gaussianHeadlineM_cast N
  have hm_ge : y ≤ (gaussianHeadlineM N : ℝ) := by
    rw [hm_cast]
    exact le_trans (by nlinarith : y ≤ x / 2) (le_trans hfloor_ge (le_max_right _ _))
  have hmpos : (0 : ℝ) < (gaussianHeadlineM N : ℝ) := by
    have : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
      rw [hm_cast]; exact le_max_left _ _
    linarith
  have hylog : Real.log y = Real.log (N : ℝ) / 1000 := by
    dsimp [y]
    rw [Real.log_rpow hNpos]
    ring
  calc Real.log (N : ℝ) / 1000 = Real.log y := hylog.symm
    _ ≤ Real.log (gaussianHeadlineM N : ℝ) :=
      Real.log_le_log (by dsimp [y]; exact Real.rpow_pos_of_pos hNpos _) hm_ge

lemma eventually_gaussianHeadlineM_ge (m0 : ℕ) :
    ∀ᶠ N : ℕ in atTop, m0 ≤ gaussianHeadlineM N := by
  have htend_y : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp tendsto_natCast_atTop_atTop
  have hy : ∀ᶠ N : ℕ in atTop,
      max (4 : ℝ) (m0 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
    htend_y.eventually (eventually_ge_atTop (max 4 (m0 : ℝ)))
  filter_upwards [eventually_log_gaussianHeadlineM_ge, hy, eventually_ge_atTop (1 : ℕ)]
    with N hlog hyN hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2 : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    have := gaussianHeadlineM_cast N
    rw [this]; exact le_max_left _ _
  have hmpos : (0 : ℝ) < (gaussianHeadlineM N : ℝ) := by linarith
  by_cases hm0 : m0 = 0
  · subst hm0; exact Nat.cast_nonneg _
  have hm0posR : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  let y : ℝ := (N : ℝ) ^ (1 / 1000 : ℝ)
  have hlogy_eq : Real.log y = Real.log (N : ℝ) / 1000 := by
    dsimp [y]; rw [Real.log_rpow hNpos]; ring
  have hy_m0 : (m0 : ℝ) ≤ y := by dsimp [y]; exact le_trans (le_max_right _ _) hyN
  have hlogy_ge : Real.log (m0 : ℝ) ≤ Real.log y := Real.log_le_log hm0posR hy_m0
  have hlogm_ge : Real.log (m0 : ℝ) ≤ Real.log (gaussianHeadlineM N : ℝ) := by
    rw [hlogy_eq] at hlogy_ge
    linarith
  have hexp := Real.exp_le_exp.mpr hlogm_ge
  have hexp' : (m0 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    simpa [Real.exp_log hm0posR, Real.exp_log hmpos] using hexp
  exact_mod_cast hexp'

lemma eventually_smallTime_arith {γ K0 c : ℝ} (hγ0 : 0 ≤ γ) (hγle : γ ≤ 1 / 1000)
    (hc : 0 < c) (hK0 : 0 < K0) :
    ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, K0 / (c * Real.log (N : ℝ)) ≤ t → 0 < t →
        ((gaussianHeadlineM N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
  have hlogN_ge : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
    exact h
  have hlog_le : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
    eventually_log_le_rpow (by norm_num)
  have hm_rpow : ∀ᶠ N : ℕ in atTop,
      (gaussianHeadlineM N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
    have h2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
      have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
        tendsto_natCast_atTop_atTop
      exact ht.eventually (eventually_ge_atTop 2)
    filter_upwards [h2, eventually_ge_atTop (1 : ℕ)] with N h2N hN
    exact gaussianHeadlineM_le_rpow hN h2N
  have hA_tend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 20 : ℝ))
    exact hpow.comp tendsto_natCast_atTop_atTop
  have hA : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 20 : ℝ)) ≤ K0 / c :=
    hA_tend.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hlogN_ge, hlog_le, hm_rpow, hA, eventually_ge_atTop (1 : ℕ)] with N
    hlogN hlog_le_N hmN hAN hN1
  intro t ht htp
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlogN
  -- upper bound the left side
  have hleft : (gaussianHeadlineM N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hm_nn : 0 ≤ (gaussianHeadlineM N : ℝ) := Nat.cast_nonneg _
    have hsq : ((gaussianHeadlineM N : ℝ) ^ 2) ≤ ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hm_nn hmN 2
    have hNpow_sq : ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 250 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 500 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      congr 1; norm_num
    have h1 : (gaussianHeadlineM N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 250 : ℝ) := by
      rw [hNpow_sq] at hsq
      exact hsq
    have h2 : (N : ℝ) ^ (1 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (-(62 : ℝ) / 125) := by
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    have h3 : (N : ℝ) ^ (-(62 : ℝ) / 125) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    calc (gaussianHeadlineM N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (N : ℝ) ^ (1 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-(62 : ℝ) / 125) := h2
      _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := h3
  -- lower bound the right side
  have ht_ge : K0 / (c * Real.log (N : ℝ)) ≤ t := ht
  have hlog_rpow : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := hlog_le_N
  have hLinv : (N : ℝ) ^ (-(1 / 300 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    have hpow_log : (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤
        ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hLpos.le hlog_rpow (by norm_num)
    have hN1300 : ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (1 / 3 : ℝ) =
        (N : ℝ) ^ (1 / 300 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le]; congr 1; norm_num
    have h1 : 0 < (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hpow_log' : (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 300 : ℝ) := by
      calc (Real.log (N : ℝ)) ^ (1 / 3 : ℝ)
          ≤ ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (1 / 3 : ℝ) := hpow_log
        _ = (N : ℝ) ^ (1 / 300 : ℝ) := hN1300
    have hinv := one_div_le_one_div_of_le h1 hpow_log'
    simpa only [Real.rpow_neg hNpos.le, Real.rpow_neg hLpos.le, one_div] using hinv
  have hdiv_eq : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / Real.log (N : ℝ) =
      (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := by
    have hpow : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) =
        Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      calc (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
          = (Real.log (N : ℝ)) ^ ((1 : ℝ) + (-(1 / 3 : ℝ))) := by
              congr 1; norm_num
        _ = (Real.log (N : ℝ)) ^ (1 : ℝ) *
              (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := Real.rpow_add hLpos _ _
        _ = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ)) := by
              rw [Real.rpow_one]
    rw [hpow]
    field_simp [hLpos.ne']
  have hRHS_ge : (K0 / c) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300) ≤
      t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    have hNepos : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) := Real.rpow_nonneg hNpos.le _
    have ht' : K0 / (c * Real.log (N : ℝ)) =
        (K0 / c) / Real.log (N : ℝ) := by field_simp
    calc (K0 / c) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300)
        = (K0 / c) * ((N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (N : ℝ) ^ (-(1 / 300 : ℝ))) := by
          rw [show -(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300 =
              (-(1 / 6 : ℝ) + 2 * γ / 3) + (-(1 / 300 : ℝ)) by ring,
            Real.rpow_add hNpos]
      _ ≤ (K0 / c) * ((N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLinv hNepos) (by positivity)
      _ = (K0 / c) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            ((Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / Real.log (N : ℝ)) := by
          rw [hdiv_eq]; ring
      _ = ((K0 / c) / Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          field_simp [hLpos.ne']
      _ ≤ t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have ht_eq : K0 / (c * Real.log (N : ℝ)) = (K0 / c) / Real.log (N : ℝ) := by
            field_simp
          have hcoef : (K0 / c) / Real.log (N : ℝ) ≤ t := ht_eq ▸ ht
          have hterm : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
            mul_nonneg hNepos (Real.rpow_nonneg hLpos.le _)
          calc ((K0 / c) / Real.log (N : ℝ)) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
              = ((K0 / c) / Real.log (N : ℝ)) *
                  ((N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
            _ ≤ t * ((N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoef hterm
            _ = t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by ring
  have hexp_ge : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      (K0 / c) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300) := by
    have hexp : (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300) ≥ -(1 / 5 : ℝ) := by
      nlinarith
    have hpow_ge : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hexp
    have hsplit : (N : ℝ) ^ (-(1 / 4 : ℝ)) =
        (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num
    calc (N : ℝ) ^ (-(1 / 4 : ℝ))
        = (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) ^ (-(1 / 20 : ℝ)) := hsplit
      _ ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) * (K0 / c) :=
          mul_le_mul_of_nonneg_left hAN (Real.rpow_nonneg hNpos.le _)
      _ = (K0 / c) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
      _ ≤ (K0 / c) * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3 - 1 / 300) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  exact le_trans hleft (le_trans hexp_ge hRHS_ge)


lemma measurable_gaussPLVectorX_any {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {l : ℕ} {τ : ℝ}
    (hτ : τ ∈ profileTimeInterval T) (N : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (fun Z : Config N => gaussPLVectorX D.Φ τ φ Z) := by
  rw [measurable_pi_iff]
  intro a
  have hφcont : Continuous (φ a) := (hφ a).smoothBounded.contDiff.continuous
  have hcoord : (fun Z : Config N => gaussPLVectorX D.Φ τ φ Z a) =
      fun Z => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N, φ a (D.Φ 0 τ (Z i)) := by
    funext Z
    simp only [gaussPLVectorX, pulledBackEmpiricalField, empiricalField_eq_sum,
      vlasovPullback, backwardCharacteristic]
  rw [hcoord]
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (hφcont.comp (continuous_backwardChar_mem D hτ)).measurable |>.comp
    (measurable_pi_apply i)

lemma measurable_gaussPLVectorY_any {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (N : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (fun Z0 : Config N => gaussPLVectorY D τ φ hφ Z0) := by
  rw [measurable_pi_iff]
  intro a
  have hcoord : (fun Z0 : Config N => gaussPLVectorY D τ φ hφ Z0 a) =
      fun Z0 => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N,
          ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
              (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
                Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) (Z0 i)) := by
    funext Z0
    simp only [gaussPLVectorY, empiricalField_eq_sum]
  rw [hcoord]
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (AEEqFun.measurable _).comp (measurable_pi_apply i)

lemma measurable_gaussPLQuadraticForm {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    {α : Type*} [MeasurableSpace α] {g : α → Fin l → ℝ}
    (hg : Measurable g) :
    Measurable (fun x : α => gaussPLQuadraticForm B (g x)) := by
  have hquad : Measurable (fun v : EuclideanSpace ℝ (Fin l) =>
      ProofsB.euclidQuad B v) := ProofsB.measurable_euclidQuad B
  have hto : Measurable (fun x : α => WithLp.toLp 2 (g x)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp hg
  have hcomp := hquad.comp hto
  have hfun : (fun x : α => gaussPLQuadraticForm B (g x)) =
      fun x => ProofsB.euclidQuad B (WithLp.toLp 2 (g x)) := by
    funext x
    exact gaussPLQuadraticForm_eq_euclidQuad B (g x)
  rw [hfun]
  exact hcomp

end

end RieszChaos
