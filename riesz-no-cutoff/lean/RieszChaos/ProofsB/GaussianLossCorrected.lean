module

public import RieszChaos.ProofsB.GaussianLossMain
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.ProofsB.M3BackwardIdentity
public import RieszChaos.ProofsB.GaussianSumInvariance
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Corrected empirical-to-Gaussian quadratic-loss predicate and helpers

The literal `GaussianQuadraticLossBound` quantifies the backward characteristic
`Φ` independently of the propagator data `D` and imposes no bound on the size
`l` of the test family.  Both omissions are genuine: the `X`-law identity is
stated for `D.Φ`, and without a bound on `l` the sixth-moment factor `l^3` in
the cubic replacement estimate can dominate every power of `N`.

This module leaves the literal predicate unchanged.  It records a separately
named corrected predicate with three explicit additional hypotheses

* `IsProbabilityMeasure (vlasovMeasure f 0)`,
* `Φ = D.Φ`,
* `(l : ℝ) ≤ C6 * (m N : ℝ)^6` for every test family,

and it collects the reusable estimates needed by the assembly
(`yVec` sixth moment from the backward representative, the operator-norm bound
`‖B‖ ≤ √(tr B²)`, the energy bound from the eigenvalue bound, and the
elementary arithmetic bound on `quadraticReplaceError`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

/-- Corrected version of `GaussianQuadraticLossBound`: the literal predicate
plus the probability of `f_0`, the identification `Φ = D.Φ`, and the
test-family size bound `l ≤ C6 * (m N)^6`. -/
def GaussianQuadraticLossBoundCorrected {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact IsProbabilityMeasure (vlasovMeasure f 0) ∧ Φ = D.Φ ∧
    ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)) →
        (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        c0 * τ * Real.log (m N : ℝ) ≤ S → 1 ≤ S →
        (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f (fun _ => 0) N .gaussian τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX Φ τ φ Z) > S / 3} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                gaussPLQuadraticForm B
                  (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ))

lemma cbBound_nonneg {φ : Phase → ℝ} {C : ℝ} (h : IsCbBound 3 φ C) : 0 ≤ C := by
  obtain ⟨z0⟩ : Nonempty Phase := inferInstance
  have h0 := h.bound 0 (by omega) z0
  have h0' : |φ z0| ≤ C := by simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h0
  exact le_trans (abs_nonneg _) h0'

lemma cbOne_of_cbBound3 {φ : Phase → ℝ} {C : ℝ} (h : IsCbBound 3 φ C) :
    IsCbOneBound φ (2 * C) := by
  have hC := cbBound_nonneg h
  refine ⟨by linarith, h.contDiff.of_le (by simp), ?_⟩
  intro z
  have h0 := h.bound 0 (by omega) z
  have h1 := h.bound 1 (by omega) z
  have h0' : |φ z| ≤ C := by simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h0
  have h1' : ‖fderiv ℝ φ z‖ ≤ C := by
    rw [← norm_iteratedFDeriv_one]
    exact h1
  linarith

/-- The `X`-law forces `l ≥ 1` whenever the matrix energy is at least one. -/
lemma one_le_of_one_le_gaussPLMatrixEnergy {l : ℕ} {B : Matrix (Fin l) (Fin l) ℝ}
    (hS1 : 1 ≤ gaussPLMatrixEnergy B) : 1 ≤ l := by
  by_contra h
  have hl : l = 0 := by omega
  subst hl
  simp [gaussPLMatrixEnergy] at hS1
  norm_num at hS1

/-- Operator norm of a matrix on Euclidean space is at most the square root of
its entry-square sum (the Frobenius bound). -/
lemma opNorm_toEuclideanCLM_le_sqrt_energy {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ ≤
      Real.sqrt (∑ a : Fin l, ∑ b : Fin l, (B a b) ^ 2) := by
  calc ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
      = (open scoped Matrix.Norms.L2Operator in ‖B‖) := Matrix.l2_opNorm_toEuclideanCLM B
    _ ≤ (open scoped Matrix.Norms.Frobenius in ‖B‖) := Matrix.l2_opNorm_le_frobenius_norm B
    _ = (∑ a : Fin l, ∑ b : Fin l, ‖B a b‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Matrix.frobenius_norm_def B
    _ = Real.sqrt (∑ a : Fin l, ∑ b : Fin l, (B a b) ^ 2) := by
          rw [Real.sqrt_eq_rpow]
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The tube matrix energy is controlled by the number of tests and the
eigenvalue bound. -/
lemma energy_le_mul_eigen_bound {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    {MB : ℝ} (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB) :
    gaussPLMatrixEnergy B ≤ (l : ℝ) * MB ^ 2 := by
  unfold gaussPLMatrixEnergy
  rw [← PathLossMixture.sum_eigen_sq_eq_frobenius B hB]
  calc ∑ i : Fin l, (hB.eigenvalues i) ^ 2
      ≤ ∑ _i : Fin l, MB ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hMB i
        have hsq : (hB.eigenvalues i) ^ 2 = |hB.eigenvalues i| ^ 2 := by
          rw [sq_abs]
        rw [hsq]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (l : ℝ) * MB ^ 2 := by simp

/-- Sixth-moment bound for the empirical `Y` vector, obtained from the
a.e. `C_b^1` backward representative supplied by `GaussianBackwardTestAdjoint`. -/
lemma yVec_norm_six_le_of_backward
    {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ} (hCbpos : 0 < Cb)
    (hback : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ (hφs : IsSmoothBounded φ), ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) A) :
    Integrable (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6)
        (vlasovMeasure f 0) ∧
      (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂(vlasovMeasure f 0)) ≤
        (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by
  classical
  let μ0 : Measure Phase := vlasovMeasure f 0
  let L : ℝ := 2 * Cb * A
  have hL0 : 0 ≤ L := by positivity
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hτ.1, hτ.2]⟩
  have haeb : ∀ a : Fin l, ∀ᵐ z ∂μ0,
      |(((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z| ≤ L := by
    intro a
    obtain ⟨aa, _, _, hbound, hae⟩ :=
      hback (φ a) (2 * A) (cbOne_of_cbBound3 (hCb a)) (hφ a).smoothBounded τ hτ
    have hb := hbound 0 h0mem
    have hb_abs : ∀ z : Phase, |aa 0 z| ≤ L := by
      intro z
      have hbz := hb.2.2 z
      have : Cb * (2 * A) = L := by simp [L]; ring
      rw [this] at hbz
      have hnonneg : 0 ≤ ‖fderiv ℝ (aa 0) z‖ := norm_nonneg _
      linarith
    filter_upwards [hae] with z hz
    rw [← hz]
    exact hb_abs z
  have hall : ∀ᵐ z ∂μ0, ∀ a : Fin l,
      |(((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z| ≤ L := by
    have := (Filter.eventually_all_finset (Finset.univ : Finset (Fin l))).2
      (fun a _ => haeb a)
    filter_upwards [this] with z hz a
    exact hz a (Finset.mem_univ a)
  have hnorm : ∀ᵐ z ∂μ0, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ≤ (l : ℝ) ^ 3 * L ^ 6 := by
    filter_upwards [hall] with z hz
    have hsq : ‖yVec D (τ := τ) φ hφ z‖ ^ 2 =
        ∑ a : Fin l,
          ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) ^ 2 := by
      unfold yVec
      exact norm_toLp_sq _
    have hsq_le : ‖yVec D (τ := τ) φ hφ z‖ ^ 2 ≤ (l : ℝ) * L ^ 2 := by
      rw [hsq]
      calc ∑ a : Fin l,
            ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
              (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
                Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) ^ 2
          ≤ ∑ _a : Fin l, L ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h := abs_le.mp (hz a)
            nlinarith
        _ = (l : ℝ) * L ^ 2 := by simp
    have hnn : 0 ≤ ‖yVec D (τ := τ) φ hφ z‖ ^ 2 := sq_nonneg _
    calc ‖yVec D (τ := τ) φ hφ z‖ ^ 6
        = (‖yVec D (τ := τ) φ hφ z‖ ^ 2) ^ 3 := by ring
      _ ≤ ((l : ℝ) * L ^ 2) ^ 3 := pow_le_pow_left₀ hnn hsq_le 3
      _ = (l : ℝ) ^ 3 * L ^ 6 := by ring
  have hmeas : AEStronglyMeasurable
      (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6) μ0 := by
    have hcont : Continuous (fun x : Euc l => ‖x‖ ^ 6) := by fun_prop
    exact (hcont.measurable.comp (measurable_yVec D (τ := τ) φ hφ)).aestronglyMeasurable
  have hint : Integrable (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6) μ0 := by
    refine Integrable.of_bound hmeas ((l : ℝ) ^ 3 * L ^ 6) ?_
    filter_upwards [hnorm] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hz
  refine ⟨hint, ?_⟩
  have hconst_int : Integrable (fun _ : Phase => (l : ℝ) ^ 3 * L ^ 6) μ0 :=
    integrable_const _
  have hmono : (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂μ0) ≤
      ∫ _z : Phase, (l : ℝ) ^ 3 * L ^ 6 ∂μ0 :=
    integral_mono_ae hint hconst_int hnorm
  have hval : (∫ _z : Phase, (l : ℝ) ^ 3 * L ^ 6 ∂μ0) =
      (l : ℝ) ^ 3 * L ^ 6 := by
    rw [integral_const, probReal_univ, one_smul]
  calc (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂(vlasovMeasure f 0))
      ≤ (l : ℝ) ^ 3 * L ^ 6 := hmono.trans_eq hval
    _ = (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by simp [L]

/-- Explicit arithmetic bound for `quadraticReplaceError` with the moment
choice `M2 = M4 = M6^{2/3}` and `1 ≤ M6`. -/
lemma quadraticReplaceError_le
    {l : ℕ} {B : Matrix (Fin l) (Fin l) ℝ} (n : ℕ)
    (hS1 : 1 ≤ gaussPLMatrixEnergy B)
    {M6 s K2 K3 : ℝ} (hM6_1 : 1 ≤ M6) (hs0 : 0 < s)
    (hs2 : s ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹)
    (hK2nn : 0 ≤ K2) (hK3nn : 0 ≤ K3) :
    quadraticReplaceError n B (gaussPLMatrixEnergy B)
        (M6 ^ (2 / 3 : ℝ)) (M6 ^ (2 / 3 : ℝ)) M6 s K2 K3 ≤
      (64 * 4 ^ (3 / 4 : ℝ) * K3 + 64 * K3 +
          24 * 4 ^ (1 / 4 : ℝ) * K2 + 24 * K2) * M6 ^ (3 / 2 : ℝ) * s := by
  classical
  set S : ℝ := gaussPLMatrixEnergy B with hSdef
  have hS1' : 1 ≤ S := by rw [hSdef]; exact hS1
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1'
  have hSne : S ≠ 0 := hSpos.ne'
  let CB : ℝ := ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
  have hCBnn : 0 ≤ CB := norm_nonneg _
  have hCB_sqrt : CB ≤ Real.sqrt S := by
    unfold CB S gaussPLMatrixEnergy
    exact opNorm_toEuclideanCLM_le_sqrt_energy B
  have hsqrt_le : Real.sqrt S ≤ S := (Real.sqrt_le_self_iff).2 (Or.inr hS1')
  have hCB_le : CB ≤ S := hCB_sqrt.trans hsqrt_le
  let C1 : ℝ := 8 * K3 * CB ^ 3 / S ^ 3
  let C2 : ℝ := 12 * K2 * CB ^ 2 / S ^ 2
  have hC1_le : C1 ≤ 8 * K3 := by
    have hCB3 : CB ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hCBnn hCB_le 3
    have hnum : 8 * K3 * CB ^ 3 ≤ 8 * K3 * S ^ 3 :=
      mul_le_mul_of_nonneg_left hCB3 (by positivity)
    calc C1 = (8 * K3 * CB ^ 3) / S ^ 3 := rfl
      _ ≤ (8 * K3 * S ^ 3) / S ^ 3 := by gcongr
      _ = 8 * K3 := by field_simp [hSne]
  have hC2_le : C2 ≤ 12 * K2 := by
    have hCB2 : CB ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hCBnn hCB_le 2
    have hnum : 12 * K2 * CB ^ 2 ≤ 12 * K2 * S ^ 2 :=
      mul_le_mul_of_nonneg_left hCB2 (by positivity)
    calc C2 = (12 * K2 * CB ^ 2) / S ^ 2 := rfl
      _ ≤ (12 * K2 * S ^ 2) / S ^ 2 := by gcongr
      _ = 12 * K2 := by field_simp [hSne]
  set t : ℝ := M6 ^ (2 / 3 : ℝ) with htdef
  have hM6nn : 0 ≤ M6 := le_trans zero_le_one hM6_1
  have ht1 : 1 ≤ t := Real.one_le_rpow hM6_1 (by norm_num)
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have hsum_le : t + 3 * t ^ 2 ≤ 4 * t ^ 2 := by
    have ht_le_sq : t ≤ t ^ 2 := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * t := mul_le_mul_of_nonneg_left ht1 ht0
        _ = t ^ 2 := (pow_two t).symm
    linarith
  have hsum_nonneg : 0 ≤ t + 3 * t ^ 2 := by positivity
  have hA1 : (t + 3 * t ^ 2) ^ (3 / 4 : ℝ) ≤ 4 ^ (3 / 4 : ℝ) * t ^ (3 / 2 : ℝ) := by
    have hstep : (t + 3 * t ^ 2) ^ (3 / 4 : ℝ) ≤ (4 * t ^ 2) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hsum_nonneg hsum_le (by norm_num)
    have hmul : (4 * t ^ 2) ^ (3 / 4 : ℝ) = 4 ^ (3 / 4 : ℝ) * (t ^ 2) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg t)]
    have ht2 : (t ^ 2) ^ (3 / 4 : ℝ) = t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]
      norm_num
    rw [hmul, ht2] at hstep
    exact hstep
  have hA2 : (t + 3 * t ^ 2) ^ (1 / 4 : ℝ) ≤ 4 ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) := by
    have hstep : (t + 3 * t ^ 2) ^ (1 / 4 : ℝ) ≤ (4 * t ^ 2) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hsum_nonneg hsum_le (by norm_num)
    have hmul : (4 * t ^ 2) ^ (1 / 4 : ℝ) = 4 ^ (1 / 4 : ℝ) * (t ^ 2) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg t)]
    have ht2 : (t ^ 2) ^ (1 / 4 : ℝ) = t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]
      norm_num
    rw [hmul, ht2] at hstep
    exact hstep
  have hProd1 : (t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * (t ^ (3 / 4 : ℝ)) ≤
      4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ) := by
    have hmulstep := mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg ht0 (3 / 4 : ℝ))
    have hadd : t ^ (3 / 2 : ℝ) * t ^ (3 / 4 : ℝ) = t ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one ht1)]
      norm_num
    have htm : t ^ (9 / 4 : ℝ) = M6 ^ (3 / 2 : ℝ) := by
      rw [htdef, ← Real.rpow_mul hM6nn]
      norm_num
    calc (t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * (t ^ (3 / 4 : ℝ))
        ≤ (4 ^ (3 / 4 : ℝ) * t ^ (3 / 2 : ℝ)) * (t ^ (3 / 4 : ℝ)) := hmulstep
      _ = 4 ^ (3 / 4 : ℝ) * (t ^ (3 / 2 : ℝ) * t ^ (3 / 4 : ℝ)) := by ring
      _ = 4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ) := by rw [hadd, htm]
  have hProd2 : (t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * (t ^ (3 / 4 : ℝ)) ≤
      4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ) := by
    have hmulstep := mul_le_mul_of_nonneg_right hA2 (Real.rpow_nonneg ht0 (3 / 4 : ℝ))
    have hadd : t ^ (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ) = t ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one ht1)]
      norm_num
    have htm : t ^ (5 / 4 : ℝ) = M6 ^ (5 / 6 : ℝ) := by
      rw [htdef, ← Real.rpow_mul hM6nn]
      norm_num
    calc (t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * (t ^ (3 / 4 : ℝ))
        ≤ (4 ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * (t ^ (3 / 4 : ℝ)) := hmulstep
      _ = 4 ^ (1 / 4 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ)) := by ring
      _ = 4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ) := by rw [hadd, htm]
  have hM6_le_32 : M6 ≤ M6 ^ (3 / 2 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    simpa using this
  have hM6_56_le_32 : M6 ^ (5 / 6 : ℝ) ≤ M6 ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num)
  have hM6_23_le_32 : M6 ^ (2 / 3 : ℝ) ≤ M6 ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    exact_mod_cast (Nat.succ_pos n)
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hNs2 : N * s ^ 2 = 1 := by
    have := hs2
    field_simp [hNdef] at this ⊢
    linarith
  have hs2_le : s ^ 2 ≤ 1 := by
    rw [hs2]
    simpa using inv_le_one_of_one_le₀ (a := N) hN1
  have hs_le_one : s ≤ 1 := by
    have h := Real.sqrt_le_sqrt hs2_le
    rwa [Real.sqrt_sq hs0.le, Real.sqrt_one] at h
  have hs4_le : s ^ 4 ≤ s := by
    have hpow : s ^ 4 = s * s ^ 3 := by ring
    rw [hpow]
    have h3 : s ^ 3 ≤ 1 := pow_le_one₀ (n := 3) hs0.le hs_le_one
    calc s * s ^ 3 ≤ s * 1 := mul_le_mul_of_nonneg_left h3 hs0.le
      _ = s := mul_one s
  have hs6_le : s ^ 6 ≤ s := by
    have hpow : s ^ 6 = s * s ^ 5 := by ring
    rw [hpow]
    have h5 : s ^ 5 ≤ 1 := pow_le_one₀ (n := 5) hs0.le hs_le_one
    calc s * s ^ 5 ≤ s * 1 := mul_le_mul_of_nonneg_left h5 hs0.le
      _ = s := mul_one s
  have hs2_le_s : s ^ 2 ≤ s := by
    have hpow : s ^ 2 = s * s := by ring
    rw [hpow]
    calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs_le_one hs0.le
      _ = s := mul_one s
  have hterm1 : N * ((t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * (t ^ (3 / 4 : ℝ) * s ^ 3)) ≤
      (4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s := by
    have h1 : (t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * (t ^ (3 / 4 : ℝ) * s ^ 3) =
        ((t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) * s ^ 3 := by ring
    rw [h1]
    have hP := mul_le_mul_of_nonneg_right hProd1 (pow_nonneg hs0.le 3)
    have hNs3 : N * s ^ 3 = s := by
      have : N * s ^ 3 = (N * s ^ 2) * s := by ring
      rw [this, hNs2]; ring
    calc N * (((t + 3 * t ^ 2) ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) * s ^ 3)
        ≤ N * ((4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s ^ 3) :=
          mul_le_mul_of_nonneg_left hP hNpos.le
      _ = (4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * (N * s ^ 3) := by ring
      _ = (4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s := by rw [hNs3]
  have hterm2 : N * (M6 * s ^ 6) ≤ M6 ^ (3 / 2 : ℝ) * s := by
    have h1 : N * (M6 * s ^ 6) = M6 * (N * s ^ 6) := by ring
    rw [h1]
    have hNs6 : N * s ^ 6 ≤ s := by
      have : N * s ^ 6 = (N * s ^ 2) * s ^ 4 := by ring
      rw [this, hNs2]; simpa using hs4_le
    have h2 : M6 * (N * s ^ 6) ≤ M6 * s :=
      mul_le_mul_of_nonneg_left hNs6 hM6nn
    exact h2.trans (mul_le_mul_of_nonneg_right hM6_le_32 hs0.le)
  have hterm3 : N * ((t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * (t ^ (3 / 4 : ℝ) * s ^ 3)) ≤
      (4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s := by
    have h1 : (t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * (t ^ (3 / 4 : ℝ) * s ^ 3) =
        ((t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) * s ^ 3 := by ring
    rw [h1]
    have hP := mul_le_mul_of_nonneg_right hProd2 (pow_nonneg hs0.le 3)
    have hNs3 : N * s ^ 3 = s := by
      have : N * s ^ 3 = (N * s ^ 2) * s := by ring
      rw [this, hNs2]; ring
    calc N * (((t + 3 * t ^ 2) ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) * s ^ 3)
        ≤ N * ((4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s ^ 3) :=
          mul_le_mul_of_nonneg_left hP hNpos.le
      _ = (4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * (N * s ^ 3) := by ring
      _ = (4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s := by rw [hNs3]
  have hterm4 : N * (t * s ^ 4) ≤ M6 ^ (3 / 2 : ℝ) * s := by
    have h1 : N * (t * s ^ 4) = t * (N * s ^ 4) := by ring
    rw [h1]
    have hNs4 : N * s ^ 4 ≤ s := by
      have : N * s ^ 4 = (N * s ^ 2) * s ^ 2 := by ring
      rw [this, hNs2]; simpa using hs2_le_s
    have h2 : t * (N * s ^ 4) ≤ t * s :=
      mul_le_mul_of_nonneg_left hNs4 ht0
    exact h2.trans (mul_le_mul_of_nonneg_right (by
      rw [htdef]; exact hM6_23_le_32) hs0.le)
  have herr : quadraticReplaceError n B S (M6 ^ (2 / 3 : ℝ)) (M6 ^ (2 / 3 : ℝ)) M6 s K2 K3 =
      ((n : ℝ) + 1) * (2 * (C1 * (4 * (((t + 3 * t ^ 2) ^ (3 / 4 : ℝ)) *
            (t ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
          C2 * (((t + 3 * t ^ 2) ^ (1 / 4 : ℝ)) *
            ((t ^ (3 / 4 : ℝ)) * s ^ 3) + t * s ^ 4))) := by
    simp only [quadraticReplaceError, S, C1, C2, CB, t]
  rw [herr]
  have hN_eq : ((n : ℝ) + 1) = N := by
    rw [hNdef]; norm_num
  rw [hN_eq]
  let X1 : ℝ := ((t + 3 * t ^ 2) ^ (3 / 4 : ℝ)) * (t ^ (3 / 4 : ℝ) * s ^ 3)
  let Y1 : ℝ := M6 * s ^ 6
  let Z1 : ℝ := ((t + 3 * t ^ 2) ^ (1 / 4 : ℝ)) * ((t ^ (3 / 4 : ℝ)) * s ^ 3)
  let W1 : ℝ := t * s ^ 4
  have hstep : N * (2 * (C1 * (4 * X1 + 4 * Y1) + C2 * (Z1 + W1))) ≤
      N * (2 * (8 * K3 * (4 * X1 + 4 * Y1) + 12 * K2 * (Z1 + W1))) := by
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hC1_le (by positivity)
    · exact mul_le_mul_of_nonneg_right hC2_le (by positivity)
  have hsplit : N * (2 * (8 * K3 * (4 * X1 + 4 * Y1) + 12 * K2 * (Z1 + W1))) =
      64 * K3 * (N * X1) + 64 * K3 * (N * Y1) +
        24 * K2 * (N * Z1) + 24 * K2 * (N * W1) := by ring
  have hX1 : N * X1 ≤ (4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s := hterm1
  have hY1 : N * Y1 ≤ M6 ^ (3 / 2 : ℝ) * s := hterm2
  have hZ1 : N * Z1 ≤ (4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s := hterm3
  have hW1 : N * W1 ≤ M6 ^ (3 / 2 : ℝ) * s := hterm4
  have hlin1 : 64 * K3 * (N * X1) ≤ 64 * K3 * ((4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s) := by
    gcongr
  have hlin2 : 64 * K3 * (N * Y1) ≤ 64 * K3 * (M6 ^ (3 / 2 : ℝ) * s) := by gcongr
  have hlin3 : 24 * K2 * (N * Z1) ≤ 24 * K2 * ((4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s) := by
    gcongr
  have hlin4 : 24 * K2 * (N * W1) ≤ 24 * K2 * (M6 ^ (3 / 2 : ℝ) * s) := by gcongr
  have hlin3' : 24 * K2 * ((4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s) ≤
      24 * K2 * ((4 ^ (1 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s) := by
    gcongr
  calc N * (2 * (C1 * (4 * X1 + 4 * Y1) + C2 * (Z1 + W1)))
      ≤ N * (2 * (8 * K3 * (4 * X1 + 4 * Y1) + 12 * K2 * (Z1 + W1))) := hstep
    _ = 64 * K3 * (N * X1) + 64 * K3 * (N * Y1) +
        24 * K2 * (N * Z1) + 24 * K2 * (N * W1) := hsplit
    _ ≤ 64 * K3 * ((4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s) +
        64 * K3 * (M6 ^ (3 / 2 : ℝ) * s) +
        24 * K2 * ((4 ^ (1 / 4 : ℝ) * M6 ^ (5 / 6 : ℝ)) * s) +
        24 * K2 * (M6 ^ (3 / 2 : ℝ) * s) := by linarith
    _ ≤ 64 * K3 * ((4 ^ (3 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s) +
        64 * K3 * (M6 ^ (3 / 2 : ℝ) * s) +
        24 * K2 * ((4 ^ (1 / 4 : ℝ) * M6 ^ (3 / 2 : ℝ)) * s) +
        24 * K2 * (M6 ^ (3 / 2 : ℝ) * s) := by linarith
    _ = (64 * 4 ^ (3 / 4 : ℝ) * K3 + 64 * K3 +
          24 * 4 ^ (1 / 4 : ℝ) * K2 + 24 * K2) * M6 ^ (3 / 2 : ℝ) * s := by ring

end

end RieszChaos
