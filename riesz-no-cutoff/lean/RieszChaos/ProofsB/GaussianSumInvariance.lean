module

public import RieszChaos.ProofsB.GaussianCovariance
public import RieszChaos.ProofsB.ProductReplacementV3
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Gaussian invariance under normalised sums

For iid standard Gaussians `X_1, ..., X_N` in a finite-dimensional real
Hilbert space and `s = N^{-1/2}`, the vector `s • ∑ i, X_i` is again standard
Gaussian.  The proof uses characteristic functions and the product formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

lemma stdGaussian_map_sumNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {N : ℕ} (hs0 : 0 < ((N : ℝ))⁻¹) (s : ℝ) (hs0' : 0 < s)
    (hs2 : s ^ 2 = ((N : ℝ))⁻¹) :
    Measure.map (fun x : Fin N → E => s • ∑ i, x i)
        (Measure.pi (fun _ : Fin N => stdGaussian E)) = stdGaussian E := by
  set N' : ℕ := N
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hs0
    · exact Nat.cast_pos.mpr h
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  apply Measure.ext_of_charFun
  funext t
  have hmeas : Measurable (fun x : Fin N → E => s • ∑ i, x i) := by fun_prop
  have hexp_meas : AEStronglyMeasurable
      (fun y : E => Complex.exp (↑⟪y, t⟫_ℝ * Complex.I))
      (Measure.map (fun x : Fin N → E => s • ∑ i, x i)
        (Measure.pi (fun _ : Fin N => stdGaussian E))) := by
    have hc : Continuous (fun y : E => Complex.exp (↑⟪y, t⟫_ℝ * Complex.I)) := by
      fun_prop
    exact hc.aestronglyMeasurable
  rw [charFun_apply, charFun_apply]
  rw [integral_map hmeas.aemeasurable hexp_meas]
  have hEq : (fun x : Fin N → E =>
        Complex.exp (↑⟪s • ∑ i, x i, t⟫_ℝ * Complex.I)) =
      fun x : Fin N → E =>
        ∏ i : Fin N, Complex.exp (↑⟪x i, s • t⟫_ℝ * Complex.I) := by
    funext x
    rw [← Complex.exp_sum]
    congr 1
    have hinner : ⟪s • ∑ i, x i, t⟫_ℝ = ∑ i : Fin N, s * ⟪x i, t⟫_ℝ := by
      simp only [inner_smul_left, RCLike.conj_to_real, sum_inner]
      rw [Finset.mul_sum]
    rw [hinner]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, real_inner_smul_right,
      Finset.sum_mul]
  rw [hEq]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin N => stdGaussian E)
    (f := fun _ y => Complex.exp (↑⟪y, s • t⟫_ℝ * Complex.I))]
  have hprod : ∀ i : Fin N,
      (∫ y : E, Complex.exp (↑⟪y, s • t⟫_ℝ * Complex.I) ∂(stdGaussian E)) =
        Complex.exp (-↑‖s • t‖ ^ 2 / 2) := by
    intro i
    rw [← charFun_apply, charFun_stdGaussian]
  have hprod_apply : (∏ i : Fin N,
        ∫ y : E, Complex.exp (↑⟪y, s • t⟫_ℝ * Complex.I) ∂(stdGaussian E)) =
      ∏ _i : Fin N, Complex.exp (-↑‖s • t‖ ^ 2 / 2) :=
    Finset.prod_congr rfl fun i _ => hprod i
  rw [hprod_apply]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← charFun_apply, charFun_stdGaussian]
  have hnorm : ‖s • t‖ ^ 2 = ((N : ℝ))⁻¹ * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0'.le, mul_pow, hs2]
  have hkey_real : (N : ℝ) * (‖s • t‖ ^ 2 / 2) = ‖t‖ ^ 2 / 2 := by
    rw [← mul_div_assoc, hnorm]
    field_simp [hNne]
  have hkey : (N : ℂ) * (-↑‖s • t‖ ^ 2 / 2) = -↑‖t‖ ^ 2 / 2 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hkey_real
    push_cast at h
    linear_combination -h
  rw [← Complex.exp_nat_mul]
  rw [hkey]

/-- `sumNorm_v3` is measurable on a finite product of Euclidean spaces. -/
lemma measurable_sumNorm {l n : ℕ} (s : ℝ) :
    Measurable (sumNorm_v3 (l := l) n s) := by
  unfold sumNorm_v3
  fun_prop

/-- Normalised sums of iid `eigenGaussianLaw B hB` are again distributed as
`eigenGaussianLaw B hB`. -/
lemma eigenGaussianLaw_map_sumNorm {l n : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hB : B.IsHermitian) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹) :
    Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => ProofsB.eigenGaussianLaw B hB)) =
      ProofsB.eigenGaussianLaw B hB := by
  classical
  let L : Euc l →L[ℝ] Euc l :=
    Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (sqrtCovMatrix B hB)
  let coordL : (Fin (n + 1) → Euc l) → (Fin (n + 1) → Euc l) := fun x i => L (x i)
  have hL_meas : Measurable L := L.continuous.measurable
  have hcoordL_meas : Measurable coordL := by
    rw [measurable_pi_iff]
    intro i
    exact hL_meas.comp (measurable_pi_apply i)
  have hpi_map : Measure.map coordL
      (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (Euc l))) =
      Measure.pi (fun _ : Fin (n + 1) => ProofsB.eigenGaussianLaw B hB) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => stdGaussian (Euc l))
      (f := fun _ : Fin (n + 1) => L) (by intro i; fun_prop)
    have hmapL : Measure.map L (stdGaussian (Euc l)) = ProofsB.eigenGaussianLaw B hB :=
      (ProofsB.eigenGaussianLaw_eq_map_stdGaussian B hB).symm
    simpa [coordL, hmapL] using h
  have hcomm : ∀ x : Fin (n + 1) → Euc l,
      sumNorm_v3 n s (coordL x) = L (sumNorm_v3 n s x) := by
    intro x
    simp [sumNorm_v3, coordL, map_sum, map_smul]
  have hmeasSum : Measurable (sumNorm_v3 (l := l) n s) := measurable_sumNorm s
  have h1 : Measure.map (sumNorm_v3 n s)
      (Measure.pi (fun _ : Fin (n + 1) => ProofsB.eigenGaussianLaw B hB)) =
      Measure.map (sumNorm_v3 n s) (Measure.map coordL
        (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (Euc l)))) := by
    rw [hpi_map]
  rw [h1, Measure.map_map hmeasSum hcoordL_meas]
  have hcomp : sumNorm_v3 n s ∘ coordL = L ∘ sumNorm_v3 n s := by
    funext x
    exact hcomm x
  rw [hcomp, ← Measure.map_map hL_meas hmeasSum]
  have hsum : Measure.map (sumNorm_v3 (l := l) n s)
      (Measure.pi fun _ : Fin (n + 1) => stdGaussian (Euc l)) = stdGaussian (Euc l) := by
    change Measure.map (fun x : Fin (n + 1) → Euc l => s • ∑ i, x i)
      (Measure.pi fun _ : Fin (n + 1) => stdGaussian (Euc l)) = stdGaussian (Euc l)
    exact stdGaussian_map_sumNorm (E := Euc l) (N := n + 1) (by positivity) s hs0 hs2
  rw [hsum]
  exact (ProofsB.eigenGaussianLaw_eq_map_stdGaussian B hB).symm

end

end RieszChaos
