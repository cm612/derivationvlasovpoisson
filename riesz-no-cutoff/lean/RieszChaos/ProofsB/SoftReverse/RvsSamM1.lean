module

public import RieszChaos.ProofsB.SoftReverse.RvsSamDefs
public import RieszChaos.ProofsB.SoftReverse.RvsSamGBlock
public import RieszChaos.ProofsB.SoftReverse.RvsSamGReplace
public import RieszChaos.ProofsB.SoftReverse.RvsGsiMean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- The error term `E = A² M (n^{-2} R⁴ + n^{-3} R² L²)^{3/4} + A² R (√n)⁻¹`. -/
noncomputable def RvsSamErr (A R L : ℝ) (M n : ℕ) : ℝ :=
  A ^ 2 * (M : ℝ) * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ)
    + A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹

lemma rvsSamErr_nonneg (A R L : ℝ) (M n : ℕ) (hR : 0 ≤ R) :
    0 ≤ RvsSamErr A R L M n := by
  unfold RvsSamErr
  have h1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-2 : ℝ)
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-3 : ℝ)
    positivity
  positivity

/-- Passing from the exponent `A` to `A²` in the error term (valid for `A ≥ 1`). -/
lemma rvsSamErr_ge (A R L : ℝ) (M n : ℕ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    A * (M : ℝ) * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ (3 / 4 : ℝ)
      + A * R * (Real.sqrt (n : ℝ))⁻¹ ≤ RvsSamErr A R L M n := by
  unfold RvsSamErr
  have h1 : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-2 : ℝ)
    have := Real.rpow_nonneg (Nat.cast_nonneg n) (-3 : ℝ)
    positivity
  have hX : 0 ≤ (((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)) ^ (3 / 4 : ℝ) :=
    Real.rpow_nonneg h1 _
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hs : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 hM) hX
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA2 hR) hs
  have e3 : A * (M : ℝ) * _ ≤ A ^ 2 * (M : ℝ) * _ := e1
  linarith

/-- Mean estimate `rvs_sam_mean` (G7b): `|∫ V₁ dP^{k+l} − 1| ≤ C (E + A⁻¹ exp(50 B))`. -/
theorem rvs_sam_mean (hL : RvsLindStmt) (hD : RvsDiagStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m k l : ℕ) (h : RvsV m →L[ℝ] RvsV m) (P : Measure (RvsV m))
      [IsProbabilityMeasure P] (K R L B A : ℝ),
      1 ≤ k → (∫ x, x ∂P = 0) →
      (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
      (∀ᵐ x ∂P, ‖x‖ ≤ K) → RvsSymm h → 0 ≤ R → 0 ≤ L → 1 ≤ A →
      (∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) →
      (∀ᵐ x ∂P, ‖h x‖ ≤ R) → (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h y)| ≤ L) →
      rvsHS h ≤ R ^ 2 → rvsHS h ≤ B →
      |(∫ x : Fin (k + l) → RvsV m, rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)
          ∂(Measure.pi fun _ : Fin (k + l) => P)) - 1|
        ≤ C * (RvsSamErr A R L (k + l) (k + l) + A⁻¹ * Real.exp (50 * B)) := by
  obtain ⟨C0, hC0, hrep⟩ := rvs_samg_replace1 hL hD
  refine ⟨max C0 1, le_trans zero_le_one (le_max_right _ _), ?_⟩
  intro m k l h P _ K R L B A hk hcent hcov hK hsym hR0 hL0 hA hop hrow hL hHS hB
  have hE := rvsSamErr_nonneg A R L (k + l) (k + l) hR0
  have hn : 0 < k + l := by omega
  have hcard : (Finset.univ : Finset (Fin (k + l))).card = k + l := by simp
  have hiso : h.toLinearMap.IsSymmetric := fun x y => (hsym x y).symm
  have hr := hrep m (k + l) (k + l) P h Finset.univ K R L A (-rvsM h)
    hcent hcov hK hsym hn (by simp) hrow hL hHS hA
  rw [hcard] at hr
  have hsum := rvs_samg_sum (m := m) (n := k + l) hn
  have hmeas : Measurable (fun x : Fin (k + l) → RvsV m =>
      (Real.sqrt ((k + l : ℕ) : ℝ))⁻¹ • ∑ i, x i) := by fun_prop
  have hJ : ∫ x : Fin (k + l) → RvsV m,
      rvsTruncGA A (-rvsM h - rvsQuad h ((Real.sqrt ((k + l : ℕ) : ℝ))⁻¹ • ∑ i, x i))
        ∂(Measure.pi fun _ : Fin (k + l) => rvsGamma m)
      = ∫ y, rvsVh h A y ∂(rvsGamma m) := by
    calc _ = ∫ y, rvsVh h A y ∂((Measure.pi fun _ : Fin (k + l) => rvsGamma m).map
            (fun x : Fin (k + l) → RvsV m => (Real.sqrt ((k + l : ℕ) : ℝ))⁻¹ • ∑ i, x i)) :=
          (integral_map hmeas.aemeasurable (rvsVh_continuous h hA).aestronglyMeasurable).symm
      _ = _ := by rw [hsum]
  have hG := rvs_gsi_mean h hiso hop B hB A hA
  set I := ∫ x : Fin (k + l) → RvsV m, rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)
    ∂(Measure.pi fun _ : Fin (k + l) => P) with hIdef
  set J := ∫ x : Fin (k + l) → RvsV m,
      rvsTruncGA A (-rvsM h - rvsQuad h ((Real.sqrt ((k + l : ℕ) : ℝ))⁻¹ • ∑ i, x i))
        ∂(Measure.pi fun _ : Fin (k + l) => rvsGamma m) with hJdef
  set V := ∫ y, rvsVh h A y ∂(rvsGamma m) with hVdef
  have htri : |I - 1| ≤ |I - J| + |V - 1| := by
    have e : I - 1 = (I - J) + (V - 1) := by rw [hJ]; ring
    rw [e]
    exact abs_add_le _ _
  have hX : 0 ≤ A⁻¹ * Real.exp (50 * B) := by positivity
  have hmax1 : 1 ≤ max C0 1 := le_max_right _ _
  have hC0m : C0 ≤ max C0 1 := le_max_left _ _
  have hra := rvsSamErr_ge A R L (k + l) (k + l) hA hR0
  have hr' : |I - J| ≤ C0 * RvsSamErr A R L (k + l) (k + l) := by
    refine hr.trans ?_
    exact mul_le_mul_of_nonneg_left hra hC0
  calc |I - 1| ≤ |I - J| + |V - 1| := htri
    _ ≤ C0 * RvsSamErr A R L (k + l) (k + l) + A⁻¹ * Real.exp (50 * B) := add_le_add hr' hG
    _ ≤ max C0 1 * (RvsSamErr A R L (k + l) (k + l) + A⁻¹ * Real.exp (50 * B)) := by
        nlinarith

end RieszChaos.ProofsB
