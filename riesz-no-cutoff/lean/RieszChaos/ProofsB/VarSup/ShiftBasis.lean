module

public import RieszChaos.Main.CentredSigma

@[expose] public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- The finite coordinate matrices of a centred basis determine the operator. -/
theorem varSup_shift_basis {μ : Measure Phase} [IsFiniteMeasure μ]
    (B : CountableCentredBasis μ)
    (A C : centredL2 μ →L[ℝ] centredL2 μ)
    (h : ∀ J : Finset ℕ, covMatrix B.b A J = covMatrix B.b C J) :
    A = C := by
  have htop (S : Submodule ℝ (centredL2 μ)) (hS : IsClosed (S : Set (centredL2 μ)))
      (hb : ∀ i, B.b i ∈ S) : ⊤ ≤ S :=
    B.dense.trans ((Submodule.span ℝ (Set.range B.b)).topologicalClosure_minimal
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)) hS)
  have hentry (i j : ℕ) : ⟪A (B.b i), B.b j⟫_ℝ = ⟪C (B.b i), B.b j⟫_ℝ := by
    let J : Finset ℕ := {i, j}
    let iJ : J := ⟨i, by simp [J]⟩
    let jJ : J := ⟨j, by simp [J]⟩
    exact congrArg (fun M : Matrix J J ℝ => M iJ jJ) (h J)
  let D := A - C
  have hzero (i : ℕ) : D (B.b i) = 0 := by
    let v := D (B.b i)
    let L := innerSL ℝ v
    have hker : ⊤ ≤ LinearMap.ker L.toLinearMap := by
      apply htop _ (ContinuousLinearMap.isClosed_ker L)
      intro j
      change ⟪A (B.b i) - C (B.b i), B.b j⟫_ℝ = 0
      rw [inner_sub_left, hentry, sub_self]
    have hv : v ∈ LinearMap.ker L.toLinearMap := hker Submodule.mem_top
    change ⟪v, v⟫_ℝ = 0 at hv
    exact inner_self_eq_zero.mp hv
  have hker : ⊤ ≤ LinearMap.ker D.toLinearMap :=
    htop _ (ContinuousLinearMap.isClosed_ker D) hzero
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ LinearMap.ker D.toLinearMap := hker Submodule.mem_top
  change A x - C x = 0 at hx
  exact sub_eq_zero.mp hx

/-- Operator-norm convergence implies convergence of each finite covariance
matrix entry. -/
theorem varSup_shift_covMatrix_tendsto {μ : Measure Phase} [IsFiniteMeasure μ]
    (B : CountableCentredBasis μ) (A : ℕ → centredL2 μ →L[ℝ] centredL2 μ)
    (C : centredL2 μ →L[ℝ] centredL2 μ) (h : Tendsto A atTop (𝓝 C)) :
    ∀ J : Finset ℕ, ∀ i j : J,
      Tendsto (fun n => covMatrix B.b (A n) J i j) atTop
        (𝓝 (covMatrix B.b C J i j)) := by
  intro J i j
  have hEval : Continuous (fun L : centredL2 μ →L[ℝ] centredL2 μ => L (B.b i)) :=
    continuous_eval_const _
  have hEntry : Continuous (fun L : centredL2 μ →L[ℝ] centredL2 μ =>
      covMatrix B.b L J i j) :=
    hEval.inner (𝕜 := ℝ) continuous_const
  exact (hEntry.continuousAt (x := C)).tendsto.comp h

end RieszChaos.ProofsB
