module

public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.Setting.C2Profile

@[expose] public section

/-!
# IndG telescoping

Pointwise telescoping of the regularised kernels along dyadic radii
`R, R/2, R/4, …`:
`b_s - b_s^R = Σ_{k<n} β^{(R/2^k)}_s + (b_s - b_s^{R/2^n})`, where
`β^{(r)} = b^{r/2} - b^{r}` is the shell kernel (`msh_shellSymmetrisedKernel_eq_sub`).
The same identity holds after `pairKernelAverage`, which is linear.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Pointwise telescoping of the regularised Riesz kernels. -/
theorem indg_tel_kernel {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (n : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z z' : Phase) :
    bKernel (linearisedKernel α f) s z z' - bKernel (regularisedLinearisedKernel α χ R f) s z z' =
      (∑ k ∈ Finset.range n, shellSymmetrisedKernel α χ (R / 2 ^ k) f s z z') +
        (bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ n) f) s z z') := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr : 0 < R / 2 ^ n := by positivity
    have hsh := msh_shellSymmetrisedKernel_eq_sub hbase.toC2 hα hχ hr hs z z'
    have e : R / 2 ^ n / 2 = R / 2 ^ (n + 1) := by rw [pow_succ, div_div]
    rw [e] at hsh
    rw [Finset.sum_range_succ]
    linarith

/-- The pair average is additive in the kernel. -/
theorem indg_pairAvg_add {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => P z z' + Q z z') Z =
      pairKernelAverage P Z + pairKernelAverage Q Z := by
  unfold pairKernelAverage
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

/-- The pair average of the zero kernel vanishes. -/
theorem indg_pairAvg_zero {N : ℕ} (Z : Config N) :
    pairKernelAverage (fun _ _ => (0 : ℝ)) Z = 0 := by
  simp [pairKernelAverage]

/-- The pair average of a finite sum of kernels is the sum of pair averages. -/
theorem indg_pairAvg_sum {N : ℕ} (g : ℕ → Phase → Phase → ℝ) (n : ℕ) (Z : Config N) :
    pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, g k z z') Z =
      ∑ k ∈ Finset.range n, pairKernelAverage (g k) Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [indg_pairAvg_add, ih]

/-- Pair average of the telescoped kernel at a fixed time. -/
theorem indg_tel_pairAvg {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (n : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ}
    (Z : Config N) :
    pairKernelAverage (fun z z' => bKernel (linearisedKernel α f) s z z' -
        bKernel (regularisedLinearisedKernel α χ R f) s z z') Z =
      (∑ k ∈ Finset.range n, pairKernelAverage (shellSymmetrisedKernel α χ (R / 2 ^ k) f s) Z) +
        pairKernelAverage (fun z z' => bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ n) f) s z z') Z := by
  have hk : (fun z z' => bKernel (linearisedKernel α f) s z z' -
        bKernel (regularisedLinearisedKernel α χ R f) s z z') =
      (fun z z' => (∑ k ∈ Finset.range n, shellSymmetrisedKernel α χ (R / 2 ^ k) f s z z') +
        (bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ (R / 2 ^ n) f) s z z')) := by
    funext z z'
    exact indg_tel_kernel hbase hα hχ hR n hs z z'
  rw [hk, indg_pairAvg_add, indg_pairAvg_sum]

end RieszChaos.ProofsB
