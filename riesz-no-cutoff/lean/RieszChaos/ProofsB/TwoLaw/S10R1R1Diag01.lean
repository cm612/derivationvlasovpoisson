module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R1.R1Diag01
public import RieszChaos.ProofsB.TwoLaw.S10R1R1LeafJ

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R1.R1Diag01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma diagPart_le_of_rowsum_gen {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    {s : ℝ} {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) {Z : Config N}
    (hdist : ∀ a b : Fin N, a ≠ b → Z a ≠ Z b)
    {ρ : ℝ} (hρ : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ ρ) :
    diagPart α χ row N flow.Φ s i j Z ≤
      2 * ρ * rowMeanB1W α χ row N flow.Φ s i j Z := by
  classical
  have hJ1 : ∀ k v, Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) =
      predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v :=
    fun k v => (predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hdist k v).symm
  have hJ0 : ∀ k v, Jker row N (signB row N) flow.Φ s (Z k) (Z v) =
      predictionJMatrix row N (signB row N) flow.Φ s Z k v :=
    fun k v => (predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hdist k v).symm
  have hM0nn : ∀ k v, 0 ≤ predictionJMatrix row N (signB row N) flow.Φ s Z k v :=
    fun k v => predictionJMatrix_nonneg s row hrow hN (Or.inl rfl) Z k v
  have hM1nn : ∀ k v, 0 ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v :=
    fun k v => predictionJMatrix_nonneg s row hrow hN (Or.inr rfl) Z k v
  have hWnn : ∀ p : Fin N, 0 ≤ predictionWNoJ α χ row N (signB row N) i j p Z :=
    fun p => predictionWNoJ_nonneg χ row (lval := signB row N) i j p Z
  have hdiag : diagPart α χ row N flow.Φ s i j Z =
      (2 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z) := by
    simp only [diagPart]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hJ1 k v, Jker_comm row N (signB row N) flow.Φ s (Z v) (Z k), hJ0 k v]
  have hstep : (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z)) ≤
      ρ * (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j k Z +
            predictionWNoJ α χ row N (signB row N) i j v Z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hkv : predictionJMatrix row N (signB row N) flow.Φ s Z k v ≤ ρ :=
      le_trans (Finset.single_le_sum
        (f := fun v => predictionJMatrix row N (signB row N) flow.Φ s Z k v)
        (fun v _ => hM0nn k v) hv) (hρ k hk)
    have hWsum : 0 ≤ predictionWNoJ α χ row N (signB row N) i j v Z +
        predictionWNoJ α χ row N (signB row N) i j k Z := by
      have h1 := hWnn k; have h2 := hWnn v; linarith
    calc predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z)
        ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v * ρ *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkv (hM1nn k v)) hWsum
      _ = ρ * (predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j k Z +
            predictionWNoJ α χ row N (signB row N) i j v Z)) := by ring
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := by positivity
  calc diagPart α χ row N flow.Φ s i j Z
      = (2 / (N : ℝ)) * (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
            predictionJMatrix row N (signB row N) flow.Φ s Z k v *
            (predictionWNoJ α χ row N (signB row N) i j v Z +
              predictionWNoJ α χ row N (signB row N) i j k Z)) := hdiag
    _ ≤ (2 / (N : ℝ)) * (ρ * (∑ k ∈ predictionIndexSet i j,
          ∑ v ∈ predictionIndexSet i j,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
            (predictionWNoJ α χ row N (signB row N) i j k Z +
              predictionWNoJ α χ row N (signB row N) i j v Z))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2 * ρ * rowMeanB1W α χ row N flow.Φ s i j Z := by
          rw [rowMeanB1W_eq]; ring

lemma diagPart_le_det_gen {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N)
    {Z : Config N} (hdist : ∀ a b : Fin N, a ≠ b → Z a ≠ Z b) :
    diagPart α χ row N flow.Φ s i j Z ≤
      260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z := by
  classical
  have hJ1 : ∀ k v, Jker row N (signBPrime row N) flow.Φ s (Z k) (Z v) =
      predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v :=
    fun k v => (predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hdist k v).symm
  have hJ0 : ∀ k v, Jker row N (signB row N) flow.Φ s (Z k) (Z v) =
      predictionJMatrix row N (signB row N) flow.Φ s Z k v :=
    fun k v => (predictionJMatrix_eq_Jker_of_distinct row N _ flow.Φ s Z hdist k v).symm
  have hJ0le : ∀ k v, predictionJMatrix row N (signB row N) flow.Φ s Z k v ≤ 130 * (N : ℝ) := by
    intro k v
    rw [← hJ0 k v]
    exact Jker_le_poly_gen hframe hrow hN (Or.inl rfl) hs (Z k) (Z v)
  have hM1nn : ∀ k v, 0 ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v :=
    fun k v => predictionJMatrix_nonneg s row hrow hN (Or.inr rfl) Z k v
  have hWnn : ∀ p : Fin N, 0 ≤ predictionWNoJ α χ row N (signB row N) i j p Z :=
    fun p => predictionWNoJ_nonneg χ row (lval := signB row N) i j p Z
  have hdiag : diagPart α χ row N flow.Φ s i j Z =
      (2 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z) := by
    simp only [diagPart]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hJ1 k v, Jker_comm row N (signB row N) flow.Φ s (Z v) (Z k), hJ0 k v]
  have hstep : (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z)) ≤
      (130 * (N : ℝ)) * (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
        predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j k Z +
            predictionWNoJ α χ row N (signB row N) i j v Z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hWsum : 0 ≤ predictionWNoJ α χ row N (signB row N) i j v Z +
        predictionWNoJ α χ row N (signB row N) i j k Z := by
      have h1 := hWnn k; have h2 := hWnn v; linarith
    calc predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          predictionJMatrix row N (signB row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z)
        ≤ predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v * (130 * (N : ℝ)) *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j k Z) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hJ0le k v) (hM1nn k v)) hWsum
      _ = (130 * (N : ℝ)) * (predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
          (predictionWNoJ α χ row N (signB row N) i j k Z +
            predictionWNoJ α χ row N (signB row N) i j v Z)) := by ring
  have hNne : (N : ℝ) ≠ 0 := by positivity
  calc diagPart α χ row N flow.Φ s i j Z
      = (2 / (N : ℝ)) * (∑ k ∈ predictionIndexSet i j, ∑ v ∈ predictionIndexSet i j,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
            predictionJMatrix row N (signB row N) flow.Φ s Z k v *
            (predictionWNoJ α χ row N (signB row N) i j v Z +
              predictionWNoJ α χ row N (signB row N) i j k Z)) := hdiag
    _ ≤ (2 / (N : ℝ)) * ((130 * (N : ℝ)) * (∑ k ∈ predictionIndexSet i j,
          ∑ v ∈ predictionIndexSet i j,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
            (predictionWNoJ α χ row N (signB row N) i j k Z +
              predictionWNoJ α χ row N (signB row N) i j v Z))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 260 * (N : ℝ) * rowMeanB1W α χ row N flow.Φ s i j Z := by
          rw [rowMeanB1W_eq]
          field_simp
          ring

end RieszChaos.ProofsB.S10.R1
