module

public import RieszChaos.ProofsB.S10.R1.R1Int
public import RieszChaos.ProofsB.S10.AllR.S10AllR
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Fields
public import RieszChaos.ProofsB.S3.GoodInputsS2
public import RieszChaos.ProofsB.S3.GoodAux

@[expose] public section
/-!
# S10 `r = 1`: the diagonal (`k = b`) part of the row

The `r = 1` row splits as `diagPart + nodiagPart` (`R1Decomp`).  The four
non-diagonal sums are bounded in `R1Sum` / `R1SumB`.  This module treats
the diagonal term `diagPart`, i.e. the case `k = r'` of TeX 1665: on the
row good event (`PredictionGood`, TeX `eq:good`) the coarse row sums of
`J^b` are bounded by `1`, so `diagPart` is comparable to the `r = 0`
mean row `rowMeanB1W`; off the good event the deterministic polynomial
bound `J^b <= 130 N` (`Jker_le_poly`) is used.  The complement of a
measurable sufficient good event `R1Good` is controlled by Hölder
(`setIntegral_le_moment_rpow`) from an explicit `L^p` moment bound of the
`r = 0` mean row.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-- The `r = 0` mean row of `B_1^* W^{b,-j}` (the `B1W_mean` integrand). -/
noncomputable def rowMeanB1W (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
      (predictionIndexSet i j)
      (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)

lemma rowMeanB1W_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hrow : IsSignScaleRow row) {s : ℝ} {N : ℕ} (hN : 1 ≤ N) (i j : Fin N)
    (Z : Config N) :
    0 ≤ rowMeanB1W α χ row N flow.Φ s i j Z :=
  predictionRowMean_BStar_nonneg row hrow s hN (Or.inr rfl) i j Z

lemma rowMeanB1W_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    {s : ℝ} {N : ℕ} (i j : Fin N) (Z : Config N) :
    rowMeanB1W α χ row N flow.Φ s i j Z =
      (1 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i j,
        ∑ v ∈ predictionIndexSet i j,
          predictionJMatrix row N (signBPrime row N) flow.Φ s Z k v *
            (predictionWNoJ α χ row N (signB row N) i j k Z +
              predictionWNoJ α χ row N (signB row N) i j v Z) := by
  simp only [rowMeanB1W, predictionRowMean, predictionBStar]

/-- Key pointwise bound: if every coarse row sum of `J^b` on `I` is at most
`ρ`, then `diagPart` is at most `2 ρ` times the `r = 0` mean row. -/
lemma diagPart_le_of_rowsum {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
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

/-- Deterministic bound away from the good event: `diagPart` is at most
`260 N` times the `r = 0` mean row (using `J^b <= 130 N`, `Jker_le_poly`). -/
lemma diagPart_le_det {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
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
    exact Jker_le_poly hframe hrow hN (Or.inl rfl) hs (Z k) (Z v)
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

/-- A measurable sufficient form of the row good event `eq:good`: only the
row sums of `H^l` (without the centered force process) are bounded by `C`
times the target.  It contains `PredictionGood C`. -/
def R1Good (C : ℝ) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (Z : Config N) : Prop :=
  ∀ (r : Fin 2) (j : Fin 2) (i j₁ j₂ : Fin N),
    predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N j) flow.Φ s i j₁ j₂ Z ≤
      C * predictionTarget (signRowOf r) N j

lemma R1Good_of_PredictionGood {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N} {C : ℝ}
    (hN : 1 ≤ N) (h : PredictionGood C α T f χ flow s N Z) :
    R1Good C α T f χ flow s N Z := by
  intro r j i j₁ j₂
  have hrow := h r j i j₁ j₂
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH (signRowOf r) N) :=
    ⟨le_refl 0, (signH_pos'' (signRowOf r) hN).le⟩
  have hbound := hrow 0 h0
  have hpos : 0 < predictionRadii (signRowOf r) N j := by
    fin_cases j
    · simpa [predictionRadii] using signB_pos' (signRowOf r) hN
    · simpa [predictionRadii] using signBPrime_pos' (signRowOf r) hN
  have hcoef : 0 ≤ signH (signRowOf r) N / predictionRadii (signRowOf r) N j :=
    div_nonneg (signH_pos'' (signRowOf r) hN).le hpos.le
  have hterm : 0 ≤ (signH (signRowOf r) N / predictionRadii (signRowOf r) N j) *
      ‖predictionForceProcess α T χ f (signRowOf r) flow s N
        (predictionRadii (signRowOf r) N j) i j₁ j₂ 0 Z‖ :=
    mul_nonneg hcoef (norm_nonneg _)
  linarith

lemma measurableSet_R1Good {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {C : ℝ} :
    MeasurableSet {Z : Config N | R1Good C α T f χ flow s N Z} := by
  have hfac : ∀ (r : Fin 2) (j : Fin 2) (i j₁ j₂ : Fin N),
      MeasurableSet {Z : Config N | predictionHSum (signRowOf r) N
        (predictionRadii (signRowOf r) N j) flow.Φ s i j₁ j₂ Z ≤
          C * predictionTarget (signRowOf r) N j} := by
    intro r j i j₁ j₂
    exact measurableSet_le
      (measurable_predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N j)
        flow s i j₁ j₂) measurable_const
  have hEq : {Z : Config N | R1Good C α T f χ flow s N Z} =
      ⋂ r : Fin 2, ⋂ j : Fin 2, ⋂ i : Fin N, ⋂ j₁ : Fin N, ⋂ j₂ : Fin N,
        {Z : Config N | predictionHSum (signRowOf r) N (predictionRadii (signRowOf r) N j)
          flow.Φ s i j₁ j₂ Z ≤ C * predictionTarget (signRowOf r) N j} := by
    ext Z
    simp [R1Good]
  rw [hEq]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j₁ =>
      MeasurableSet.iInter fun j₂ => hfac r j i j₁ j₂

/-- On the good event the coarse row sums of `J^b` are bounded by
`K * Cg * predictionTarget row N 0` (`J^b <= K H^b` and `eq:good`). -/
lemma R1Good_rowsum {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow} {s : ℝ} {N : ℕ} {Z : Config N}
    {Cg K : ℝ} (hCg : 0 ≤ Cg) (hK : 0 ≤ K)
    (hgood : R1Good Cg α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hKH : ∀ k p : Fin N,
      predictionJ row N (signB row N) flow.Φ s k p Z ≤
        K * predictionH row N (signB row N) flow.Φ s k p Z)
    (i j : Fin N) :
    ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ K * (Cg * predictionTarget row N 0) := by
  obtain ⟨r, rfl⟩ := isSignScaleRow_iff_exists.mp hrow
  intro k hk
  have hH : predictionHSum (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k i j Z ≤
      Cg * predictionTarget (signRowOf r) N 0 := by
    have h0 := hgood r 0 k i j
    simpa [predictionRadii_zero] using h0
  have hdiag : predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k k Z = 0 :=
    predictionJ_self_eq_zero _ _ _ _ _ _ _
  calc predictionRowSum (predictionJMatrix (signRowOf r) N (signB (signRowOf r) N) flow.Φ s Z)
        (predictionIndexSet i j) k
      = ∑ v ∈ (predictionIndexSet i j).erase k,
          predictionJ (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k v Z := by
        unfold predictionRowSum predictionJMatrix
        exact (Finset.sum_erase (s := predictionIndexSet i j)
          (f := fun v => predictionJ (signRowOf r) N (signB (signRowOf r) N)
            flow.Φ s k v Z) hdiag).symm
    _ ≤ ∑ v ∈ (predictionIndexSet i j).erase k,
          K * predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k v Z :=
        Finset.sum_le_sum fun v _ => hKH k v
    _ = K * ∑ v ∈ (predictionIndexSet i j).erase k,
          predictionH (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k v Z := by
        rw [Finset.mul_sum]
    _ = K * predictionHSum (signRowOf r) N (signB (signRowOf r) N) flow.Φ s k i j Z := by
        congr 1
        unfold predictionHSum
        congr 1
        ext l
        simp only [Finset.mem_erase, mem_predictionIndexSet, mem_predictionOmitIndex]
    _ ≤ K * (Cg * predictionTarget (signRowOf r) N 0) :=
        mul_le_mul_of_nonneg_left hH hK


end RieszChaos.ProofsB.S10.R1
