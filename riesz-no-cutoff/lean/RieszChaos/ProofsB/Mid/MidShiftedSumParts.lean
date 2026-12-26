module
public import RieszChaos.ProofsB.Mid.MidShiftedDensitySplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Finset MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Exact interchange of the eleven components and the distinct
triple sum. The normalized density is a sum of normalized pieces;
there is no factor of N from assembling the finite list. -/
theorem mid_shifted_sum_parts {N : ℕ} {α T c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hframe : IsVlasovFrame α T f Φ) (hc : 0<c) (hcB : c ≤ B)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ) (U : Phase → Phase → Pos)
    (X : Config N) :
    (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X)=
      ∑ m : Fin 11,(N:ℝ)⁻¹*midTripleSum (fun i j k=>midShiftedDensityParts α c B ν χ f s p A F U X i j k m) := by
  let V := midShiftedResidualDensity α f s p A F U (centredKernel α f χ B c ν Φ s s) X
  let W := midShiftedDensityParts α c B ν χ f s p A F U X
  have hsplit (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      V i j k=∑ m : Fin 11,W i j k m := mid_shifted_density_split hframe hc hcB hs p A F U X i j k hij hik hjk
  change (N:ℝ)⁻¹*midTripleSum V=∑ m : Fin 11,(N:ℝ)⁻¹*midTripleSum (fun i j k=>W i j k m)
  rw [←mul_sum]
  congr 1
  unfold midTripleSum
  let w (m : Fin 11) (i j k : Fin N) := if i≠j ∧ i≠k ∧ j≠k then W i j k m else 0
  have h (i j k : Fin N) : (if i≠j ∧ i≠k ∧ j≠k then V i j k else 0)=∑ m,w m i j k := by
    unfold w
    split_ifs with H
    · exact hsplit i j k H.1 H.2.1 H.2.2
    · simp
  simp_rw [h]
  change (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ m : Fin 11,w m i j k)=∑ m : Fin 11,∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,w m i j k
  calc
    _ = ∑ i : Fin N,∑ j : Fin N,∑ m : Fin 11,∑ k : Fin N,w m i j k := sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>sum_comm))
    _ = ∑ i : Fin N,∑ m : Fin 11,∑ j : Fin N,∑ k : Fin N,w m i j k := sum_congr rfl (fun i _=>sum_comm)
    _ = _ := sum_comm
/-- Finite triangle bound of the actual density, with no new N
factor. Each component can be estimated independently. -/
theorem mid_lintegral_finite_parts {X : Type} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (V : X → ℝ) (W : Fin n → X → ℝ) (hWm : ∀ m,Measurable (W m))
    (hV : ∀ x,V x=∑ m,W m x) (C : Fin n → ℝ≥0∞)
    (hC : ∀ m,∫⁻ x,ENNReal.ofReal |W m x| ∂μ ≤ C m) :
    (∫⁻ x,ENNReal.ofReal |V x| ∂μ) ≤ ∑ m,C m := by
  calc
    _  ≤  ∫⁻ x,∑ m : Fin n,ENNReal.ofReal |W m x| ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |V x| ≤ ∑ m : Fin n,ENNReal.ofReal |W m x|
      rw [hV,←ENNReal.ofReal_sum_of_nonneg (fun m _=>abs_nonneg (W m x))]
      exact ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)
    _ = ∑ m : Fin n,∫⁻ x,ENNReal.ofReal |W m x| ∂μ := by
      exact lintegral_finsetSum _ (fun m _=>(hWm m).abs.ennreal_ofReal)
    _  ≤  _ := sum_le_sum fun m _=>hC m
end RieszChaos.ProofsB
