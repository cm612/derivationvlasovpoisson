module
public import ChaosF.Section7.Proofs.CurScaledExponents

@[expose] public section
namespace ChaosF.Proofs

/-- All the comparisons for the force split on the inner step
follow from the exact current radius. -/
theorem cur_receiver_scales {N : ℕ} (hN : 2≤N) :
    let r := (N:ℝ)^(-381060*eta)
    let r₀ := scD N*likelihoodScale N^(1/3:ℝ)
    0<r ∧ r≤r₀ ∧ r₀≤1 ∧
    r₀≤charge N/r^2 ∧ scRf N≤r₀ ∧
    charge N≤r₀ ∧ r₀^3=charge N*likelihoodScale N ∧
    (N:ℝ)*r^(11/4:ℝ)=(N:ℝ)^(-47915*eta) := by
  intro r r₀
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr₀ : r₀=(N:ℝ)^(-(299895*eta)) := by
    unfold r₀ scD likelihoodScale
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have hqr : charge N/r^2=(N:ℝ)^(-237880*eta) := by
    unfold charge r
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    congr 1
    norm_num [eta]
  refine ⟨Real.rpow_pos_of_pos hn _,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hr₀]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [hr₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  · rw [hr₀,hqr]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [hr₀]
    unfold scRf powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [hr₀]
    unfold charge
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [hr₀]
    unfold charge likelihoodScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  · unfold r
    rw [←Real.rpow_mul hn.le,show (N:ℝ)*(N:ℝ)^((-381060*eta)*(11/4:ℝ))=(N:ℝ)^(1+(-381060*eta)*(11/4:ℝ)) by rw [Real.rpow_add hn,Real.rpow_one]]
    congr 1
    norm_num [eta]

end ChaosF.Proofs
