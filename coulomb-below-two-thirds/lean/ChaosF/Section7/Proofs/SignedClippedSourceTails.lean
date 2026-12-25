module

public import ChaosF.Section7.Proofs.SignedWeightedLinear
public import ChaosF.Section7.Proofs.SignedWeightedConcentration
public import ChaosF.Section7.Proofs.SignedProjectionFlags

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

/-- Simultaneously test the centred clipped external sources and their
projection flags under the conditional product law. The same source
envelope is used in all three tests, with the quadratic scaling paid
only where needed. -/
theorem signed_clipped_source_tails {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ι → Ω → Phase)
    (hX : ∀ i, Measurable (X i)) (hXi : ∀ i, Integrable (fun z => ‖X i z‖^2) μ)
    (σ : ℝ) (hσ : 0 ≤ σ) (hMom : ∀ i, (n:ℝ)*(∫ z, ‖X i z‖^2 ∂μ) ≤ σ^2)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (p : ℝ) (hp : 0 < p)
    (D : Ω → ℝ) (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hDcap : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hDdom : ∀ z, (∑ i, π i*min p ‖X i z‖) ≤ D z)
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t) (hvar : (n:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let Y := fun i z => rproj p (X i z)
    let H := fun i (Z : Fin n → Ω) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
    let G := fun Z : Fin n → Ω => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
    let W := ∑ i, π i
    let E := Real.sqrt (2*V*t)+(2*b)*t/3
    let ν := Measure.pi fun _ : Fin n => μ
    ν {Z | W*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
    ν {Z | W*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
    ν {Z | W*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let Y := fun i z => rproj p (X i z)
  let H := fun i (Z : Fin n → Ω) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
  let G := fun Z : Fin n → Ω => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
  let W := ∑ i, π i
  let E := Real.sqrt (2*V*t)+(2*b)*t/3
  let ν := Measure.pi fun _ : Fin n => μ
  have hYm (i) : Measurable (Y i) := by
    have hm : Measurable (rproj p) := by
      unfold rproj
      exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id
    exact hm.comp (hX i)
  have hy (i z) : ‖Y i z‖ = min p ‖X i z‖ := signed_rproj_norm p hp.le _
  have hYc (i z) : ‖Y i z‖ ≤ p := by rw [hy]; exact min_le_left _ _
  have hYi (i) : Integrable (fun z => ‖Y i z‖^2) μ :=
    Integrable.of_bound ((hYm i).norm.pow_const 2).aestronglyMeasurable (p^2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hYc i z) _)
  have hYσ (i) : (n:ℝ)*(∫ z, ‖Y i z‖^2 ∂μ) ≤ σ^2 := by
    refine (mul_le_mul_of_nonneg_left (integral_mono (hYi i) (hXi i) (fun z => ?_)) (Nat.cast_nonneg _)).trans (hMom i)
    rw [hy]
    exact pow_le_pow_left₀ (le_min hp.le (norm_nonneg _)) (min_le_right _ _) _
  have hW (e : ℝ) : (∑ i, π i*e) = W*e := (Finset.sum_mul ..).symm
  have hDom (z) : (∑ i, π i*‖Y i z‖) ≤ D z := by simpa only [hy] using hDdom z
  refine ⟨?_,?_,?_⟩
  · refine (measure_mono ?_).trans (signed_weighted_linear_tail μ n Y hYm π hπ p hp.le hYc
      D hD b hb hDcap hDom V t hV ht hvar)
    intro Z hZ
    change W*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖ at hZ
    change (∑ i, π i*Real.sqrt (2*∑ _j : Fin n, ∫ z, ‖Y i z‖^2 ∂μ))+
      Real.sqrt (2*V*t)+(2*b)*t/3 ≤ _
    rw [add_assoc]
    refine le_trans (add_le_add_left ?_ E) hZ
    rw [← hW]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hπ i)
    rw [← Real.sqrt_sq hσ,← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    apply Real.sqrt_le_sqrt
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hYσ i) (by norm_num)
  · let D' := fun z => (2*p)*D z
    let b' := (2*p)*b
    let V' := (2*p)^2*V
    have hD' : Measurable D' := hD.const_mul _
    have hb' : 0 ≤ b' := by unfold b'; positivity
    have hV' : 0 < V' := by unfold V'; positivity
    have hD'cap (z) : 0 ≤ D' z ∧ D' z ≤ b' :=
      ⟨mul_nonneg (by positivity) (hDcap z).1,mul_le_mul_of_nonneg_left (hDcap z).2 (by positivity)⟩
    have hvar' : (n:ℝ)*(4*∫ z, D' z^2 ∂μ) ≤ V' := by
      simp only [D',mul_pow,integral_const_mul,V']
      calc
        _ = (2*p)^2*((n:ℝ)*(4*∫ z, D z^2 ∂μ)) := by ring
        _ ≤ _ := by simpa only [mul_pow] using mul_le_mul_of_nonneg_left hvar (sq_nonneg (2*p))
    have hE : Real.sqrt (2*V'*t)+(2*b')*t/3 = (2*p)*E := by
      unfold V' b' E
      rw [show 2*((2*p)^2*V)*t=(2*p)^2*(2*V*t) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤2*p)]
      ring
    refine (measure_mono ?_).trans (signed_weighted_quadratic_tail μ n Y hYm π hπ p hp.le hYc
      D' hD' b' hb' hD'cap (fun z => mul_le_mul_of_nonneg_left (hDom z) (by positivity))
      V' t hV' ht hvar')
    intro Z hZ
    change W*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖ at hZ
    change (∑ i, π i*(2*∑ _j : Fin n, ∫ z, ‖Y i z‖^2 ∂μ))+
      Real.sqrt (2*V'*t)+(2*b')*t/3 ≤ _
    rw [add_assoc,hE]
    refine le_trans (add_le_add_left ?_ _) hZ
    rw [←hW]
    apply Finset.sum_le_sum
    intro i _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hYσ i) (by norm_num)) (hπ i)
  · refine (measure_mono ?_).trans (signed_projection_flags_tail μ n X hX hXi π hπ p 1 hp zero_le_one
      D hD b hb hDcap (by simpa only [one_mul] using hDdom) V t hV ht hvar)
    intro Z hZ
    change W*(σ^2/p)+E ≤ G Z at hZ
    simp only [one_mul]
    change (n:ℝ)*(1/p)*(∑ i, π i*(∫ z, ‖X i z‖^2 ∂μ))+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ G Z
    rw [add_assoc]
    refine le_trans (add_le_add_left ?_ E) hZ
    rw [Finset.mul_sum,←hW]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = π i*((1/p)*((n:ℝ)*(∫ z, ‖X i z‖^2 ∂μ))) := by ring
      _ ≤ π i*((1/p)*σ^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hMom i) (show (0:ℝ) ≤ 1/p by positivity)) (hπ i)
      _ = _ := by ring

end ChaosF.S7
