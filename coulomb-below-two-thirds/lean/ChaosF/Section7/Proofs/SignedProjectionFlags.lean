module

public import ChaosF.Section7.Proofs.SignedReplaceTail
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set
open scoped ENNReal

/-- Projection flags are paid with the same envelope as the clipped
sources. Their contribution to the expectation uses the unprojected
second moment, including when an individual source exceeded the cap. -/
theorem signed_projection_flags_tail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : ι → Ω → Phase) (hX : ∀ i, Measurable (X i))
    (hXi : ∀ i, Integrable (fun z => ‖X i z‖^2) μ)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (T A : ℝ) (hT : 0 < T) (hA : 0 ≤ A)
    (D : Ω → ℝ) (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hDcap : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hDdom : ∀ z, A*(∑ i, π i*min T ‖X i z‖) ≤ D z)
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t) (hvar : (n:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let ν := Measure.pi fun _ : Fin n => μ
    let Y := fun z => A*∑ i, π i * (if T < ‖X i z‖ then T else 0)
    let M := (n:ℝ)*(A/T)*∑ i, π i*(∫ z, ‖X i z‖^2 ∂μ)
    ν {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ ∑ j, Y (Z j)} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let ν := Measure.pi fun _ : Fin n => μ
  let Y := fun z => A*∑ i, π i * (if T < ‖X i z‖ then T else 0)
  let F := fun Z : Fin n → Ω => ∑ j, Y (Z j)
  let M := (n:ℝ)*(A/T)*∑ i, π i*(∫ z, ‖X i z‖^2 ∂μ)
  have hy (z) : 0 ≤ Y z := mul_nonneg hA (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hπ i) (by split_ifs <;> positivity))
  have hYm : Measurable Y :=
    (Finset.measurable_sum _ fun i _ =>
      (Measurable.ite (measurableSet_lt measurable_const (hX i).norm) measurable_const
        measurable_const).const_mul (π i)).const_mul A
  have hYD (z) : Y z ≤ D z := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hA).trans (hDdom z)
    apply mul_le_mul_of_nonneg_left _ (hπ i)
    split_ifs with hx
    · rw [min_eq_left hx.le]
    · exact le_min hT.le (norm_nonneg _)
  have hFz (Z) : 0 ≤ F Z := Finset.sum_nonneg fun j _ => hy _
  have hFb (Z) : |F Z| ≤ (n:ℝ)*b := by
    rw [abs_of_nonneg (hFz Z)]
    exact (Finset.sum_le_sum fun j _ => (hYD _).trans (hDcap _).2).trans_eq (by simp [nsmul_eq_mul])
  have hFm : Measurable F := Finset.measurable_sum _ fun j _ => hYm.comp (measurable_pi_apply j)
  have hFrep (j : Fin n) (Z Z') (he : ∀ k, k≠j → Z k=Z' k) :
      |F Z-F Z'| ≤ D (Z j)+D (Z' j) := by
    unfold F
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · exact (abs_sub _ _).trans (by simpa [abs_of_nonneg (hy _)] using add_le_add (hYD (Z j)) (hYD (Z' j)))
    · intro k _ hk
      rw [he k hk,sub_self]
    · simp
  have hYmean : ∫ z, Y z ∂μ ≤ (A/T)*∑ i, π i*(∫ z, ‖X i z‖^2 ∂μ) := by
    have hbound (i z) : (if T < ‖X i z‖ then T else 0) ≤ ‖X i z‖^2/T := by
      split_ifs with h
      · exact (le_div_iff₀ hT).mpr (by nlinarith [sq_nonneg (‖X i z‖-T)])
      · positivity
    have hi : Integrable (fun z => (A/T)*∑ i, π i*‖X i z‖^2) μ :=
      (integrable_finsetSum _ fun i _ => (hXi i).const_mul _).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ hy) hi (ae_of_all _ fun z => ?_)).trans_eq ?_
    · calc
        _ ≤ A*∑ i, π i*(‖X i z‖^2/T) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i z) (hπ i)) hA
        _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    · rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hXi i).const_mul _)]
      simp_rw [integral_const_mul]
  have hYi : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable b
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hy z)]; exact (hYD z).trans (hDcap z).2)
  have hμF : ∫ Z, F Z ∂ν ≤ M := by
    unfold F
    have hpres (j : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) j
    have hYj (j : Fin n) : Integrable (fun Z : Fin n → Ω => Y (Z j)) ν :=
      (hpres j).integrable_comp_of_integrable hYi
    rw [integral_finsetSum Finset.univ (fun j _ => hYj j)]
    have he (j) : (∫ Z : Fin n → Ω, Y (Z j) ∂ν) = ∫ z, Y z ∂μ := by
      have hp := integral_map (hpres j).measurable.aemeasurable (f:=Y)
        (by rw [(hpres j).map_eq]; exact hYi.aestronglyMeasurable)
      rw [(hpres j).map_eq] at hp
      exact hp.symm
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simpa [M,mul_assoc] using mul_le_mul_of_nonneg_left hYmean (Nat.cast_nonneg n)
  refine (measure_mono (show {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z} ⊆
    {Z | Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z-∫ Z', F Z' ∂ν} from ?_)).trans
      (signed_replace_tail μ D hD b hb hDcap F hFm _ hFb hFrep V t hV ht hvar)
  intro Z hZ
  change _ ≤ F Z-∫ Z', F Z' ∂ν
  change M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z at hZ
  linarith

end ChaosF.S7
