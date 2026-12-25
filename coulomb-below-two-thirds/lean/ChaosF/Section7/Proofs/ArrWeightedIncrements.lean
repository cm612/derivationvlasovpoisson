module

public import ChaosF.Section7.Proofs.ArrWeightedSource
public import ChaosF.Section7.Proofs.ArrWeightedCentered

/-! # Increments of the centered impulse from independent sources -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

noncomputable def arr_weighted_Z {α : Type} [MeasurableSpace α] (μ : Measure α)
    {N : ℕ} (J : Finset (Fin N)) (g : ℝ → α → Pos) (a t : ℝ) (Z : Fin N → α) : Pos :=
  ∫ u in a..t, ∑ i ∈ J, (g u (Z i) - ∫ z, g u z ∂μ)

section

variable {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  {N : ℕ} (J : Finset (Fin N)) (g : ℝ → α → Pos)
  (hg : Measurable (Function.uncurry g)) {a b M : ℝ}

include hg

theorem arr_weighted_Z_as_sum (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) (Z : Fin N → α) :
    arr_weighted_Z μ J g a b Z =
      ∑ i ∈ J, (arr_weighted_ui g a b (Z i) - ∫ z, arr_weighted_ui g a b z ∂μ) := by
  unfold arr_weighted_Z
  rw [intervalIntegral.integral_finsetSum
    (fun i _ => arr_weighted_ui_center_integrable g μ hg hab hb (Z i))]
  exact Finset.sum_congr rfl fun i _ => arr_weighted_ui_center g μ hg hab hb (Z i)

private theorem arr_weighted_Z_add_adjacent {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hb : ∀ t ∈ Icc a v, ∀ z, ‖g t z‖ ≤ M) (Z : Fin N → α) :
    arr_weighted_Z μ J g a u Z + arr_weighted_Z μ J g u v Z =
      arr_weighted_Z μ J g a v Z := by
  let f := fun i (t : ℝ) => g t (Z i) - ∫ z, g t z ∂μ
  have he : (fun t => ∑ i ∈ J, f i t) = ∑ i ∈ J, f i :=
    funext fun t => (Finset.sum_apply t J f).symm
  change (∫ t in a..u, ∑ i ∈ J, f i t) + (∫ t in u..v, ∑ i ∈ J, f i t) =
    ∫ t in a..v, ∑ i ∈ J, f i t
  simp_rw [he]
  exact intervalIntegral.integral_add_adjacent_intervals
    (IntervalIntegrable.sum J fun i _ =>
      arr_weighted_ui_center_integrable g μ hg hau
        (fun t ht => hb t ⟨ht.1, ht.2.trans huv⟩) (Z i))
    (IntervalIntegrable.sum J fun i _ =>
      arr_weighted_ui_center_integrable g μ hg huv
        (fun t ht => hb t ⟨hau.trans ht.1, ht.2⟩) (Z i))

theorem arr_weighted_increments (_hab : a ≤ b) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) :
    let F := arr_weighted_Z μ J g a
    (∀ u ∈ Icc a b, Measurable (F u)) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b,
        (∀ Z, ‖F v Z - F u Z‖ ≤ (2 * N * M) * (v-u)) ∧
        (∫ Z, ‖F v Z - F u Z‖^2 ∂(Measure.pi fun _ : Fin N => μ)) ≤
          N * ∫ z, ‖arr_weighted_ui g u v z‖^2 ∂μ := by
  intro F
  have ht (u : ℝ) (hu : u ∈ Icc a b) : ∀ t ∈ Icc a u, ∀ z, ‖g t z‖ ≤ M :=
    fun t htu => hb t ⟨htu.1,htu.2.trans hu.2⟩
  constructor
  · intro u hu
    have he : F u = fun Z => ∑ i ∈ J, (arr_weighted_ui g a u (Z i) -
        ∫ z, arr_weighted_ui g a u z ∂μ) :=
      funext (arr_weighted_Z_as_sum μ J g hg hu.1 (ht u hu))
    rw [he]
    exact Finset.measurable_sum J fun i _ =>
      ((arr_weighted_ui_meas g hg hu.1).comp (measurable_pi_apply i)).sub measurable_const
  · intro u hu v hv
    have hv' : v ∈ Icc a b := ⟨hu.1.trans hv.1,hv.2⟩
    have huv : ∀ t ∈ Icc u v, ∀ z, ‖g t z‖ ≤ M :=
      fun t htu => hb t ⟨hu.1.trans htu.1,htu.2.trans hv.2⟩
    let X := arr_weighted_ui g u v
    have he (Z : Fin N → α) : F v Z - F u Z =
        ∑ i ∈ J, (X (Z i) - ∫ z, X z ∂μ) := by
      have ha' := arr_weighted_Z_add_adjacent μ J g hg hu.1 hv.1 (ht v hv') Z
      change arr_weighted_Z μ J g a v Z - arr_weighted_Z μ J g a u Z = _
      rw [← ha', add_sub_cancel_left]
      exact arr_weighted_Z_as_sum μ J g hg hv.1 huv Z
    refine ⟨?_, ?_⟩
    · intro Z
      have hX (z : α) : ‖X z‖ ≤ (v-u)*M := arr_weighted_ui_bound g hv.1 huv z
      have hmean : ‖∫ z, X z ∂μ‖ ≤ (v-u)*M := by
        simpa only [probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hX))
      rw [he]
      calc
        _ ≤ ∑ i ∈ J, ‖X (Z i) - ∫ z, X z ∂μ‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ J, (2 * ((v-u)*M)) := Finset.sum_le_sum fun i _ =>
          ((norm_sub_le _ _).trans (add_le_add (hX (Z i)) hmean)).trans_eq (by ring)
        _ = (J.card : ℝ) * (2 * ((v-u)*M)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * N * M) * (v-u) := by
          have hc : (J.card : ℝ) ≤ N := by
            exact_mod_cast (by simpa using Finset.card_le_univ J : J.card ≤ N)
          calc
            _ ≤ (N : ℝ) * (2 * ((v-u)*M)) :=
              mul_le_mul_of_nonneg_right hc
                (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hv.1) hM))
            _ = _ := by ring
    · simp_rw [he]
      exact arr_weighted_centered μ J X (arr_weighted_ui_mem g μ hg hv.1 huv)

end

end ChaosF.Proofs
