module

public import ChaosF.Setting.Basic
public import ChaosF.Level1.Defs

@[expose] public section

/-!
# Proof of `marker_properties` (Part F, Level 1, 1.10a)

Frozen statement: `ChaosF/Level1/Markers.lean` (`PartF.Level1.marker_properties`).  This file proves
`ChaosF.Proofs.marker_properties_proof` with the same statement.
-/

open MeasureTheory ProbabilityTheory Set Metric PartF.Level1
open scoped ENNReal

namespace ChaosF.Proofs

/-- The supremum inside `markerW`, for fixed `ξ`. -/
noncomputable def markerSup (E : ℝ → ℝ) (y : ℝ → Pos) (R : ℝ) (ω : ℝ → ℝ) (a T : ℝ) (ξ : Pos) : ℝ :=
  ⨆ t : Icc a T, E t * ω (R⁻¹ * ‖y t + R • ξ‖)

lemma markerW_eq (E : ℝ → ℝ) (x : ℝ → Pos) (R : ℝ) (ω : ℝ → ℝ) (ψ : Pos → ℝ) (a T : ℝ) :
    markerW E x R ω ψ a T = ∫ ξ, ψ ξ * markerSup E x R ω a T ξ := rfl

lemma mul_unit_bounds {e w : ℝ} (he : 0 ≤ e ∧ e ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) : 0 ≤ e * w ∧ e * w ≤ 1 :=
  ⟨mul_nonneg he.1 hw.1, by nlinarith [he.1, he.2, hw.1, hw.2]⟩

lemma markerSup_bounds {E ω : ℝ → ℝ} (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1)
    (y : ℝ → Pos) (R a T : ℝ) (ξ : Pos) :
    0 ≤ markerSup E y R ω a T ξ ∧ markerSup E y R ω a T ξ ≤ 1 := by
  unfold markerSup
  exact ⟨Real.iSup_nonneg fun t => (mul_unit_bounds (hE t) (hω _)).1,
    Real.iSup_le (fun t => (mul_unit_bounds (hE t) (hω _)).2) zero_le_one⟩

lemma lsc_ciSup_real {ι : Type*} {X : Type*} [TopologicalSpace X] (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hb : ∀ x, BddAbove (Set.range fun i => f i x)) : LowerSemicontinuous (fun x => ⨆ i, f i x) := by
  intro x y hy
  rcases isEmpty_or_nonempty ι with h | h
  · refine Filter.Eventually.of_forall fun x' => ?_
    simpa [Real.iSup_of_isEmpty] using hy
  · obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hy
    exact (((hf i).tendsto x).eventually (lt_mem_nhds hi)).mono fun x' hx' =>
      lt_of_lt_of_le hx' (le_ciSup (hb x') i)

lemma markerSup_measurable {E ω : ℝ → ℝ} (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1)
    (hωc : Continuous ω) (y : ℝ → Pos) (R a T : ℝ) : Measurable (markerSup E y R ω a T) := by
  have hc : ∀ t : Icc a T, Continuous (fun ξ : Pos => E t * ω (R⁻¹ * ‖y t + R • ξ‖)) := by
    intro t
    have h1 : Continuous (fun ξ : Pos => R⁻¹ * ‖y t + R • ξ‖) := by fun_prop
    exact continuous_const.mul (hωc.comp h1)
  have hb : ∀ ξ : Pos, BddAbove (Set.range fun t : Icc a T => E t * ω (R⁻¹ * ‖y t + R • ξ‖)) :=
    fun ξ => ⟨1, by rintro _ ⟨s, rfl⟩; exact (mul_unit_bounds (hE s) (hω _)).2⟩
  exact (lsc_ciSup_real (fun t : Icc a T => fun ξ : Pos => E t * ω (R⁻¹ * ‖y t + R • ξ‖)) hc hb).measurable

lemma markerSup_sub_le {E ω : ℝ → ℝ} (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1)
    (y z : ℝ → Pos) (R a T : ℝ) (ξ : Pos) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ Icc a T, |E t * ω (R⁻¹ * ‖y t + R • ξ‖) - E t * ω (R⁻¹ * ‖z t + R • ξ‖)| ≤ c) :
    markerSup E y R ω a T ξ ≤ markerSup E z R ω a T ξ + c := by
  have hz := (markerSup_bounds hE hω z R a T ξ).1
  have hbz : BddAbove (Set.range fun t : Icc a T => E t * ω (R⁻¹ * ‖z t + R • ξ‖)) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact (mul_unit_bounds (hE s) (hω _)).2⟩
  unfold markerSup at hz ⊢
  have key : ∀ t : Icc a T, E t * ω (R⁻¹ * ‖y t + R • ξ‖) ≤
      (⨆ s : Icc a T, E s * ω (R⁻¹ * ‖z s + R • ξ‖)) + c := by
    rintro ⟨t, ht⟩
    have h1 := (abs_le.mp (h t ht)).2
    have h2 : E t * ω (R⁻¹ * ‖z t + R • ξ‖) ≤ ⨆ s : Icc a T, E s * ω (R⁻¹ * ‖z s + R • ξ‖) :=
      le_ciSup (f := fun s : Icc a T => E s * ω (R⁻¹ * ‖z s + R • ξ‖)) hbz ⟨t, ht⟩
    show E t * ω (R⁻¹ * ‖y t + R • ξ‖) ≤ _
    linarith
  exact Real.iSup_le key (by linarith)

/-- **1.10a `marker_properties`** (M0): see `ChaosF/Level1/Markers.lean` for the statement and docstring. -/
theorem marker_properties_proof {R Cω : ℝ} (hR : 0 < R) (E : ℝ → ℝ) (hE : ∀ t, 0 ≤ E t ∧ E t ≤ 1) (ω : ℝ → ℝ)
    (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1) (hω1 : ∀ r, 0 ≤ r → r ≤ 3.2 → ω r = 1) (hω0 : ∀ r, 3.8 ≤ r → ω r = 0)
    (hωL : LipschitzWith (Real.toNNReal Cω) ω) (ψ : Pos → ℝ) (hψ0 : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 / 10 < ‖ξ‖ → ψ ξ = 0)
    (hψ1 : ∫ ξ, ψ ξ = 1) (a T : ℝ) (x x' : ℝ → Pos) :
    (((∃ t ∈ Icc a T, E t = 1 ∧ ‖x t‖ ≤ 3 * R) → markerW E x R ω ψ a T = 1) ∧
      ((∀ t ∈ Icc a T, E t ≠ 0 → 3.9 * R ≤ ‖x t‖) → markerW E x R ω ψ a T = 0) ∧
      ∀ δ : ℝ, 0 ≤ δ → (∀ t ∈ Icc a T, E t ≠ 0 → ‖x t - x' t‖ ≤ δ) →
        |markerW E x R ω ψ a T - markerW E x' R ω ψ a T| ≤ Cω * δ / R) := by
  have hψint : Integrable ψ := by
    by_contra h
    rw [integral_undef h] at hψ1
    norm_num at hψ1
  have hCω : 0 ≤ Cω := by
    by_contra hneg
    push Not at hneg
    have h0 : Real.toNNReal Cω = 0 := Real.toNNReal_of_nonpos hneg.le
    have hd := hωL.dist_le_mul 0 3.8
    rw [h0, hω1 0 le_rfl (by norm_num), hω0 3.8 le_rfl] at hd
    norm_num [Real.dist_eq] at hd
  have hLip : ∀ A B : ℝ, |ω A - ω B| ≤ Cω * |A - B| := by
    intro A B
    have hd := hωL.dist_le_mul A B
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hCω] at hd
    exact hd
  -- (i) the plateau
  have part1 : (∃ t ∈ Icc a T, E t = 1 ∧ ‖x t‖ ≤ 3 * R) → markerW E x R ω ψ a T = 1 := by
    rintro ⟨t₀, ht₀, hE1, hx⟩
    have key : ∀ ξ : Pos, ψ ξ * markerSup E x R ω a T ξ = ψ ξ := by
      intro ξ
      by_cases hξ : ‖ξ‖ ≤ 1 / 10
      · have hsup : markerSup E x R ω a T ξ = 1 := by
          unfold markerSup
          have hbdd : BddAbove (Set.range fun t : Icc a T => E t * ω (R⁻¹ * ‖x t + R • ξ‖)) :=
            ⟨1, by rintro _ ⟨s, rfl⟩; exact (mul_unit_bounds (hE s) (hω _)).2⟩
          refine le_antisymm (Real.iSup_le (fun t => (mul_unit_bounds (hE t) (hω _)).2) zero_le_one) ?_
          refine le_ciSup_of_le hbdd ⟨t₀, ht₀⟩ ?_
          show 1 ≤ E t₀ * ω (R⁻¹ * ‖x t₀ + R • ξ‖)
          have hn : ‖x t₀ + R • ξ‖ ≤ 3.1 * R := by
            have h1 : ‖x t₀ + R • ξ‖ ≤ ‖x t₀‖ + ‖R • ξ‖ := norm_add_le _ _
            rw [norm_smul, Real.norm_of_nonneg hR.le] at h1
            have h2 : R * ‖ξ‖ ≤ R * (1 / 10) := mul_le_mul_of_nonneg_left hξ hR.le
            linarith
          have h32 : R⁻¹ * ‖x t₀ + R • ξ‖ ≤ 3.2 := by
            rw [inv_mul_le_iff₀ hR]; linarith
          have h0 : 0 ≤ R⁻¹ * ‖x t₀ + R • ξ‖ := mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)
          rw [hE1, one_mul, hω1 _ h0 h32]
        rw [hsup, mul_one]
      · rw [hψs ξ (not_le.mp hξ), zero_mul]
    rw [markerW_eq]
    simp only [key]
    exact hψ1
  -- (ii) the avoiding case
  have part2 : (∀ t ∈ Icc a T, E t ≠ 0 → 3.9 * R ≤ ‖x t‖) → markerW E x R ω ψ a T = 0 := by
    intro h
    have key : ∀ ξ : Pos, ψ ξ * markerSup E x R ω a T ξ = 0 := by
      intro ξ
      by_cases hξ : ‖ξ‖ ≤ 1 / 10
      · have hsup : markerSup E x R ω a T ξ = 0 := by
          apply le_antisymm
          · unfold markerSup
            apply Real.iSup_le _ le_rfl
            rintro ⟨t, ht⟩
            show E t * ω (R⁻¹ * ‖x t + R • ξ‖) ≤ 0
            by_cases hEt : E t = 0
            · rw [hEt, zero_mul]
            · have hx := h t ht hEt
              have hn : ‖x t‖ ≤ ‖x t + R • ξ‖ + R * ‖ξ‖ := by
                have h1 := norm_sub_le (x t + R • ξ) (R • ξ)
                rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le] at h1
                exact h1
              have h2 : R * ‖ξ‖ ≤ R * (1 / 10) := mul_le_mul_of_nonneg_left hξ hR.le
              have h3 : 3.8 * R ≤ ‖x t + R • ξ‖ := by linarith
              have h4 : 3.8 ≤ R⁻¹ * ‖x t + R • ξ‖ := by
                have h5 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hR.le)
                have e : R⁻¹ * (3.8 * R) = 3.8 := by field_simp
                linarith
              rw [hω0 _ h4, mul_zero]
          · exact (markerSup_bounds hE hω x R a T ξ).1
        rw [hsup, mul_zero]
      · rw [hψs ξ (not_le.mp hξ), zero_mul]
    rw [markerW_eq]
    simp only [key, integral_zero]
  -- (iii) Lipschitz in the position
  have part3 : ∀ δ : ℝ, 0 ≤ δ → (∀ t ∈ Icc a T, E t ≠ 0 → ‖x t - x' t‖ ≤ δ) →
      |markerW E x R ω ψ a T - markerW E x' R ω ψ a T| ≤ Cω * δ / R := by
    intro δ hδ hd
    have hc : 0 ≤ Cω * δ / R := div_nonneg (mul_nonneg hCω hδ) hR.le
    have hT : ∀ (ξ : Pos) (t : ℝ), t ∈ Icc a T →
        |E t * ω (R⁻¹ * ‖x t + R • ξ‖) - E t * ω (R⁻¹ * ‖x' t + R • ξ‖)| ≤ Cω * δ / R := by
      intro ξ t ht
      by_cases hEt : E t = 0
      · rw [hEt, zero_mul, zero_mul, sub_zero, abs_zero]; exact hc
      · have hdt := hd t ht hEt
        have hAB : |R⁻¹ * ‖x t + R • ξ‖ - R⁻¹ * ‖x' t + R • ξ‖| ≤ R⁻¹ * δ := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR.le)
          calc |‖x t + R • ξ‖ - ‖x' t + R • ξ‖| ≤ ‖(x t + R • ξ) - (x' t + R • ξ)‖ := abs_norm_sub_norm_le _ _
            _ = ‖x t - x' t‖ := by congr 1; abel
            _ ≤ δ := hdt
        rw [← mul_sub, abs_mul, abs_of_nonneg (hE t).1]
        calc E t * |ω (R⁻¹ * ‖x t + R • ξ‖) - ω (R⁻¹ * ‖x' t + R • ξ‖)|
            ≤ 1 * |ω (R⁻¹ * ‖x t + R • ξ‖) - ω (R⁻¹ * ‖x' t + R • ξ‖)| :=
              mul_le_mul_of_nonneg_right (hE t).2 (abs_nonneg _)
          _ ≤ Cω * |R⁻¹ * ‖x t + R • ξ‖ - R⁻¹ * ‖x' t + R • ξ‖| := by rw [one_mul]; exact hLip _ _
          _ ≤ Cω * (R⁻¹ * δ) := mul_le_mul_of_nonneg_left hAB hCω
          _ = Cω * δ / R := by ring
    have hsd : ∀ ξ : Pos, |markerSup E x R ω a T ξ - markerSup E x' R ω a T ξ| ≤ Cω * δ / R := by
      intro ξ
      rw [abs_le]
      constructor
      · have := markerSup_sub_le hE hω x' x R a T ξ hc (fun t ht => by rw [abs_sub_comm]; exact hT ξ t ht)
        linarith
      · have := markerSup_sub_le hE hω x x' R a T ξ hc (fun t ht => hT ξ t ht)
        linarith
    have hint : ∀ y : ℝ → Pos, Integrable (fun ξ : Pos => ψ ξ * markerSup E y R ω a T ξ) := by
      intro y
      refine Integrable.mono' hψint ?_ (ae_of_all _ fun ξ => ?_)
      · exact hψint.aestronglyMeasurable.mul
          (markerSup_measurable hE hω hωL.continuous y R a T).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 ξ)]
        refine mul_le_of_le_one_right (hψ0 ξ) ?_
        rw [abs_of_nonneg (markerSup_bounds hE hω y R a T ξ).1]
        exact (markerSup_bounds hE hω y R a T ξ).2
    have hbound : ∀ ξ : Pos, ‖ψ ξ * markerSup E x R ω a T ξ - ψ ξ * markerSup E x' R ω a T ξ‖
        ≤ ψ ξ * (Cω * δ / R) := by
      intro ξ
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hψ0 ξ)]
      exact mul_le_mul_of_nonneg_left (hsd ξ) (hψ0 ξ)
    rw [markerW_eq, markerW_eq, ← integral_sub (hint x) (hint x'), ← Real.norm_eq_abs]
    calc ‖∫ ξ, (ψ ξ * markerSup E x R ω a T ξ - ψ ξ * markerSup E x' R ω a T ξ)‖
        ≤ ∫ ξ, ψ ξ * (Cω * δ / R) :=
          norm_integral_le_of_norm_le (hψint.mul_const _) (ae_of_all _ hbound)
      _ = Cω * δ / R := by rw [integral_mul_const, hψ1, one_mul]
  exact ⟨part1, part2, part3⟩

end ChaosF.Proofs
