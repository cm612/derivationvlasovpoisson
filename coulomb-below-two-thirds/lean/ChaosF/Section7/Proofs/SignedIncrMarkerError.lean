module
public import ChaosF.Section7.Proofs.MarkerMeasurable

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- The marker comparison only pays the trajectory error at times
when the marker profile is nonzero. A maximizing time is never
selected or differentiated. -/
theorem signed_incr_marker_error (Em : ℝ → ℝ) (X Y : ℝ → Pos)
    (R ε : ℝ) (hR : 0<R) (hε : 0 ≤ ε) (ω : ℝ → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L ω) (hω : ∀ u,0 ≤ ω u ∧ ω u ≤ 1)
    (ψ : Pos → ℝ) (hψ : Integrable ψ) (hψ₀ : ∀ z,0 ≤ ψ z)
    (hψ₁ : ∫ z,ψ z=1) (a b : ℝ) (hab : a ≤ b)
    (hEm : ∀ t,0 ≤ Em t ∧ Em t ≤ 1)
    (hnear : ∀ t ∈ Icc a b, Em t≠0 → ‖X t-Y t‖ ≤ R*ε) :
    |PartF.Level1.markerW Em X R ω ψ a b-PartF.Level1.markerW Em Y R ω ψ a b|  ≤  (L:ℝ)*ε := by
  let J := Icc a b
  letI : Nonempty J := ⟨⟨a,le_rfl,hab⟩⟩
  let A := fun (Z : ℝ → Pos) (t : J) (z : Pos) => Em t*ω (R⁻¹*‖Z t+R • z‖)
  let M := fun (Z : ℝ → Pos) (z : Pos) => ⨆ t,A Z t z
  let D := (L:ℝ)*ε
  have hD : 0 ≤ D := by unfold D; positivity
  have hAc (Z : ℝ → Pos) (t : J) : Continuous (A Z t) :=
    continuous_const.mul (hLip.continuous.comp (continuous_const.mul
      (continuous_const.add (continuous_id.const_smul R)).norm))
  have hA (Z : ℝ → Pos) (t : J) (z : Pos) : 0 ≤ A Z t z ∧ A Z t z ≤ 1 :=
    mul_unit_bounds (hEm t) (hω _)
  have hB (Z : ℝ → Pos) (z : Pos) : BddAbove (range fun t => A Z t z) :=
    ⟨1,by rintro _ ⟨t,rfl⟩; exact (hA Z t z).2⟩
  have hMm (Z : ℝ → Pos) : Measurable (M Z) :=
    (lsc_ciSup_real (A Z) (hAc Z) (hB Z)).measurable
  have hM (Z : ℝ → Pos) (z : Pos) : 0 ≤ M Z z ∧ M Z z ≤ 1 :=
    ⟨(hA Z ⟨a,le_rfl,hab⟩ z).1.trans (le_ciSup (hB Z z) _),ciSup_le (fun t => (hA Z t z).2)⟩
  have hpt (t : J) (z : Pos) : |A X t z-A Y t z| ≤ D := by
    by_cases h0 : Em t=0
    · simpa [A,h0] using hD
    · have hh := hLip.norm_sub_le (R⁻¹*‖X t+R • z‖) (R⁻¹*‖Y t+R • z‖)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le)] at hh
      have hnorm := (abs_norm_sub_norm_le (X t+R • z) (Y t+R • z)).trans_eq
        (congrArg norm (add_sub_add_right_eq_sub (X t) (Y t) (R • z)))
      have hsmall := (mul_le_mul_of_nonneg_left (hnorm.trans (hnear t t.2 h0)) (inv_nonneg.mpr hR.le)).trans_eq
        (by rw [←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul])
      have hωd := hh.trans (mul_le_mul_of_nonneg_left hsmall L.coe_nonneg)
      unfold A
      rw [←mul_sub,abs_mul,abs_of_nonneg (hEm t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hEm t).2).trans hωd
  have hmD (z : Pos) : |M X z-M Y z| ≤ D := by
    rw [abs_le]
    constructor
    · have hh : M Y z ≤ M X z+D := by
        apply ciSup_le
        intro t
        linarith [(abs_le.mp (hpt t z)).1,le_ciSup (hB X z) t]
      linarith
    · have hh : M X z ≤ M Y z+D := by
        apply ciSup_le
        intro t
        linarith [(abs_le.mp (hpt t z)).2,le_ciSup (hB Y z) t]
      linarith
  have hi (Z : ℝ → Pos) : Integrable (fun z => ψ z*M Z z) := by
    apply hψ.mono' (hψ.aestronglyMeasurable.mul (hMm Z).aestronglyMeasurable)
    filter_upwards with z
    change ‖ψ z*M Z z‖ ≤ ψ z
    rw [Real.norm_of_nonneg (mul_nonneg (hψ₀ z) (hM Z z).1)]
    exact mul_le_of_le_one_right (hψ₀ z) (hM Z z).2
  change |(∫ z,ψ z*M X z)-(∫ z,ψ z*M Y z)| ≤ D
  rw [←integral_sub (hi X) (hi Y)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _  ≤  ∫ z,D*ψ z := by
      apply integral_mono ((hi X).sub (hi Y)).abs (hψ.const_mul D)
      intro z
      change |ψ z*M X z-ψ z*M Y z| ≤ D*ψ z
      rw [←mul_sub,abs_mul,abs_of_nonneg (hψ₀ z),mul_comm D]
      exact mul_le_mul_of_nonneg_left (hmD z) (hψ₀ z)
    _ = D := by rw [integral_const_mul,hψ₁,mul_one]

end ChaosF.S7
