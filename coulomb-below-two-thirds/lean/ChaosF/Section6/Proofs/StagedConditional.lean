module

public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace ChaosF.S6

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-- Signed Bernstein for separate coordinate functions, allowing nonzero means. -/
theorem staged_product_signed {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, Ω i → ℝ)
    (hY : ∀ i, Measurable (Y i)) (b : ℝ) (hb : 0 < b)
    (hyb : ∀ i x, |Y i x| ≤ b)
    (m : ι → ℝ) (hm : ∀ i, |∫ x, Y i x ∂(μ i)| ≤ m i)
    (s : ℝ) (hs : 0 ≤ s) (hvar : ∑ i, ∫ x, (Y i x)^2 ∂(μ i) ≤ s)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi μ {ω | (∑ i, m i) + Real.sqrt (2 * s * t) + (4/3) * b * t ≤
          |∑ i, Y i (ω i)|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  classical
  let a (i : ι) := ∫ x, Y i x ∂(μ i)
  let Q (i : ι) (x : Ω i) := Y i x - a i
  have hYi (i : ι) : Integrable (Y i) (μ i) :=
    Integrable.of_bound (hY i).aestronglyMeasurable b
      (.of_forall fun x => by simpa [Real.norm_eq_abs] using hyb i x)
  have hYi2 (i : ι) : Integrable (fun x => (Y i x)^2) (μ i) :=
    Integrable.of_bound ((hY i).pow_const 2).aestronglyMeasurable (b^2)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        gcongr
        exact hyb i x)
  have ha (i : ι) : |a i| ≤ b := by
    calc
      _ ≤ ∫ x, |Y i x| ∂(μ i) := abs_integral_le_integral_abs
      _ ≤ ∫ _x : Ω i, b ∂(μ i) :=
        integral_mono (hYi i).abs (integrable_const _) (hyb i)
      _ = b := by simp
  have hQm (i : ι) : Measurable (Q i) := (hY i).sub measurable_const
  have hQmean (i : ι) : ∫ x, Q i x ∂(μ i) = 0 := by
    simp [Q, a, integral_sub (hYi i) (integrable_const _)]
  have hQb (i : ι) (x : Ω i) : |Q i x| ≤ 2*b := by
    exact (abs_sub _ _).trans (by linarith [hyb i x, ha i])
  have hQvar (i : ι) : ∫ x, Q i x ^ 2 ∂(μ i) ≤ ∫ x, Y i x ^ 2 ∂(μ i) := by
    have ht1 : Integrable (fun x => (2 * a i) * Y i x) (μ i) := (hYi i).const_mul _
    have hrew : (fun x => Q i x ^ 2) = fun x => Y i x ^ 2 - (2 * a i) * Y i x + a i ^ 2 := by
      funext x
      dsimp [Q]
      ring
    rw [hrew]
    have h1 := integral_add (f := fun x => Y i x ^ 2 - (2 * a i) * Y i x)
      (g := fun _ => a i ^ 2) ((hYi2 i).sub ht1) (integrable_const _)
    rw [h1, integral_sub (hYi2 i) ht1, integral_const_mul]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change _ - (2 * a i) * a i + a i ^ 2 ≤ _
    nlinarith [sq_nonneg (a i)]
  let e := (Fintype.equivFin ι).symm
  let U (j : Fin (Fintype.card ι)) (ω : ∀ i, Ω i) := Q (e j) (ω (e j))
  have hId : iIndepFun (fun i (ω : ∀ i, Ω i) => Q i (ω i)) (Measure.pi μ) :=
    iIndepFun_pi (fun i => (hQm i).aemeasurable)
  have hUind : iIndepFun U (Measure.pi μ) := hId.precomp (g := e) e.injective
  have hUvar : ∑ j, ∫ ω, U j ω ^ 2 ∂(Measure.pi μ) ≤ s := by
    rw [show (∑ j, ∫ ω, U j ω ^ 2 ∂(Measure.pi μ)) = ∑ i, ∫ x, Q i x ^ 2 ∂(μ i) from ?_]
    · exact (Finset.sum_le_sum fun i _ => hQvar i).trans hvar
    · calc
        _ = ∑ j, ∫ x, Q (e j) x ^ 2 ∂(μ (e j)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hp := measurePreserving_eval μ (e j)
          have hm := ((hQm (e j)).pow_const 2).aestronglyMeasurable (μ := μ (e j))
          rw [← hp.map_eq] at hm ⊢
          exact (integral_map hp.measurable.aemeasurable hm).symm
        _ = _ := e.sum_comp (fun i => ∫ x, Q i x ^ 2 ∂(μ i))
  have hUmean (j : Fin (Fintype.card ι)) : ∫ ω, U j ω ∂(Measure.pi μ) = 0 := by
    have hp := measurePreserving_eval μ (e j)
    have hm := (hQm (e j)).aestronglyMeasurable (μ := μ (e j))
    change (∫ ω, Q (e j) (ω (e j)) ∂(Measure.pi μ)) = 0
    rw [← integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hm), hp.map_eq]
    exact hQmean _
  have hBern := CoulombCutoff.bernstein_signed (Measure.pi μ) U (2*b) s
    (by positivity) hs (fun j => (hQm _).comp (measurable_pi_apply _)) hUind hUmean
    (fun j => .of_forall fun ω => hQb _ _) hUvar t ht
  apply (measure_mono ?_).trans hBern
  intro ω hω
  change (∑ i, m i) + Real.sqrt (2*s*t) + (4/3)*b*t ≤ |∑ i, Y i (ω i)| at hω
  change Real.sqrt (2*s*t) + (2/3)*(2*b)*t ≤ |∑ j, U j ω|
  have hu : (∑ j, U j ω) = ∑ i, Q i (ω i) := e.sum_comp (fun i => Q i (ω i))
  rw [hu]
  have hsum : (∑ i, Y i (ω i)) = (∑ i, Q i (ω i)) + ∑ i, a i := by
    simp [Q, Finset.sum_sub_distrib]
  have hab : |∑ i, a i| ≤ ∑ i, m i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hm i)
  rw [hsum] at hω
  linarith [abs_add_le (∑ i, Q i (ω i)) (∑ i, a i)]

/-- Freeze the complement of a class. Independence is only used in each
slice of the split product measure. -/
theorem staged_class_tail {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (C : Finset ι) (Y : ι → (∀ i, Ω i) → ℝ)
    (hY : ∀ i, Measurable (Y i))
    (hdep : ∀ i ∈ C, ∀ ω ω', (∀ j, j = i ∨ j ∉ C → ω j = ω' j) → Y i ω = Y i ω')
    (b : ℝ) (hb : 0 < b) (hcap : ∀ i ω, |Y i ω| ≤ b)
    (m : ι → ℝ) (hm : ∀ i ∈ C, ∀ ω, |∫ x, Y i (Function.update ω i x) ∂(μ i)| ≤ m i)
    (s : ℝ) (hs : 0 ≤ s)
    (hvar : ∀ ω, ∑ i ∈ C, ∫ x, (Y i (Function.update ω i x))^2 ∂(μ i) ≤ s)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi μ {ω | (∑ i ∈ C, m i) + Real.sqrt (2 * s * t) + (4/3) * b * t ≤
          |∑ i ∈ C, Y i ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  classical
  let E := MeasurableEquiv.piEquivPiSubtypeProd Ω (fun i => i ∈ C)
  let A : Set (∀ i, Ω i) := {ω | (∑ i ∈ C, m i) + Real.sqrt (2*s*t) + (4/3)*b*t ≤
    |∑ i ∈ C, Y i ω|}
  change Measure.pi μ A ≤ _
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum C (fun i _ => hY i)))
  have hAm' := hAm.preimage E.symm.measurable
  have hpres := measurePreserving_piEquivPiSubtypeProd μ (fun i => i ∈ C)
  have hpre : A = E ⁻¹' (E.symm ⁻¹' A) := by ext ω; simp
  let μC : Measure (∀ i : {i // i ∈ C}, Ω i.1) := Measure.pi (fun i => μ i.1)
  let μD : Measure (∀ i : {i // i ∉ C}, Ω i.1) := Measure.pi (fun i => μ i.1)
  have hslice (y : ∀ i : {i // i ∉ C}, Ω i.1) :
      μC ((fun x => (x, y)) ⁻¹' (E.symm ⁻¹' A)) ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    let x₀ : ∀ i : {i // i ∈ C}, Ω i.1 :=
      fun i => Classical.choice (nonempty_of_isProbabilityMeasure (μ i.1))
    let ω₀ := E.symm (x₀, y)
    let Z (i : {i // i ∈ C}) (x : Ω i.1) := Y i.1 (Function.update ω₀ i.1 x)
    have hZm (i : {i // i ∈ C}) : Measurable (Z i) := (hY i.1).comp (measurable_update ω₀)
    have hZvar : (∑ i : {i // i ∈ C}, ∫ x, Z i x ^ 2 ∂(μ i.1)) ≤ s := by
      exact (Finset.sum_coe_sort C (fun i => ∫ x, Y i (Function.update ω₀ i x) ^ 2 ∂(μ i))).le.trans (hvar ω₀)
    have hZ := staged_product_signed (fun i : {i // i ∈ C} => μ i.1) Z hZm b hb
      (fun i x => hcap i.1 _) (fun i => m i.1) (fun i => hm i.1 i.2 ω₀) s hs hZvar t ht
    refine (measure_mono ?_).trans hZ
    intro x hx
    change (∑ i ∈ C, m i) + Real.sqrt (2*s*t) + (4/3)*b*t ≤
      |∑ i ∈ C, Y i (E.symm (x, y))| at hx
    simp only [← Finset.sum_coe_sort C] at hx
    have hsum : (∑ i : {i // i ∈ C}, Y i.1 (E.symm (x, y))) = ∑ i, Z i (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply hdep i.1 i.2
      intro j hj
      rcases hj with rfl | hj
      · simp [E, i.2]
      · have hne : j ≠ i.1 := fun h => hj (h ▸ i.2)
        simp [E, ω₀, hj, Function.update_of_ne hne]
    rw [hsum] at hx
    simpa only [Set.mem_ofPred_eq, Finset.sum_coe_sort] using hx
  rw [hpre, hpres.measure_preimage hAm'.nullMeasurableSet, Measure.prod_apply_symm hAm']
  apply le_of_le_of_eq (lintegral_mono ?_ :
    _ ≤ ∫⁻ _y, ENNReal.ofReal (2 * Real.exp (-t)) ∂μD)
  · simp [μD]
  · intro y
    dsimp only
    convert hslice y using 2
    congr 1
    exact Subsingleton.elim _ _

end ChaosF.S6
