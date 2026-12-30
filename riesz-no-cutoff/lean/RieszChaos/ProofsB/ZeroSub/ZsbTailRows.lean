module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailField

/-! # Integrating weighted majorants on the two-particle space -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

theorem zsb_pair_mass {μ : Measure Phase} [SFinite μ]
    {a : Phase → ℝ} {b : Phase → Phase → ℝ} {A B : ℝ}
    (ha : Measurable a) (hb : Measurable (Function.uncurry b))
    (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z y, 0 ≤ b z y)
    (hai : Integrable a μ) (hA : (∫ z, a z ∂μ) ≤ A)
    (hB : 0 ≤ B) (hbi : ∀ z, Integrable (b z) μ ∧ (∫ y, b z y ∂μ) ≤ B) :
    let c := fun p : Phase × Phase => a p.1 * b p.1 p.2
    Integrable c (μ.prod μ) ∧ (∫ p, c p ∂μ.prod μ) ≤ A * B := by
  let c := fun p : Phase × Phase => a p.1 * b p.1 p.2
  have hc : Measurable c := (ha.comp measurable_fst).mul hb
  have hc0 (z y : Phase) : ‖c (z,y)‖ = c (z,y) :=
    Real.norm_of_nonneg (mul_nonneg (ha0 z) (hb0 z y))
  have hle (z : Phase) : (∫ y, c (z,y) ∂μ) ≤ a z * B := by
    dsimp only [c]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbi z).2 (ha0 z)
  have hi : Integrable c (μ.prod μ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z => (hbi z).1.const_mul (a z), ?_⟩
    refine (hai.mul_const B).mono'
      hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [hc0]
    exact hle z
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hai.mul_const B) hle).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hA hB

variable {α T R d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}

theorem zsb_tail_rows (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hd : d ≤ 2-α)
    (H : ZsbFamily α T f F E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ x : Pos, ∀ q : ℝ, 0 ≤ q → q ≤ 1/2 →
        let μ := vlasovMeasure (F n) t
        let b := fun z : Phase => (F n t z)^(-q) * (‖zsbDiff α χ R (x-z.1)‖ +
          ‖rieszField α (F n) t x - regularisedRieszField α χ R (F n) t x‖)
        Integrable b μ ∧ (∫ z, b z ∂μ) ≤ C * R^(1+d) := by
  obtain ⟨B,hB,hb⟩ := zsb_tail_phase hα hχ hd H
  obtain ⟨A,hA,ha⟩ := H.decay 28
  have hM := mul_nonneg (hA.trans (le_max_left A 1)) Zmo.zmoI14_nonneg
  refine ⟨B + max A 1 * Zmo.zmoI14 * B, add_nonneg hB (mul_nonneg hM hB),
    fun R hR hu n hn t ht x q hq hq' => ?_⟩
  have hp := (H.trans n hn).positive t ht
  have hm := H.meas n t ht
  obtain ⟨hi,hi'⟩ := Zmo.zmo_int hm hp hA (ha n hn t ht) hq hq'
  obtain ⟨hj,hj'⟩ := hb R hR hu n hn t ht x q hq hq'
  obtain ⟨hk,hk'⟩ := hb R hR hu n hn t ht x 0 le_rfl (by norm_num)
  simp only [sub_zero, Real.rpow_one] at hk hk'
  let D := ‖rieszField α (F n) t x - regularisedRieszField α χ R (F n) t x‖
  have hD : D ≤ B * R^(1+d) := (zsb_diff_field hα hχ hR (H.prob n t ht) hm x hk).trans hk'
  let b := fun z : Phase => F n t z ^ (-q) * (‖zsbDiff α χ R (x-z.1)‖ + D)
  have he : (fun z => F n t z * b z) = fun z =>
      F n t z ^ (1-q) * ‖zsbDiff α χ R (x-z.1)‖ + F n t z ^ (1-q) * D := by
    funext z
    unfold b
    rw [sub_eq_add_neg (1:ℝ) q, Real.rpow_add (hp z), Real.rpow_one, ← mul_add, mul_assoc]
  have h0 := (H.prob n t ht).1
  refine ⟨zov_withDensity_integrable hm h0 (g := b) (by rw [he]; exact hj.add (hi.mul_const D)), ?_⟩
  change (∫ z, b z ∂oneParticleMeasure (F n t)) ≤ _
  rw [zov_withDensity_integral hm h0, he, integral_add hj (hi.mul_const D), integral_mul_const,
    add_mul B, mul_assoc (max A 1 * Zmo.zmoI14)]
  exact add_le_add hj' (mul_le_mul hi' hD (norm_nonneg _) hM)

#print axioms zsb_pair_mass
#print axioms zsb_tail_rows

end RieszChaos.ProofsB
