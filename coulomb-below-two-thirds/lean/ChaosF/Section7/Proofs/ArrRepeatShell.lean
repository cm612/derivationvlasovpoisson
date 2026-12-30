module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrRepeatOccupation

/-! # The dyadic weighted occupation bound for one repeated mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S7
open scoped ENNReal

private lemma arr_repeat_radius_product {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    (min r v)^3 * max r v ≤ r^2 * v^2 := by
  rcases le_total r v with h | h
  · rw [min_eq_left h, max_eq_right h]
    calc
      _ = (r^2 * v) * r := by ring
      _ ≤ (r^2 * v) * v := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · rw [min_eq_right h, max_eq_left h]
    calc
      _ = (v^2 * r) * v := by ring
      _ ≤ (v^2 * r) * r := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

theorem arr_repeat_shell {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s α a b θ : ℝ} (hs : s ∈ paddedWindow T pad)
    (hα : α ≤ a) (hab : a ≤ b) (hb : b ≤ θ) (hw : Icc α θ ⊆ paddedWindow T pad)
    (hsmall : Cf * (θ-α)^2 ≤ 1/4) (x y : Phase) (q τ R : ℝ) (hq : 0 ≤ q)
    (ht : 0 ≤ τ) (hR : 0 < R) (G J : Finset ℝ) (hg : ∀ r ∈ G, 0 < r)
    (hj : ∀ v ∈ J, R ≤ v) :
    (∫⁻ z, (∑ r ∈ G, ENNReal.ofReal (32*q/r^2) * signedOcc φ s a b x (4*r) z) *
      (∑ v ∈ J, ENNReal.ofReal (8*q*τ/v^3) * signedOcc φ s α θ y (8*v) z) ∂RepulsiveChaos.markLaw f s) ≤
      ENNReal.ofReal ((G.card : ℝ)*J.card*
        (2^24*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2))*q^2*τ*(b-a)/R) := by
  let μ := RepulsiveChaos.markLaw f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw f s := by simp [μ]
  let C := coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2
  have hC : 0 ≤ C := add_nonneg (coarseMassK_nonneg Cf cf hf.C_pos.le) (by
    have := hf.C_pos
    positivity)
  let D := 2^24*C*q^2*τ*(b-a)/R
  have hD : 0 ≤ D := by unfold D; positivity
  let a₁ (r : ℝ) := 32*q/r^2
  let a₂ (v : ℝ) := 8*q*τ/v^3
  let A (r : ℝ) := signedOcc φ s a b x (4*r)
  let B (v : ℝ) := signedOcc φ s α θ y (8*v)
  let X (r : ℝ) (z : Phase) := ENNReal.ofReal (a₁ r) * A r z
  let Y (v : ℝ) (z : Phase) := ENNReal.ofReal (a₂ v) * B v z
  have hA (r : ℝ) (hr : r ∈ G) : Measurable (A r) :=
    (signed_occ_lintegral hf hφ hs hab ((Icc_subset_Icc hα hb).trans hw)
      x (4*r) (by have := hg r hr; positivity) μ 1 zero_le_one hμ).1
  have hB (v : ℝ) (hv : v ∈ J) : Measurable (B v) :=
    (signed_occ_lintegral hf hφ hs (hα.trans (hab.trans hb)) hw
      y (8*v) (by have := hR.trans_le (hj v hv); positivity) μ 1 zero_le_one hμ).1
  have hm (r : ℝ) (hr : r ∈ G) (v : ℝ) (hv : v ∈ J) : Measurable (fun z => X r z * Y v z) :=
    (measurable_const.mul (hA r hr)).mul (measurable_const.mul (hB v hv))
  have hterm (r : ℝ) (hr : r ∈ G) (v : ℝ) (hv : v ∈ J) :
      (∫⁻ z, X r z * Y v z ∂μ) ≤ ENNReal.ofReal D := by
    have hr₀ := hg r hr
    have hv₀ := hR.trans_le (hj v hv)
    have ha₁ : 0 ≤ a₁ r := by unfold a₁; positivity
    have ha₂ : 0 ≤ a₂ v := by unfold a₂; positivity
    let E := (b-a)*8*C*(min (4*r) (8*v))^3*max (4*r) (8*v)
    have hE : (∫⁻ z, A r z * B v z ∂μ) ≤ ENNReal.ofReal E :=
      arr_repeat_occupation hf hφ hs hα hab hb hw hsmall x y (4*r) (8*v) (by positivity) (by positivity)
    have hEq (z : Phase) : X r z * Y v z = (ENNReal.ofReal (a₁ r * a₂ v)) * (A r z * B v z) := by
      rw [ENNReal.ofReal_mul ha₁]
      unfold X Y
      ac_rfl
    simp_rw [hEq]
    have hAB : Measurable (fun z => A r z * B v z) := (hA r hr).mul (hB v hv)
    rw [lintegral_const_mul _ hAB]
    have hprod : ENNReal.ofReal (a₁ r * a₂ v) * (∫⁻ z, A r z * B v z ∂μ) ≤
        ENNReal.ofReal (a₁ r * a₂ v) * ENNReal.ofReal E := by gcongr
    refine hprod.trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg ha₁ ha₂)]
    apply ENNReal.ofReal_le_ofReal
    calc
      a₁ r * a₂ v * E =
          (a₁ r * a₂ v * ((b-a)*8*C)) * ((min (4*r) (8*v))^3*max (4*r) (8*v)) := by
        unfold E
        ring
      _ ≤ (a₁ r * a₂ v * ((b-a)*8*C)) * ((4*r)^2 * (8*v)^2) :=
        mul_le_mul_of_nonneg_left (arr_repeat_radius_product (by positivity) (by positivity)) (by positivity)
      _ = 2097152*C*q^2*τ*(b-a)/v := by
        unfold a₁ a₂
        field_simp [hr₀.ne', hv₀.ne']
        ring
      _ ≤ 2097152*C*q^2*τ*(b-a)/R :=
        div_le_div_of_nonneg_left (by positivity) hR (hj v hv)
      _ ≤ D := by
        unfold D
        apply div_le_div_of_nonneg_right _ hR.le
        have hnum : 2097152*C ≤ (2:ℝ)^24*C := mul_le_mul_of_nonneg_right (by norm_num) hC
        gcongr
  change (∫⁻ z, (∑ r ∈ G, X r z)*(∑ v ∈ J, Y v z) ∂μ) ≤ _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [lintegral_finsetSum G (f := fun r z => ∑ v ∈ J, X r z * Y v z)
    (fun r hr => Finset.measurable_sum _ (fun v hv => hm r hr v hv))]
  refine (Finset.sum_le_sum (fun r hr => show
    (∫⁻ z, ∑ v ∈ J, X r z * Y v z ∂μ) ≤ ∑ _v ∈ J, ENNReal.ofReal D from ?_)).trans_eq ?_
  · rw [lintegral_finsetSum J (f := fun v z => X r z * Y v z) (hm r hr)]
    exact Finset.sum_le_sum fun v hv => hterm r hr v hv
  · rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast J.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast G.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold D C
    ring

end ChaosF.Proofs
