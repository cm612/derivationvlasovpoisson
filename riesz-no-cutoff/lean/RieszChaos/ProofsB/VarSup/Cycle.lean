module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Setting.Prelude

/-! # The four-edge integral for the squared Hilbert–Schmidt norm

Pair the opposite vertices so that rotating the cycle takes one Tonelli
interchange and one swap of two independent copies of the same law.
-/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

noncomputable section
variable {X : Type} [MeasurableSpace X]

def varSupCycle (μ : Measure X) (A B C D : X → X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q : X × X, ∫⁻ r : X × X, (A q.1 r.1 * B r.1 q.2) * (C q.2 r.2 * D r.2 q.1)
    ∂μ.prod μ ∂μ.prod μ

theorem varSupCycle_rotate (μ : Measure X) [SFinite μ] (A B C D : X → X → ℝ≥0∞)
    (ha : Measurable (uncurry A)) (hb : Measurable (uncurry B))
    (hc : Measurable (uncurry C)) (hd : Measurable (uncurry D)) :
    varSupCycle μ A B C D = varSupCycle μ B C D A := by
  unfold varSupCycle
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun r => ?_
    rw [← lintegral_prod_swap]
    refine lintegral_congr fun q => ?_
    simp only [Prod.fst_swap,Prod.snd_swap]
    ac_rfl
  apply Measurable.aemeasurable
  exact ((ha.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hb.comp (measurable_snd.fst.prodMk measurable_fst.snd))).mul
    ((hc.comp (measurable_fst.snd.prodMk measurable_snd.snd)).mul
      (hd.comp (measurable_snd.snd.prodMk measurable_fst.fst)))

theorem varSupCycle_split (μ : Measure X) [SFinite μ] (A B C D : X → X → ℝ≥0∞)
    (ha : Measurable (uncurry A)) (hb : Measurable (uncurry B))
    (hc : Measurable (uncurry C)) (hd : Measurable (uncurry D)) :
    varSupCycle μ A B C D =
      ∫⁻ q : X × X, (∫⁻ y, A q.1 y * B y q.2 ∂μ) * (∫⁻ w, C q.2 w * D w q.1 ∂μ) ∂μ.prod μ := by
  refine lintegral_congr fun q => ?_
  exact lintegral_prod_mul (f:=fun y => A q.1 y * B y q.2) (g:=fun w => C q.2 w * D w q.1)
    (ha.of_uncurry_left.mul hb.of_uncurry_right).aemeasurable
    (hc.of_uncurry_left.mul hd.of_uncurry_right).aemeasurable

theorem varSupCycle_le (μ : Measure X) [IsProbabilityMeasure μ] (A B C D : X → X → ℝ≥0∞)
    (ha : Measurable (uncurry A)) (hb : Measurable (uncurry B))
    (hc : Measurable (uncurry C)) (hd : Measurable (uncurry D))
    (U R : ℝ≥0∞) (hab : ∀ x z, (∫⁻ y, A x y * B y z ∂μ) ≤ U)
    (hC : ∀ w, (∫⁻ z, C z w ∂μ) ≤ R) (hD : ∀ w, (∫⁻ x, D w x ∂μ) ≤ R) :
    varSupCycle μ A B C D ≤ U * (R * R) := by
  rw [varSupCycle_split μ A B C D ha hb hc hd]
  have hm : Measurable (fun p : (X × X) × X => C p.1.2 p.2 * D p.2 p.1.1) :=
    (hc.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hd.comp (measurable_snd.prodMk measurable_fst.fst))
  refine le_trans (lintegral_mono fun q => mul_le_mul_left (hab q.1 q.2) _) ?_
  rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ _w, R * R ∂μ := by
      refine lintegral_mono fun w => ?_
      simp only [mul_comm (C _ w)]
      rw [lintegral_prod_mul (hd.of_uncurry_left (x:=w)).aemeasurable
        (hc.of_uncurry_right (y:=w)).aemeasurable]
      exact mul_le_mul (hD w) (hC w) bot_le bot_le
    _ = _ := by simp

end
end RieszChaos.ProofsB
