module
public import RieszChaos.ProofsB.Mid.MidConditionalFintype
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Freeze a set S of marks in the genuine N-fold product, and sum
the centered impulse over the complementary labels. No union bound:
the complement has cardinality at most N, hence the exact sqrt N cost. -/
theorem mid_conditional_complement {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    (S : Finset (Fin N)) (A : (↥S→X)→X→Pos) (F : (↥S→X)→ℝ≥0∞)
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable F)
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R)
    (hAb : ∀ y x,‖A y x‖≤B) (hAc : ∀ y,∫ x,A y x ∂μ=0)
    (hAr : ∀ y,∫ x,‖A y x‖^2 ∂μ≤R^2) :
    (∫⁻ Z : Fin N→X,F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖∑ k ∈ Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖
      ∂(Measure.pi fun _ : Fin N=>μ)) ≤
      ENNReal.ofReal (Real.sqrt (N:ℝ)*R)*(∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ)) := by
  classical
  let p : Fin N→Prop := fun i=>i∈S
  letI : DecidablePred p := fun i=>Classical.propDecidable (p i)
  letI : Fintype (Subtype p) := Finset.Subtype.fintype S
  letI : Fintype {i // ¬p i} := Subtype.fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>X) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N=>μ) p
  let G (q : (↥S→X)×({i // ¬p i}→X)) : ℝ≥0∞ :=
    F q.1*ENNReal.ofReal ‖∑ k : {i // ¬p i},A q.1 (q.2 k)‖
  have hGm : Measurable G := (hFm.comp measurable_fst).mul
    (Finset.measurable_sum _ (fun k _=>hAm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))).norm.ennreal_ofReal
  have he (Z : Fin N→X) :
      G (e Z)= F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖∑ k ∈ Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖ := by
    unfold G
    change F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖∑ k : {i // ¬p i},A (fun i : ↥S=>Z i) (Z k)‖=_
    rw [← Finset.sum_subtype (p:=fun k=>¬p k) (Finset.univ \ S) (fun a=>by simp [p]) (fun k=>A (fun i : ↥S=>Z i) (Z k))]
  simp_rw [←he]
  rw [hmp.lintegral_comp' hGm.aemeasurable]
  have heF : Subtype.fintype p = Finset.Subtype.fintype S := Subsingleton.elim _ _
  rw [heF]
  have H := mid_conditional_fintype_lintegral (μ:=μ) (ν:=Measure.pi fun _ : ↥S=>μ) (I:={i // ¬p i}) A F hAm hFm hB hR hAb hAc hAr
  have hcard : (Fintype.card {i // ¬p i}:ℝ)≤(N:ℝ) := by
    exact_mod_cast (show Fintype.card {i // ¬p i}≤N by simpa using Fintype.card_subtype_le (fun i : Fin N=>¬p i))
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard) hR)
  exact H.trans (mul_le_mul_of_nonneg_right hc (show (0:ℝ≥0∞)≤∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ) from bot_le))
end RieszChaos.ProofsB
