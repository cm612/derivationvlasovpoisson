module
public import ChaosF.Section5.Proofs.VisitGramScale
public import ChaosF.Section5.Proofs.VisitWeightMain

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped ENNReal

theorem visit_gram_compare {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ) (W : α → α → ℝ) (C : ℝ) (hC : 0≤C)
    (hWm : Measurable (Function.uncurry W)) (hWb : ∀ z z',0≤W z z' ∧ W z z'≤C)
    (F : α → α → ℝ) (b : ℝ) (hb : 0≤b) (hF : ∀ x y,0≤F x y ∧ F x y≤b*W x y)
    (x x' : α) :
    (N:ℝ)*∫ y,F x y*F x' y ∂μ≤b^2*visitGram μ N W x x' := by
  have hI (z : α) : AEStronglyMeasurable (W z) μ :=
    (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hP : Integrable (fun y=>b^2*(W x y*W x' y)) μ := by
    refine (integrable_const (b^2*C^2)).mono' (((hI x).mul (hI x')).const_mul _) ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (by positivity [(hWb x y).1,(hWb x' y).1])]
    calc
      _ ≤ b^2*(C*C) := mul_le_mul_of_nonneg_left (mul_le_mul (hWb x y).2 (hWb x' y).2 (hWb x' y).1 hC) (sq_nonneg b)
      _ = _ := by ring
  have h := integral_mono_of_nonneg (μ:=μ) (f:=fun y=>F x y*F x' y)
    (Eventually.of_forall fun y=>mul_nonneg (hF x y).1 (hF x' y).1) hP
    (Eventually.of_forall fun y=>by
      calc
        _ ≤ (b*W x y)*(b*W x' y) := mul_le_mul (hF x y).2 (hF x' y).2 (hF x' y).1 (mul_nonneg hb (hWb x y).1)
        _ = _ := by ring)
  rw [integral_const_mul] at h
  unfold visitGram
  convert mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N) using 1 <;> ring

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Enlarging the radius of the visit test enlarges its integrated weight. -/
theorem visit_weight_radius {E : Env} {pad Cf cf t τ r v₀ v : ℝ}
    (hE : E.Good pad Cf cf) (ht : t∈Icc 0 E.T) (hτ : 0≤τ) (hτpad : τ≤pad/2)
    (hr : 0<r) (hv₀ : 0≤v₀) (hv₀v : v₀≤v) (hv : 0<v) (hvτ : v≤τ)
    (A B : ℝ) (hAB : A≤B) (z z' : Phase) :
    let W := fun C : ℝ => τ*r^2+r⁻¹*∫ u in v₀..v,
      if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖≤C*r then
        min 1 (r/v)+min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0
    0≤W A ∧ W A≤W B := by
  let ell := min 1 (r/v)
  have he0 : 0≤ell := le_min zero_le_one (div_nonneg hr.le hv.le)
  have he1 : ell≤1 := min_le_left _ _
  have hp := hE.data.pad_pos
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hwin (u : ℝ) (hu : u∈Icc 0 τ) : t+u∈paddedWindow E.T pad :=
    ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  let J := Icc v₀ v
  let G := fun C=>visitG E t τ r v ell C z z'
  have hGint (C : ℝ) : Integrable (G C) (volume.restrict J) := by
    have hm₀ : Measurable (fun u : ℝ => ((z,z'),u)) := measurable_const.prodMk measurable_id
    have hm₁ := (visitG_measurable hE hτ htW hwin r v ell C).comp hm₀
    have hm : Measurable (G C) := hm₁
    letI : IsFiniteMeasure (volume.restrict J) := Real.isFiniteMeasure_restrict_Icc v₀ v
    refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun u=>by rw [Real.norm_of_nonneg (visitG_bounds E t τ r v ell C hr.le he0 he1 z z' u).1]; exact (visitG_bounds E t τ r v ell C hr.le he0 he1 z z' u).2
  let W := fun C : ℝ => τ*r^2+r⁻¹*∫ u in v₀..v,
      if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖≤C*r then
        ell+min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0
  have hEq (C : ℝ) : W C=τ*r^2+r⁻¹*∫ u in J,G C u := by
    unfold W
    rw [intervalIntegral.integral_of_le hv₀v,← integral_Icc_eq_integral_Ioc]
    congr 2
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [G,visitG,RepulsiveChaos.tpClamp_of_mem (Icc_subset_Icc hv₀ hvτ hu)]
  change 0≤W A ∧ W A≤W B
  rw [hEq A,hEq B]
  refine ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun u=>(visitG_bounds E t τ r v ell A hr.le he0 he1 z z' u).1)),?_⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  apply integral_mono (hGint A) (hGint B)
  intro u
  dsimp only [G,visitG]
  split
  · next h =>
    rw [if_pos (h.trans (mul_le_mul_of_nonneg_right hAB hr.le))]
  · split <;> positivity

end ChaosF.Proofs
