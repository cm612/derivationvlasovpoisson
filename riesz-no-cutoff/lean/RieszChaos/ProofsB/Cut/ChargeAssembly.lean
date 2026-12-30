module
public import RieszChaos.ProofsB.Cut.ChargeBound

public import RieszChaos.ProofsB.Cut.RowFour
public import RieszChaos.ProofsB.Cut.MovingTransport
public import RieszChaos.ProofsB.Cut.TreeRowAssemble

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

private theorem cut_charge_integral_four {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p q r t : X → ℝ} (hp : Integrable p μ) (hq : Integrable q μ) (hr : Integrable r μ)
    (ht : Integrable t μ) {A B : ℝ} (hp' : (∫ z, p z ∂μ) ≤ A) (hq' : (∫ z, q z ∂μ) ≤ B)
    (hr' : (∫ z, r z ∂μ) ≤ A) (ht' : (∫ z, t z ∂μ) ≤ A) :
    (∫ z, (2^63:ℝ)^2 * ((p + q + (r + t)) z) ∂μ) ≤ (2^63:ℝ)^2 * ((A+B)+(A+A)) := by
  rw [integral_const_mul,integral_add' (hp.add hq) (hr.add ht),integral_add' hp hq,
    integral_add' hr ht]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp' hq')
    (add_le_add hr' ht')) (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem cut_charge_assembly (D : CutTrial) (hreg : cut_moving_regular_at D)
    (hx : cut_row_moment_at D) (hr : cut_charge_bound_at D) : cut_row_E7_at D := by
  unfold cut_row_E7_at cut_uniform
  filter_upwards [hx,hr] with n hx hr
  intro η hη
  obtain ⟨A,hA,HA⟩ := hx (64*η) (by positivity)
  obtain ⟨B,hB,HB⟩ := hr (64*η) (by positivity)
  let C := (2^63:ℝ)^2 * ((A+B)+(A+A))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C^(1/64:ℝ),by positivity,?_⟩
  filter_upwards [HA,HB,eventually_ge_atTop (1:ℕ)] with N HA HB hN
  intro s hs
  obtain ⟨hp,hp'⟩ := HA s hs _ (cut_row_pairs N) false (cut_row_pairs_card N) _
    (cut_row_taper_cont D N).measurable (cut_row_taper_bound D hN)
  have hl (b : Bool) := HA s hs _ (cut_row_triples N b) true (cut_row_triples_card N b) _
    (cut_row_gate_cont D N).measurable (cut_row_gate_bound D hN)
  obtain ⟨Y,hq,hq',hy⟩ := HB s hs
  have hm : Measurable (cut_primitive D n N s) :=
    ((hreg n N hN).continuous.comp (show Continuous (fun Z : Config N => (s,Z)) from
      continuous_const.prodMk continuous_id)).measurable
  have hg := ((hp.add hq).add ((hl false).1.add (hl true).1)).const_mul ((2^63:ℝ)^2)
  refine cut_row_norm hm.aestronglyMeasurable hg ?_ hC hN ?_
  · intro Z
    rw [cut_row_split D n N hN hs Z]
    refine (cut_row_four (t := cut_row_rest D n N s Z) le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (hy Z)) le_rfl)
      (sq_nonneg _)
  · exact (cut_charge_integral_four hp hq (hl false).1 (hl true).1 hp' hq'
      (hl false).2 (hl true).2).trans_eq (by unfold C; ring)

end RieszChaos.ProofsB
