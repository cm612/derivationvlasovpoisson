module

public import RieszChaos.ProofsB.Cut.SwcSum

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- Single-edge cost in E3, with no sum over labels. -/
def cut_switch_edge_input : Prop := ∀ D : CutTrial, cut_uniform D (cut_swc_edge_scale D.row)
  fun n N s B =>
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let Δ := fun (Z : Config N) (i : Fin N) =>
      ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
    let X := fun i j u Z =>
      |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
          fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)|
    (∀ i j : Fin N, i < j → IntervalIntegrable (fun u => ∫ Z, X i j u Z ∂μ) volume 0 h) ∧
    (∀ i j : Fin N, i < j → ∀ e ∈ cut_twoVisitFactors i j,
      (∀ u ∈ Icc 0 h, Integrable (cut_swc_edge D n s i j e u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) volume 0 h ∧
      (∫ u in (0 : ℝ)..h, ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) ≤ B)

/-- E3 with constants uniform in s. -/
theorem cut_switch_assembly (h : cut_switch_edge_input) : cut_E3 := by
  intro D
  unfold cut_uniform
  filter_upwards [h D] with n hn
  intro η hη
  obtain ⟨C,hC,H⟩ := hn η hη
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1 : ℕ)] with N hN hn'
  intro s hs
  obtain ⟨hi,hb⟩ := hN s hs
  have he : 0 ≤ cut_swc_edge_scale D.row N := by
    unfold cut_swc_edge_scale signM signH signRstar signB signm lengthScale
    dsimp only
    positivity
  refine (cut_swc_sum_edges D n hn' s (B := C * (N:ℝ)^η * cut_swc_edge_scale D.row N) (by positivity) hi hb).trans_eq ?_
  rw [cut_swc_scale_eq_edge _ hn']
  ring

end RieszChaos.ProofsB
