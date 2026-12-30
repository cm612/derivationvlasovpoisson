module

public import RieszChaos.ProofsB.Cut.ChargeCount
public import RieszChaos.ProofsB.Cut.PackIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset Filter
open scoped Classical

/-- Sum the heterogeneous label budgets before taking the 64th power. -/
theorem cut_charge_integral (D : CutTrial) (hd : cut_charge_disjoint_at D) :
    cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s B =>
      let P := fun Z => cut_pack (fun a => cut_charge_piece D n s a Z) cut_charge_marks 64
        (univ : Finset (CutChargeIndex N))
      Integrable P (productLaw (D.F N) s N) ∧ (∫ Z, P Z ∂productLaw (D.F N) s N) ≤ B := by
  unfold cut_uniform
  filter_upwards [hd] with n H
  intro η hη
  obtain ⟨C,hC,H⟩ := H η hη
  refine ⟨C*8^64,by positivity,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with N H hN
  intro s hs
  let μ := productLaw (D.F N) s N
  let p := fun a : CutChargeIndex N => cut_charge_piece D n s a
  let w := fun a : CutChargeIndex N => ((N:ℝ)^cut_charge_degree a)⁻¹
  let B := C * (N:ℝ)^η * (N:ℝ)^(-192/100:ℝ)
  have hb : 0 ≤ B := by unfold B; positivity
  let G := fun (f : Fin 64 → CutChargeIndex N) (Z : Config N) =>
    if cut_allowed cut_charge_marks univ f then ∏ i, p (f i) Z else 0
  have h (f : Fin 64 → CutChargeIndex N) :
      Integrable (G f) μ ∧ (∫ Z, G f Z ∂μ) ≤ B * ∏ i, w (f i) := by
    unfold G
    by_cases hf : cut_allowed cut_charge_marks univ f
    · simp only [ite_eq_left hf]
      exact H s hs f hf.2
    · simp only [ite_eq_right hf, integral_zero]
      exact ⟨integrable_zero _ _ _,mul_nonneg hb (prod_nonneg fun _ _ => by unfold w; positivity)⟩
  have he (Z : Config N) :
      cut_pack (fun a : CutChargeIndex N => cut_charge_piece D n s a Z) cut_charge_marks 64
        univ = ∑ f, G f Z := cut_pack_tuple cut_charge_marks _ 64 univ
  dsimp only
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun f _ => (h f).1), ?_⟩
  rw [integral_finsetSum _ (fun f _ => (h f).1)]
  calc
    _ ≤ ∑ f : Fin 64 → CutChargeIndex N, B * ∏ i, w (f i) := sum_le_sum fun f _ => (h f).2
    _ = B * ∏ _i : Fin 64, ∑ a, w a := by rw [← mul_sum,Fintype.prod_sum]
    _ = B * (∑ a, w a)^64 := by simp
    _ ≤ B * 8^64 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (cut_charge_count hN) _) hb
    _ = _ := by unfold B; ring

end RieszChaos.ProofsB
