module
public import ChaosF.Section5.Proofs.FutureMatrixEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

set_option maxHeartbeats 600000 in
/-- The actual Bker row bound follows from the frozen contact list
on the original source list. There is no deletion of source labels. -/
theorem future_actual_rows {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d)
    (Z : ℝ→Config N) (back : Bool) (δ Λ : ℝ) (m₁ : ℕ) (S₀ : Finset (Fin N))
    (hS : I.IsContactList E Z δ Λ m₁ S₀) (i : Fin N) (hi : i∈S₀) :
    (∑ k∈S₀.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) k))≤
      Λ*(charge N/I.d^3) := by
  let f := fun k u=>charge N/max I.d ‖(I.ref E Z back u i).1-(I.ref E Z back u k).1‖^3
  have hq : 0≤charge N := by unfold charge; positivity
  have hpad := hE.data.pad_pos
  have hw (t : ℝ) (ht : t∈Icc I.a I.b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,ht.1],by linarith [hI.stop,ht.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  have href (k : Fin N) : ContinuousOn (fun u=>I.ref E Z back u k) (Icc I.a I.b) :=
    fun u hu=>(hE.flow.deriv (I.from' back) (hw _ hf) u (hw u hu) (Z (I.from' back) k)).continuousAt.continuousWithinAt
  have hcont (k : Fin N) : ContinuousOn (f k) (Icc I.a I.b) := by
    unfold f
    apply continuousOn_const.div (((show ContinuousOn (fun _ : ℝ=>I.d) (Icc I.a I.b) from continuousOn_const).sup ((href i).fst.sub (href k).fst).norm).pow 3)
    intro u hu
    exact ne_of_gt (pow_pos (hd.trans_le (le_max_left _ _)) 3)
  have hfi (k : Fin N) : IntervalIntegrable (f k) volume I.a I.b := (hcont k).intervalIntegrable_of_Icc hI.order
  have hfn (k : Fin N) (u : ℝ) : 0≤f k u := by unfold f; positivity
  have hBn (k : Fin N) : 0≤I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) k) := by
    unfold Step.Bker
    exact mul_nonneg (div_nonneg hq hh.le) (intervalIntegral.integral_nonneg hI.order (fun _ _=>by positivity))
  have he (k : Fin N) : I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) k)=
      I.h⁻¹*(∫ u in I.a..I.b,f k u) := by
    unfold Step.Bker f
    simp only [Step.ref,Env.bar,Step.path,div_eq_mul_inv,intervalIntegral.integral_const_mul]
    ring
  have hsub : S₀.erase i⊆univ.erase i := erase_subset_erase i (subset_univ _)
  calc
    _ ≤ ∑ k∈univ.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) k) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _=>hBn k)
    _ = I.h⁻¹*(∫ u in I.a..I.b,∑ k∈univ.erase i,f k u) := by
      simp_rw [he]
      rw [← mul_sum,intervalIntegral.integral_finsetSum (fun k _=>hfi k)]
    _ ≤ I.h⁻¹*(Λ*(I.h*charge N/I.d^3)) := mul_le_mul_of_nonneg_left ((hS.rows i hi).2 back) (inv_nonneg.mpr hh.le)
    _ = _ := by field_simp

/-- Symmetry and nonnegativity of the shorter matrix even before
applying the product-law event. -/
theorem future_actual_row_matrix_facts {E : Env} {N : ℕ} (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h) (hd : 0<I.d) (back : Bool) :
    (∀ x y,0≤I.Bker E back I.d x y) ∧ (∀ x y,I.Bker E back I.d x y=I.Bker E back I.d y x) := by
  constructor
  · intro x y
    unfold Step.Bker
    exact mul_nonneg (div_nonneg (by unfold charge; positivity) hh.le)
      (intervalIntegral.integral_nonneg hI.order (fun _ _=>by positivity))
  · intro x y; unfold Step.Bker
    congr 1
    apply intervalIntegral.integral_congr
    intro u _; dsimp only; rw [norm_sub_rev]
end ChaosF.Proofs
