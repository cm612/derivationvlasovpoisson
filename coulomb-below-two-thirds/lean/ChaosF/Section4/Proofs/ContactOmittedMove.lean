module
public import ChaosF.Section4.Proofs.MissOmitted

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Absolute displacement of all omitted sources is controlled by their
physical velocity budget and the bounded mean-field acceleration. -/
theorem contact_omitted_move_subset {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (hh : 0<I.h) (hh1 : I.h≤1) (S : Finset (Fin N)) (B : ℝ)
    (hBudget : ∑ j∈S,(1+‖(Z I.a j).2‖+‖(Z I.b j).2‖+I.h⁻¹*∫ u in I.a..I.b,‖(Z u j).2‖)≤B) (back : Bool) (u : ℝ) (hu : u∈Icc I.a I.b) :
    ∑ k∈S, ‖(Z u k).1-(I.ref E Z back u k).1‖ ≤ (1+Cf)*I.h*B := by
  let s := I.from' back
  let v := fun k : Fin N => ∫ w in I.a..I.b, ‖(Z w k).2‖
  let A := fun k : Fin N => 1+‖(Z I.a k).2‖+‖(Z I.b k).2‖+I.h⁻¹*v k
  have hv (k : Fin N) : 0≤v k := intervalIntegral.integral_nonneg ht.order fun _ _ => norm_nonneg _
  have hz (k : Fin N) : ‖(Z s k).2‖≤‖(Z I.a k).2‖+‖(Z I.b k).2‖ := by
    cases back <;> simp [s,Step.from'] <;> positivity
  have hpt (k : Fin N) : ‖(Z u k).1-(I.ref E Z back u k).1‖ ≤ (1+Cf)*I.h*A k := by
    have h1 := miss_physical_move E Z hZ I.a I.b s u (miss_from_mem ht back) hu k
    have h2 := miss_reference_move I E Z hE ht hh back k u hu
    -- Write the difference through the common launch position.
    have htri' : ‖(Z u k).1-(I.ref E Z back u k).1‖ ≤
        ‖(Z u k).1-(Z s k).1‖+‖(I.ref E Z back u k).1-(Z s k).1‖ := by
      rw [show (Z u k).1-(I.ref E Z back u k).1 =
        ((Z u k).1-(Z s k).1)-((I.ref E Z back u k).1-(Z s k).1) by abel]
      exact norm_sub_le _ _
    refine htri'.trans ((add_le_add h1 h2).trans ?_)
    have hCf := hE.data.C_pos
    have hbase : v k+I.h*(‖(Z s k).2‖+Cf*I.h) ≤ v k+I.h*(‖(Z I.a k).2‖+‖(Z I.b k).2‖+Cf) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hz k) (by nlinarith [mul_nonneg hCf.le (sub_nonneg.mpr hh1)])) hh.le)
    have hA : 0≤A k := by have := hv k; unfold A; positivity
    refine hbase.trans ?_
    have hAeq : I.h*A k = I.h+I.h*‖(Z I.a k).2‖+I.h*‖(Z I.b k).2‖+v k := by unfold A; field_simp [hh.ne']
    have hC : 0≤Cf*(I.h*A k) := mul_nonneg hCf.le (mul_nonneg hh.le hA)
    have hC' : Cf*I.h≤Cf*(I.h*A k) := by
      apply mul_le_mul_of_nonneg_left _ hCf.le
      rw [hAeq]
      linarith [hv k,mul_nonneg hh.le (norm_nonneg (Z I.a k).2),mul_nonneg hh.le (norm_nonneg (Z I.b k).2)]
    rw [show (1+Cf)*I.h*A k=(I.h*A k)+Cf*(I.h*A k) by ring]
    rw [hAeq] at hC' ⊢
    nlinarith
  calc
    _ ≤ ∑ k∈S,(1+Cf)*I.h*A k := sum_le_sum fun k _ => hpt k
    _ = (1+Cf)*I.h*∑ k∈S,A k := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by have := hE.data.C_pos; positivity)
end ChaosF.Proofs
