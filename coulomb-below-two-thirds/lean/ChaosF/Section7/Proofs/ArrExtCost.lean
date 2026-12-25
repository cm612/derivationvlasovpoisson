module

public import ChaosF.Section7.Proofs.ArrExtMark
public import ChaosF.Section7.Proofs.ArrExtMeas
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # A price depending on one prescribed intermediate mark -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

noncomputable def arr_ext_V (N : ℕ) (v : Pos) (y : Phase) : ℝ :=
  (scTau N^3+‖v-y.2‖)⁻¹

noncomputable def arr_ext_cost {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (A : Phase → ℝ) (z : Phase) (w : Fin 2 → Phase) : ℝ :=
  arr_rep_tw F L b z (w 0) *
    ((A (w 0) + A z + L.sq*(1+arr_ext_V N z.2 (w 0))) +
      L.sq*(arr_ext_V N (w 0).2 (w 1)+arr_ext_V N z.2 (w 1)))

def arr_ext_E {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) : Set (Fin 2 → Phase) :=
  arr_probe_coarse N F (L.I.from' b) L.I.b L.T' (arr_rep_speed F L b (n:=0) (8*logScale N^2))

noncomputable def arr_ext_P {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (A : Phase → ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ w in arr_ext_E F L b, ENNReal.ofReal (arr_ext_cost F L b A z w)
    ∂Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)

theorem arr_ext_tw_meas {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    (h : Measurable (Function.uncurry (coarseB F N (L.I.from' b)))) :
    Measurable (Function.uncurry (arr_rep_tw F L b)) :=
  measurable_const.min h

theorem arr_ext_tw_nn {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (z x : Phase) :
    0 ≤ arr_rep_tw F L b z x := le_min zero_le_one (coarseB_nonneg _ _ _ _ _)

theorem arr_ext_tw_symm {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (z x : Phase) :
    arr_rep_tw F L b z x = arr_rep_tw F L b x z :=
  congrArg (min (1:ℝ)) (coarseB_symm F N (L.I.from' b) z x)

theorem arr_ext_V_nn (N : ℕ) (v : Pos) (x : Phase) : 0 ≤ arr_ext_V N v x := by
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold arr_ext_V
  positivity

theorem arr_ext_V_meas (N : ℕ) : Measurable (Function.uncurry (arr_ext_V N)) := by
  unfold Function.uncurry arr_ext_V
  fun_prop

theorem arr_ext_cost_nn {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {A : Phase → ℝ} (ha : ∀ x, 0 ≤ A x) (z : Phase) (w : Fin 2 → Phase) :
    0 ≤ arr_ext_cost F L b A z w := by
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  have h := arr_ext_V_nn N
  unfold arr_ext_cost
  apply mul_nonneg (arr_ext_tw_nn ..)
  exact add_nonneg (add_nonneg (add_nonneg (ha _) (ha _))
    (mul_nonneg hs (add_nonneg zero_le_one (h _ _))))
    (mul_nonneg hs (add_nonneg (h _ _) (h _ _)))

end ChaosF.Proofs
