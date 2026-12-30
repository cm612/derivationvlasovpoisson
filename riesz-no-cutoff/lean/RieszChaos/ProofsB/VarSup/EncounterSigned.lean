module

public import RieszChaos.ProofsB.VarSup.EncounterKernel
public import RieszChaos.ProofsB.VarSup.EncounterWindow
public import RieszChaos.ProofsB.VarSup.EncounterScore
public import RieszChaos.ProofsB.RieszFlowPotential

/-! # The integrated interaction on a stable crossing -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {d : VarSupDirections} {α t E S B c F : ℝ}
  {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem varSup_crossing_continuous (hα : 1 < α) (H : VarSupWindow d α t E S B c F f Φ)
    (z z' : Phase) (hne : ∀ s ∈ Icc 0 t, (Φ s 0 z).1 ≠ (Φ s 0 z').1) :
    ContinuousOn (fun s => bKernel (pulledBackKernel α f Φ) s z z') (Icc 0 t) := by
  have hx (x : Phase) : ContinuousOn (fun s => (Φ s 0 x).1) (Icc 0 t) :=
    (show ContinuousOn (fun s => Φ s 0 x) (Icc 0 t) from
      fun s hs => (H.deriv x s hs).continuousWithinAt).fst
  have ht (x y : Phase) (h : ∀ s ∈ Icc 0 t, (Φ s 0 x).1 ≠ (Φ s 0 y).1) :
      ContinuousOn (fun s => pulledBackKernel α f Φ s x y) (Icc 0 t) := by
    have hk : ContinuousOn (fun s => rieszKernel α ((Φ s 0 x).1 - (Φ s 0 y).1)) (Icc 0 t) :=
      fun s hs => (contDiffAt_rieszKernel_one hα (sub_ne_zero.mpr (h s hs))).continuousAt.comp_continuousWithinAt
        (f := fun u => (Φ u 0 x).1 - (Φ u 0 y).1)
        (((hx x).sub (hx y)) s hs)
    exact (H.scorec x).inner (𝕜 := ℝ) (hk.sub (H.fieldc x))
  exact (ht z z' hne).add (ht z' z (fun s hs => (hne s hs).symm))

theorem varSup_crossing_signed (hα : 2 < α ∧ α < 3)
    (H : VarSupWindow d α t E S B c F f Φ)
    {r σ : ℝ} (hr : r ∈ Ioc 0 1) (hr' : r ≤ t/4) (hσ : σ ∈ Icc (t/4) (3*t/4))
    {z z' : Phase}
    (h : ∀ s ∈ Icc 0 t,
      ‖(Φ s 0 z).1-(Φ s 0 z').1-(r • d.e+(s-σ) • d.w)‖ ≤ d.θ*(r+|s-σ|) ∧
      ‖(Φ s 0 z).2-d.v‖ ≤ 4*d.δ ∧ ‖(Φ s 0 z').2-d.v'‖ ≤ 4*d.δ) :
    d.L * r^(1-α) / 8192 ≤ J_kernel (pulledBackKernel α f Φ) t z z' := by
  have hA (s : ℝ) (hs : s ∈ Icc 0 t) :=
    varSup_encounter_score (p := Φ s 0 z) (q := Φ s 0 z')
      d.he d.hcos d.hcos' (h s hs).2.1 (h s hs).2.2 (H.osc s hs)
  have hL := zero_lt_one.trans_le d.hL
  have hcost : t * (2*S*E) ≤ d.L * r^(1-α) / 8192 := by
    apply H.hcost.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply le_mul_of_one_le_right hL.le
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (show 1-α ≤ 0 by linarith [hα.1])
  refine varSup_encounter_kernel hα hr.1 (hr'.trans hσ.1) (by linarith [hσ.2])
    d.hθ.le d.hsmall hL H.hE hcost d.e d.w d.he d.hw d.hor z z' H.field H.score
    (varSup_crossing_continuous (by linarith [hα.1]) H z z' ?_) hA (fun s hs => (h s hs).1)
  intro s hs
  apply sub_ne_zero.mp
  apply norm_pos_iff.mp
  have hl := (varSup_encounter_point hα hr.1 d.hθ.le (by linarith [d.hsmall])
    d.e d.w _ _ d.he d.hw d.hor (hA s hs) (h s hs).1).1
  exact lt_of_lt_of_le (by have := hr.1; positivity) hl

end RieszChaos.ProofsB
