module

public import RieszChaos.ProofsB.BackwardGenerator
public import RieszChaos.ProofsB.BackwardValueContinuity
public import RieszChaos.ProofsB.ParametricDysonWeak

/-!
# Closing `exists_backwardTest_terminal`

Assembly of the concrete backward generator `bp_G` (m7) with:

* the value-component parametric continuity `m6_adjointAction_joint_continuousOn`
  (m6), giving the `param_val` field of the weak parametric generator
  interface of `ParametricDysonWeak`;
* the weak parametric Dyson reduction
  `M6Weak.ParametricDysonAux.exists_backwardTest_terminal_of_weakParametricGenerator`.

The result is the exact frozen conclusion of `exists_backwardTest_terminal`
under `PathLossProfile T f` and `IsVlasovFrame 2 T f Φ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators BoundedContinuousFunction

namespace RieszChaos.ProofsB

noncomputable section

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma bp_abs_value_le_norm (x : CbOne) (z : Phase) :
    |((x : CbOneAmbient).1) z| ≤ ‖x‖ := by
  have h1 : ‖((x : CbOneAmbient).1) z‖ ≤ ‖(x : CbOneAmbient).1‖ :=
    BoundedContinuousFunction.norm_coe_le_norm _ z
  have h2 : ‖(x : CbOneAmbient).1‖ ≤ ‖x‖ := by
    rw [norm_CbOne_eq]
    exact le_max_left _ _
  simpa [Real.norm_eq_abs] using h1.trans h2

lemma bp_deriv_value_le_norm (x : CbOne) (z : Phase) :
    ‖((x : CbOneAmbient).2) z‖ ≤ ‖x‖ := by
  have h1 : ‖((x : CbOneAmbient).2) z‖ ≤ ‖(x : CbOneAmbient).2‖ :=
    BoundedContinuousFunction.norm_coe_le_norm _ z
  have h2 : ‖(x : CbOneAmbient).2‖ ≤ ‖x‖ := by
    rw [norm_CbOne_eq]
    exact le_max_right _ _
  exact h1.trans h2

lemma bp_G_value_eq (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (g : CbOne) (z : Phase) :
    ((bp_G hbase hframe t g : CbOne) : CbOneAmbient).1 z =
      bp_act f Φ t (g : CbOneAmbient).1.toFun z :=
  bp_G_realize hbase hframe ht g z

lemma bp_G_deriv_eq (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (g : CbOne) (z : Phase) :
    ((bp_G hbase hframe t g : CbOne) : CbOneAmbient).2 z =
      fderiv ℝ (bp_act f Φ t (g : CbOneAmbient).1.toFun) z := by
  have hpair := (bp_G hbase hframe t g : CbOne).property
  have hder : ((bp_G hbase hframe t g : CbOne) : CbOneAmbient).2 z =
      fderiv ℝ (((bp_G hbase hframe t g : CbOne) : CbOneAmbient).1.toFun) z :=
    hpair.2 z
  rw [hder]
  congr 1
  funext w
  exact bp_G_value_eq hbase hframe ht g w

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Uniform operator-norm bound on the assembled backward generator. -/
lemma bp_G_norm_bound (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T,
      ‖bp_G hbase hframe t‖ ≤ M := by
  obtain ⟨Crow, hCrow0, hCrow⟩ := pl_transposedKernel_action_bound hbase hframe
  obtain ⟨Cd, hCd0, hCd⟩ := bp_act_fderiv_norm_le_uniform hbase hframe
  refine ⟨max Crow (2 * Cd), le_trans hCrow0 (le_max_left _ _), fun t ht => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans hCrow0 (le_max_left _ _)) ?_
  intro g
  have hgb := isCbOneBound_of_norm_le g (le_refl ‖g‖)
  have hgval : ∀ z : Phase, |((g : CbOneAmbient).1) z| ≤ 2 * ‖g‖ :=
    fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hgb.2.2 z)
  have hgd : ∀ z : Phase, ‖fderiv ℝ ((g : CbOneAmbient).1.toFun) z‖ ≤ 2 * ‖g‖ :=
    fun z => (le_add_of_nonneg_left (abs_nonneg _)).trans (hgb.2.2 z)
  have hvalnorm : ‖((bp_G hbase hframe t g : CbOne) : CbOneAmbient).1‖ ≤
      Crow * ‖g‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hCrow0 (norm_nonneg g))).2
      (fun z => ?_)
    rw [Real.norm_eq_abs, bp_G_value_eq hbase hframe ht g z]
    unfold bp_act
    exact hCrow t ht (g : CbOneAmbient).1.toFun ‖g‖ (norm_nonneg g)
      ((g : CbOneAmbient).1.continuous) (fun z' => bp_abs_value_le_norm g z') z
  have hdernorm : ‖((bp_G hbase hframe t g : CbOne) : CbOneAmbient).2‖ ≤
      Cd * (2 * ‖g‖) := by
    refine (BoundedContinuousFunction.norm_le
      (mul_nonneg hCd0 (by positivity))).2 (fun z => ?_)
    rw [bp_G_deriv_eq hbase hframe ht g z]
    exact hCd t ht (g : CbOneAmbient).1.toFun (2 * ‖g‖) hgb.2.1 hgval hgd z
  rw [norm_CbOne_eq]
  apply max_le
  · calc ‖((bp_G hbase hframe t g : CbOne) : CbOneAmbient).1‖
        ≤ Crow * ‖g‖ := hvalnorm
      _ ≤ max Crow (2 * Cd) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg g)
  · calc ‖((bp_G hbase hframe t g : CbOne) : CbOneAmbient).2‖
        ≤ Cd * (2 * ‖g‖) := hdernorm
      _ = (2 * Cd) * ‖g‖ := by ring
      _ ≤ max Crow (2 * Cd) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- `bp_G` satisfies the weak parametric generator interface. -/
theorem bp_G_isWeakParametricGeneratorFamily (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    M6Weak.IsParametricGeneratorFamily T f Φ (bp_G hbase hframe) where
  realize := fun t ht g z => bp_G_realize hbase hframe ht g z
  bound := bp_G_norm_bound hbase hframe
  param_val := by
    intro u B hB hu_bound hu_val_cont
    let ufib : ℝ → Phase → ℝ := fun t z => ((u t : CbOneAmbient).1) z
    have hufib_cont : ContinuousOn (fun p : ℝ × Phase => ufib p.1 p.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := hu_val_cont
    have hufib_bd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, |ufib t z| ≤ B := by
      intro t ht z
      exact (bp_abs_value_le_norm (u t) z).trans (hu_bound t ht)
    have hcont := m6_adjointAction_joint_continuousOn (f := f) (Φ := Φ)
      hbase hframe hB hufib_cont hufib_bd
    refine hcont.congr fun p hp => ?_
    exact bp_G_realize hbase hframe hp.1 (u p.1) p.2

/-- **Exact frozen statement of `exists_backwardTest_terminal`**, closed. -/
theorem exists_backwardTest_terminal_closed {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) :=
  M6Weak.ParametricDysonAux.exists_backwardTest_terminal_of_weakParametricGenerator hbase hframe
    (bp_G hbase hframe) (bp_G_isWeakParametricGeneratorFamily hbase hframe)

end

end RieszChaos.ProofsB
