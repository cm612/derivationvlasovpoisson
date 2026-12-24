module

public import RepulsiveChaos.Final.Example.Transport
public import RepulsiveChaos.Final.Example.JointField

/-!
# Joint stage (plan `ExampleSplit`, J7)

`ex_joint_stage`: one step of joint regularity for a classical Vlasov-Poisson solution, from
`JointW c k` to `JointW c' (k+1)`, via the transport gain `ex_transport_gain` with zero source `b = 0`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- The zero function is `JointW` of every order and weight. -/
theorem ex_joint_zero_fun {c : ℝ} {k : ℕ} :
    JointW c k (fun (_ : ℝ) (_ : Phase) => (0 : ℝ)) := by
  refine ⟨contDiffOn_const, fun a' b' _ _ => ⟨0, fun j _ t _ z => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [norm_iteratedFDeriv_zero]
  · have hc : (fun p : ℝ × Phase => (fun (_ : ℝ) (_ : Phase) => (0 : ℝ)) p.1 p.2)
        = fun _ : ℝ × Phase => (0 : ℝ) := rfl
    rw [hc, iteratedFDeriv_const_of_ne hj0.ne']
    simp

/-- (J7) One joint stage: `JointW c k f ⇒ JointW c' (k+1) f` for a classical Vlasov-Poisson solution. -/
theorem ex_joint_stage {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f) {c : ℝ}
    (hc : 0 < c) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hz : ZReg 4 c f) (hk : JointW c k f) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' (k + 1) f := by
  have hE : JointB k (fun t x => E f t x) := ex_joint_field hc hk
  have ha : JointP k (fun t z => (z.2, E f t z.1)) := ex_jointP_vlasov hE
  have hz' : ZReg (k + 1) c f := zreg_mono le_rfl (by omega) hz
  have hu' : JointW c (k + 1 - 1) f := by simpa using hk
  have hb' : JointW c (k + 1 - 1) (fun (_ : ℝ) (_ : Phase) => (0 : ℝ)) := by
    simpa using (ex_joint_zero_fun (c := c) (k := k))
  have ha' : JointP (k + 1 - 1) (fun t z => (z.2, E f t z.1)) := by simpa using ha
  have heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasDerivAt (fun s => f s z)
        ((0 : ℝ) - fderiv ℝ (f t) z ((fun t z => (z.2, E f t z.1)) t z)) t := by
    intro t _ z
    rw [zero_sub]
    exact ex_hasDerivAt_time hf t z
  exact ex_transport_gain (k := k + 1) (by omega) hc hu' hb' ha' hz' heq

end RepulsiveChaos.ExampleSplit
