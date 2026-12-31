module

public import RieszChaos.ProofsB.Cut.NineFirst
public import RieszChaos.ProofsB.Cut.NineClose

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Raw midpoint fields for a possibly N-dependent law and source. -/
def cut_nine_input (D : CutTrial) (U : ℝ → ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  (∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T →
    Integrable (cut_nine_B U z N s) (productLaw (D.F N) s N)) ∧
  ∃ P Z W, cut_nine_coul_rows D U P Z W ∧
    UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => configL1Norm (D.F N) s (P z N s))
      (fun z N => Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d)

/- Only the raw forcing has to be integrable below the threshold.
The same threshold works for all the shells and observation times. -/
set_option maxHeartbeats 640000 in
theorem cut_nine_total (D : CutTrial) (U : ℝ → ℕ → ℝ → Phase → Phase → ℝ)
    (h : cut_nine_input D U) :
    ∃ A : ℝ → (N : ℕ) → ConfigObservable N,
    (∀ z ∈ cut_coul_midpoint_window, ∀ N, SmoothSymmetricCorrection D.T (D.S N) (A z N)) ∧
    (∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T →
        MicroIntegrable D.T (D.F N) (D.S N) (A z N) (U z N) s) ∧
    (∃ B : ℝ → ℕ → ℝ, (∀ z ∈ cut_coul_midpoint_window, ∀ N s, s ∈ Icc 0 D.T →
      ∀ X, |A z N s X| ≤ B z N) ∧
      ∃ δ : ℝ, 0 < δ ∧ UniformLittlePowerWith cut_coul_midpoint_window δ B (fun _ _ => 1)) ∧
    UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => configL1Norm (D.F N) s (A z N s))
      (fun z N => Real.sqrt ((expScalesCoulomb z).h N)*(expScalesCoulomb z).r N^(expScalesCoulomb z).d +
        (expScalesCoulomb z).L N * (expScalesCoulomb z).H N) ∧
    ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound cut_coul_midpoint_window D.T
      (fun z N s => midResidualL1 D.T (D.F N) (D.S N) (A z N) (U z N) s)
      (fun z N => (expScalesCoulomb z).h N ^ (-(1:ℝ)/2) *
        (expScalesCoulomb z).r N ^ (expScalesCoulomb z).d +
        (N:ℝ)^(-σ) * (expScalesCoulomb z).H N) := by
  obtain ⟨hi,P,Z,W,H,hP⟩ := h
  obtain ⟨hreg,hB,σ,hσ,hr⟩ := cut_nine_coul_close D U H
  obtain ⟨n,hn⟩ := eventually_atTop.1 hreg
  let A := fun z (N : ℕ) => if n ≤ N then cut_nine_truncated P Z z N else fun _ _ => 0
  refine ⟨A,?_,?_,⟨fun _ N => 4*cut_nine_lambda N,?_,hB⟩,?_,σ,hσ,?_⟩
  · intro z hz N
    by_cases HN : n ≤ N
    · simpa only [A,ite_eq_left HN] using (hn N HN z hz).1
    · simpa only [A,ite_eq_right HN] using zero_smoothSymmetricCorrection D.T (D.S N)
  · intro z hz N s hs
    by_cases HN : n ≤ N
    · simpa only [A,ite_eq_left HN] using (hn N HN z hz).2 s hs
    · simp only [A,ite_eq_right HN,MicroIntegrable]
      refine ⟨integrable_zero _ _ _,?_⟩
      simp [particleTransportDerivative]
      exact hi z hz N s hs
  · intro z hz N s hs X
    have hLam : 0 < cut_nine_lambda N := midCutoffLam_pos _ _
    unfold A
    split
    · unfold cut_nine_truncated mthree_cutoff
      split
      · exact (micTrunc_abs_le micLambda_abs_le_two hLam _).trans (by linarith)
      · exact (abs_add_le _ _).trans ((add_le_add (micTrunc_abs_le micLambda_abs_le_two hLam _)
          (micTrunc_abs_le micLambda_abs_le_two hLam _)).trans_eq (by ring))
    · rw [abs_zero]
      positivity
  · intro η hη
    obtain ⟨C,hC,HC⟩ := cut_nine_first D U H hP η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [HC,eventually_ge_atTop n] with N hN hN' z hz s hs
    simpa only [A,ite_eq_left hN'] using hN z hz s hs
  · intro η hη
    obtain ⟨C,hC,HC⟩ := hr η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [HC,eventually_ge_atTop n] with N hN hN' z hz s hs
    simpa only [A,ite_eq_left hN'] using hN z hz s hs

end RieszChaos.ProofsB
