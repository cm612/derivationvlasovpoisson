module
public import RieszChaos.ProofsB.SignCore.SgePathAdvance
public import RieszChaos.ProofsB.SignCore.SgePathForceJets

@[expose] public section
open Set Finset

namespace RieszChaos.ProofsB

/-- The analytic and graph estimate for a single actual update, supplied with
the regularity of just the entering paths. -/
theorem sge_path_advance_regular (e : SgePathStep) {α : ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    {N J W t : ℕ} (hN : 1 ≤ N) {κ' : ℝ} (hκ : 0 ≤ κ')
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} (Z : Config N)
    {C D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hw : SgeStepWeights (sgeLabelWeight κ' row N Φ s Z) W C D)
    (hW : sgePathBudget J (t+1) ≤ W)
    (p : Fin N) (S : Finset (Fin N)) (hS : S ⊆ univ.erase p)
    (x : Config N) (P : ℝ → Config N → Phase) (Q : Fin N → ℝ → Config N → Phase)
    (F : PredictionScaledForceDerivInput α χ row N (e.radius row N) J)
    (hAF : ∀ j, 1 ≤ j → j ≤ J → F.C j * (2 : ℝ)^j * 9 ≤ A)
    (hP : ∃ R, 1 ≤ R ∧ SgePathTimeReg (fun y v => sgePathCoordinates row P v y)
      J (signH row N) R)
    (hQ : ∀ q ∈ S, ∃ R, 1 ≤ R ∧ SgePathTimeReg (fun y v => sgePathCoordinates row (Q q) v y)
      J (signH row N) R)
    (hleft : SgePathMajorizes (sgeLabelWeight κ' row N Φ s Z) J (sgePathBudget J t)
      (e.inputScale row N * B) (signH row N) p x (sgePathCoordinates row P))
    (hright : ∀ q ∈ S, SgePathMajorizes (sgeLabelWeight κ' row N Φ s Z) J (sgePathBudget J t)
      (e.inputScale row N * B) (signH row N) q x (sgePathCoordinates row (Q q)))
    (hcont : ∀ q ∈ S, ContinuousOn
      (fun v => predictionMAt row N (e.radius row N) Φ s v (Z p) (Z q))
      (Icc 0 (signH row N)))
    (hclose : ∀ q ∈ S, ∀ v ∈ Icc 0 (signH row N), ∃ ε : ℝ,
      ‖sgePathCoordinates row P v x - sgePathCoordinates row (Q q) v x -
        scalePhase (signBPrime row N) (signH row N) (independentRel Φ s v (Z p) (Z q))‖ ≤ ε ∧
      signBPrime row N * ε * (predictionP row + 1) ≤ e.radius row N / 2) :
    SgePathMajorizes (sgeLabelWeight κ' row N Φ s Z) J (sgePathBudget J (t+1))
      (e.outputScale row N * sgePathStepConstant J A B C D) (signH row N) p x
      (sgeCoordinateUpdate α χ row e p S P Q) := by
  classical
  let l := e.radius row N
  let b := signBPrime row N
  let h := signH row N
  let G := sgePathOuter α χ row N l b h
  have hl : 0 < l := by cases e <;> first | exact signB_pos' row hN | exact signBPrime_pos' row hN
  have hle := signBPrime_le_signB_le_signH row hrow hN
  have hlh : l ≤ h := by cases e <;> first | exact hle.2 | exact hle.1.trans hle.2
  have hcF := contDiff_scaledPredictionQ_of_le (α := α) (row := row) hχ hN hl b h J
  obtain ⟨hg, K, hK, hGb⟩ := sge_path_outer_regular hα hχ hd hN hl hlh F
  have hJet (q : Fin N) (hq : q ∈ S) :=
    sge_path_force_jets (fun y v => sgePathCoordinates row P v y)
      (fun y v => sgePathCoordinates row (Q q) v y) G hK hg hGb hP (hQ q hq)
  let cap (q : Fin N) : ℕ → ℝ := if hq : q ∈ S then Classical.choose (hJet q hq) else 0
  have hcap (q : Fin N) (hq : q ∈ S) := Classical.choose_spec (hJet q hq)
  refine sge_path_advance e hrow hd hN hκ Z hD hA hB hw hW p S hS x P Q F hcF hAF cap
    (fun q hq j _ => by simp only [cap, dite_eq_left hq]; exact (hcap q hq).1 j)
    (fun q hq u hu => by simp only [cap, dite_eq_left hq]; exact (hcap q hq).2 u hu) ?_ ?_
    hleft hright hcont hclose
  · obtain ⟨R, _, hP⟩ := hP
    exact fun v hv => (hP.smooth v hv).contDiffAt
  · intro q hq v hv
    obtain ⟨R, _, hQ⟩ := hQ q hq
    exact (hQ.smooth v hv).contDiffAt

#print axioms sge_path_advance_regular

end RieszChaos.ProofsB
