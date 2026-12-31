module
public import RieszChaos.ProofsB.SignCore.SgePathPromote
public import RieszChaos.ProofsB.SignCore.SgePathForceUpdate

@[expose] public section
open Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Advance the marks' graph estimate through an actual coordinate update. -/
theorem sge_path_advance (e : SgePathStep) {α : ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N J W t : ℕ} (hN : 1 ≤ N) {κ' : ℝ} (hκ : 0 ≤ κ')
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} (Z : Config N)
    {C D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hw : SgeStepWeights (sgeLabelWeight κ' row N Φ s Z) W C D)
    (hW : sgePathBudget J (t+1) ≤ W)
    (p : Fin N) (S : Finset (Fin N)) (hS : S ⊆ univ.erase p)
    (x : Config N) (P : ℝ → Config N → Phase) (Q : Fin N → ℝ → Config N → Phase)
    (F : PredictionScaledForceDerivInput α χ row N (e.radius row N) J)
    (hcF : ContDiff ℝ J (scaledPredictionQ α χ row N (e.radius row N)
      (signBPrime row N) (signH row N)))
    (hAF : ∀ j, 1 ≤ j → j ≤ J → F.C j * (2 : ℝ)^j * 9 ≤ A)
    (cap : Fin N → ℕ → ℝ)
    (hcap : ∀ q ∈ S, ∀ j ≤ J, 0 ≤ cap q j)
    (hjets : ∀ q ∈ S, ∀ u ∈ Icc 0 (signH row N),
      SgePathTimeJets (fun y v => sgePathOuter α χ row N (e.radius row N)
        (signBPrime row N) (signH row N)
        (sgePathCoordinates row P v y, sgePathCoordinates row (Q q) v y)) J u (cap q))
    (hP : ∀ v ∈ Icc 0 (signH row N), ContDiffAt ℝ J (sgePathCoordinates row P v) x)
    (hQ : ∀ q ∈ S, ∀ v ∈ Icc 0 (signH row N), ContDiffAt ℝ J (sgePathCoordinates row (Q q) v) x)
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
  apply sge_path_promote hw hA hB hD e row hrow hN hW
  intro u hu j hj hjJ a
  have hu' : Icc (0 : ℝ) u ⊆ Icc 0 (signH row N) := Icc_subset_Icc_right hu.2
  have hjJ' : (j : WithTop ℕ∞) ≤ (J : WithTop ℕ∞) := by exact_mod_cast hjJ
  let cF := forceDerivRestrict F hjJ
  have hjets' (q : Fin N) (hq : q ∈ S) : SgePathTimeJets (fun y v =>
      sgePathOuter α χ row N (e.radius row N) (signBPrime row N) (signH row N)
        (sgePathCoordinates row P v y, sgePathCoordinates row (Q q) v y)) j u (cap q) := by
    have h := hjets q hq u hu
    exact ⟨fun v hv => (h.smooth v hv).of_le hjJ',
      fun k hk => h.time k (hk.trans hjJ),
      fun k hk => h.bound k (hk.trans hjJ)⟩
  exact sge_path_force_update e hrow hd hN hj hκ Z hu.1 hu.2 hD hA hB hw
    ((sge_path_budget_step (t := t) hjJ).trans hW) p S hS x a
    (sgePathCoordinates row P) (fun q => sgePathCoordinates row (Q q))
    cF (hcF.of_le hjJ') (fun k hk hkj => hAF k hk (hkj.trans hjJ))
    cap (fun q hq k hk => hcap q hq k (hk.trans hjJ)) hjets'
    (fun v hv => (hP v (hu' hv)).of_le hjJ')
    (fun q hq v hv => (hQ q hq v (hu' hv)).of_le hjJ')
    (fun v hv k hk hkj => hleft v (hu' hv) k hk (hkj.trans hjJ))
    (fun q hq v hv k hk hkj => hright q hq v (hu' hv) k hk (hkj.trans hjJ))
    hcont (fun q hq v hv => hclose q hq v (hu' hv))

#print axioms sge_path_advance

end RieszChaos.ProofsB
