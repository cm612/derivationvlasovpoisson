module
public import RieszChaos.ProofsB.SignCore.SgePathCoordinateEq
public import RieszChaos.ProofsB.SignCore.SgePathUpdateReg
public import RieszChaos.ProofsB.SignCore.SgePathOuterRegular

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The crude time jets propagate through every actual background step and
every tested step. This argument takes the independent path regularity as
input and is independent of the good event and of the graph estimates. -/
theorem sge_path_iterates_reg {N J n : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 T) (hT : 0 ≤ T) (i j : Fin N)
    (F : ∀ e : SgePathStep, PredictionScaledForceDerivInput α χ row N (e.radius row N) J)
    (hbase : ∀ p : Fin N, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x u => sgePathCoordinates row (fun v Z => independentPath Φ s v (Z p)) u x)
      J (signH row N) R) :
    (∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p) u x)
      J (signH row N) R) ∧
    (∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x u => sgePathCoordinates row (testedPath α χ row Φ n s N i j p t) u x)
      J (signH row N) R) := by
  let b := signBPrime row N
  let h := signH row N
  let Reg : (Config N → ℝ → Phase) → Prop := fun P => ∃ R, 1 ≤ R ∧ SgePathTimeReg P J h R
  have hh := signH_pos' row hN
  have hle := signBPrime_le_signB_le_signH row hrow hN
  have hforce (e : SgePathStep) :
      let G := sgePathOuter α χ row N (e.radius row N) b h
      ContDiff ℝ (J : ℕ∞) G ∧ ∃ K, 0 ≤ K ∧ ∀ k ≤ J, ∀ z, ‖iteratedFDeriv ℝ k G z‖ ≤ K := by
    have hl : 0 < e.radius row N := by cases e <;> first | exact signB_pos' row hN | exact signBPrime_pos' row hN
    have hlh : e.radius row N ≤ h := by cases e <;> first | exact hle.2 | exact hle.1.trans hle.2
    exact sge_path_outer_regular hα hχ hd hN hl hlh (F e)
  have hreplace {P Q : Config N → ℝ → Phase}
      (he : ∀ u ∈ Icc 0 h, (fun x => P x u) = (fun x => Q x u)) (hP : Reg P) : Reg Q := by
    obtain ⟨R, hR, hP⟩ := hP
    refine ⟨R, hR, ⟨?_, ?_, ?_⟩⟩
    · intro r hr
      rw [← he r hr]
      exact hP.smooth r hr
    · intro k hk x
      exact (hP.time k hk x).congr (fun r hr => by simpa using congrArg (fun F => iteratedFDeriv ℝ k F x) (he r hr).symm)
    · intro k hk hkJ r hr x
      rw [← he r hr]
      exact hP.bound k hk hkJ r hr x
  have hbg (t : ℕ) (p : Fin N) :
      Reg (fun x u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p) u x) := by
    induction t generalizing p with
    | zero => exact hbase p
    | succ t ih =>
        by_cases hp : p ∈ predictionIndexSet i j
        · obtain ⟨hg, K, hK, hbK⟩ := hforce (sgeBackgroundStep n t)
          apply hreplace (fun u hu => (sge_background_coordinates_eq hΦ hχ hrow hN hs hT hu hp).symm)
          exact sge_path_update_reg hh p ((predictionIndexSet i j).erase p)
            (fun x u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p) u x)
            (fun q x u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t q) u x)
            _ hK hg hbK (ih p) (fun q _ => ih q)
        · have hp' : p = i ∨ p = j := by
            by_cases hi : p = i
            · exact Or.inl hi
            · exact Or.inr (Classical.byContradiction fun hj => hp (mem_predictionIndexSet.mpr ⟨hi, hj⟩))
          apply hreplace (P := fun x u => sgePathCoordinates row (fun v Z => independentPath Φ s v (Z p)) u x)
            (fun u hu => ?_) (hbase p)
          funext x
          simp [sgePathCoordinates, backgroundPath, hp']
  refine ⟨hbg, ?_⟩
  intro t p
  induction t with
  | zero => exact hbase p
  | succ t ih =>
      obtain ⟨hg, K, hK, hbK⟩ := hforce .tested
      apply hreplace (fun u hu => (sge_tested_coordinates_eq hΦ hχ hrow hN hs hT hu).symm)
      exact sge_path_update_reg hh p (predictionIndexSet i j)
        (fun x u => sgePathCoordinates row (testedPath α χ row Φ n s N i j p t) u x)
        (fun q x u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j n q) u x)
        _ hK hg hbK ih (fun q _ => hbg n q)

#print axioms sge_path_iterates_reg

end RieszChaos.ProofsB
