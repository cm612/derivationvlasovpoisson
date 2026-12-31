module
public import RieszChaos.ProofsB.SignCore.SgePathAdvanceRegular
public import RieszChaos.ProofsB.SignCore.SgePathIteration
public import RieszChaos.ProofsB.SignCore.SgePathCoordinateEq

@[expose] public section
open Set Finset

namespace RieszChaos.ProofsB
open G

/-- Assemble the graph estimate at one configuration from the regularity and
relative closeness of the actual iterates. -/
theorem sge_path_at {N J n : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hT : 0 ≤ T)
    (hN : 1 ≤ N) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    {κ' s : ℝ} (hκ : 0 ≤ κ') (hs : s ∈ Icc 0 T) {i j : Fin N}
    (Z : Config N) (x : Config N)
    {A B₀ C D : ℝ} (hA : 0 ≤ A) (hB₀ : 1 ≤ B₀) (hD : 0 ≤ D)
    (F : ∀ e : SgePathStep, PredictionScaledForceDerivInput α χ row N (e.radius row N) J)
    (hAF : ∀ e k, 1 ≤ k → k ≤ J → (F e).C k * (2 : ℝ)^k * 9 ≤ A)
    (hw : SgeStepWeights (sgeLabelWeight κ' row N Φ s Z) (sgePathBudget J (n+n)) C D)
    (hseed : ∀ p : Fin N, SgePathMajorizes (sgeLabelWeight κ' row N Φ s Z) J 0 B₀
      (signH row N) p x (sgePathCoordinates row (fun u W => independentPath Φ s u (W p))))
    (hBG : ∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun y u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p) u y)
      J (signH row N) R)
    (hTest : ∀ t p, ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun y u => sgePathCoordinates row (testedPath α χ row Φ n s N i j p t) u y)
      J (signH row N) R)
    (hgeom : let b := signBPrime row N
      let h := signH row N
      let I := fun p q u => scalePhase b h (independentRel Φ s u (Z p) (Z q))
      let BG := fun t p u => sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p) u x
      let Test := fun t p u => sgePathCoordinates row (testedPath α χ row Φ n s N i j p t) u x
      (∀ t < n, ∀ p q u, u ∈ Icc 0 h → ∃ ε : ℝ, ‖BG t p u - BG t q u - I p q u‖ ≤ ε ∧
        b * ε * (predictionP row + 1) ≤ (sgeBackgroundStep n t).radius row N / 2) ∧
      (∀ t < n, ∀ p : Fin N, p = i ∨ p = j → ∀ q u, u ∈ Icc 0 h →
        ∃ ε : ℝ, ‖Test t p u - BG n q u - I p q u‖ ≤ ε ∧ b * ε * (predictionP row + 1) ≤ signB row N / 2)) :
    ∀ p : Fin N, p = i ∨ p = j →
      SgePathMajorizes (sgeLabelWeight κ' row N Φ s Z) J (sgePathBudget J (n+n))
        (sgePathConstants J A C D B₀ (n+n)) (signH row N) p x
        (sgePathCoordinates row (testedPath α χ row Φ n s N i j p n)) := by
  let h := signH row N
  let B := sgePathConstants J A C D B₀
  have hh : h ≤ 1 := signH_le_one' row hrow hN
  have hB1 (t : ℕ) : 1 ≤ B t := hB₀.trans (sge_path_constants_mono J A C D B₀ (Nat.zero_le _))
  have hK (t : ℕ) : sgePathStepConstant J A (B t) C D ≤ B (t+1) := le_max_right _ _
  have hm := sge_path_budget_mono J hJ
  have hOut (e : SgePathStep) : 0 ≤ e.outputScale row N := by
    cases e <;> first | exact zero_le_one | exact (linkD_pos row hN).le
  have hIn1 : 1 ≤ linkD row N := Real.one_le_rpow (by exact_mod_cast hN)
    (by unfold predictionKappa; linarith [predictionA1_pos row hrow])
  have hC (e : SgePathStep) (p q : Fin N) : ContinuousOn
      (fun v => predictionMAt row N (e.radius row N) Φ s v (Z p) (Z q)) (Icc 0 h) := by
    have hl : 0 < e.radius row N := by cases e <;> first | exact signB_pos' row hN | exact signBPrime_pos' row hN
    exact continuousOn_predictionMAt_all hΦ hs hT hh row N _ hN hl (Z p) (Z q)
  refine (sge_path_iterates hw hN hJ hn hB₀ le_rfl x hseed ?_ ?_).2
  · intro t ht p hp hprev
    let e := sgeBackgroundStep n t
    let S := (predictionIndexSet i j).erase p
    have hin : e.inputScale row N = 1 := by
      unfold e sgeBackgroundStep
      split_ifs <;> rfl
    have hS : S ⊆ univ.erase p := fun q hq => mem_erase.mpr ⟨(mem_erase.mp hq).1, mem_univ _⟩
    have hb := sge_path_advance_regular e hrow hd hα hχ hN hκ Z hD hA (hB1 t) hw
      (hm (by omega : t+1 ≤ n+n)) p S hS x
      (backgroundPath α χ row Φ n s N i j t p) (backgroundPath α χ row Φ n s N i j t)
      (F e) (hAF e) (hBG t p) (fun q hq => hBG t q)
      (by simpa only [hin, one_mul] using hprev p hp)
      (fun q hq => by simpa only [hin, one_mul] using hprev q (mem_erase.mp hq).2)
      (fun q hq => hC e p q) (fun q _ u hu => hgeom.1 t ht p q u hu)
    have hb' := hb.relax hw (mul_nonneg (hOut e) (zero_le_one.trans (hB1 (t+1))))
      (mul_le_mul_of_nonneg_left (hK t) (hOut e)) le_rfl (hm (by omega : t+1 ≤ n+n))
    intro u hu k hk hkJ a
    rw [sge_background_coordinates_eq hΦ hχ hrow hN hs hT hu hp]
    exact hb' u hu k hk hkJ a
  · intro t ht p hp hprev hback
    let S := predictionIndexSet i j
    have hS : S ⊆ univ.erase p := by
      intro q hq
      have hq' := mem_predictionIndexSet.mp hq
      exact mem_erase.mpr ⟨fun he => hp.elim (fun hi => hq'.1 (he.trans hi)) (fun hj => hq'.2 (he.trans hj)), mem_univ _⟩
    have hp' := hprev.relax hw (mul_nonneg (zero_le_one.trans hIn1) (zero_le_one.trans (hB1 (n+t))))
      (le_mul_of_one_le_left (zero_le_one.trans (hB1 (n+t))) hIn1) le_rfl (hm (by omega : n+t ≤ n+n))
    have hb := sge_path_advance_regular .tested hrow hd hα hχ hN hκ Z hD hA (hB1 (n+t)) hw
      (hm (by omega : (n+t)+1 ≤ n+n)) p S hS x
      (testedPath α χ row Φ n s N i j p t) (backgroundPath α χ row Φ n s N i j n)
      (F .tested) (hAF .tested) (hTest t p) (fun q hq => hBG n q) hp' hback
      (fun q hq => hC .tested p q) (fun q _ u hu => hgeom.2 t ht p hp q u hu)
    have hb' := hb.relax hw (zero_le_one.trans (hB1 ((n+t)+1)))
      (by simpa only [SgePathStep.outputScale, one_mul] using hK (n+t))
      le_rfl (hm (by omega : (n+t)+1 ≤ n+n))
    intro u hu k hk hkJ a
    rw [sge_tested_coordinates_eq hΦ hχ hrow hN hs hT hu]
    exact hb' u hu k hk hkJ a

#print axioms sge_path_at

end RieszChaos.ProofsB
