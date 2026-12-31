module
public import RieszChaos.ProofsB.SignCore.SgePathPromote

@[expose] public section
open Set Finset

namespace RieszChaos.ProofsB

open G

/-- The normalized constants for the successive finite updates. -/
noncomputable def sgePathConstants (J : ℕ) (A C D B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | t + 1 => max (sgePathConstants J A C D B₀ t)
      (sgePathStepConstant J A (sgePathConstants J A C D B₀ t) C D)

theorem sge_path_constants_mono (J : ℕ) (A C D B₀ : ℝ) :
    Monotone (sgePathConstants J A C D B₀) := by
  apply monotone_nat_of_le_succ
  intro t
  exact le_max_left _ _

/-- The conditional recursion on the actual two sets of iterates. The
successor inputs come from the single-force graph estimate, using
the time jets and relative-path closeness for the appropriate paths. -/
theorem sge_path_iterates {N J n W : ℕ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} {i j : Fin N}
    {ω : Sym2 (Fin N) → ℝ} {A B₀ C D : ℝ} (hw : SgeStepWeights ω W C D)
    (hN : 1 ≤ N) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hB₀ : 1 ≤ B₀)
    (hW : sgePathBudget J (n+n) ≤ W) (x : Config N)
    (hseed : ∀ p : Fin N, SgePathMajorizes ω J 0 B₀ (signH row N) p x
      (sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p))))
    (hbg : ∀ t < n, ∀ p ∈ predictionIndexSet i j,
      (∀ q ∈ predictionIndexSet i j, SgePathMajorizes ω J (sgePathBudget J t)
        (sgePathConstants J A C D B₀ t) (signH row N) q x
        (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t q))) →
      SgePathMajorizes ω J (sgePathBudget J (t+1))
        ((sgeBackgroundStep n t).outputScale row N *
          sgePathConstants J A C D B₀ (t+1)) (signH row N) p x
        (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j (t+1) p)))
    (htest : ∀ t < n, ∀ p : Fin N, p = i ∨ p = j →
      SgePathMajorizes ω J (sgePathBudget J (n+t)) (sgePathConstants J A C D B₀ (n+t))
        (signH row N) p x (sgePathCoordinates row (testedPath α χ row Φ n s N i j p t)) →
      (∀ q ∈ predictionIndexSet i j, SgePathMajorizes ω J (sgePathBudget J (n+t))
        (linkD row N * sgePathConstants J A C D B₀ (n+t)) (signH row N) q x
        (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j n q))) →
      SgePathMajorizes ω J (sgePathBudget J (n+(t+1))) (sgePathConstants J A C D B₀ (n+(t+1)))
        (signH row N) p x (sgePathCoordinates row (testedPath α χ row Φ n s N i j p (t+1)))) :
    (∀ p ∈ predictionIndexSet i j, SgePathMajorizes ω J (sgePathBudget J n)
        (linkD row N * sgePathConstants J A C D B₀ n) (signH row N) p x
        (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j n p))) ∧
    (∀ p : Fin N, p = i ∨ p = j →
      SgePathMajorizes ω J (sgePathBudget J (n+n)) (sgePathConstants J A C D B₀ (n+n))
        (signH row N) p x (sgePathCoordinates row (testedPath α χ row Φ n s N i j p n))) := by
  let B := sgePathConstants J A C D B₀
  have hB := sge_path_constants_mono J A C D B₀
  have hBpos (t : ℕ) : 0 ≤ B t := (zero_le_one.trans hB₀).trans (hB (Nat.zero_le t))
  have hmb := sge_path_budget_mono J hJ
  have hD := (linkD_pos row hN).le
  have hprev (t : ℕ) (ht : t < n) :
      ∀ p ∈ predictionIndexSet i j, SgePathMajorizes ω J (sgePathBudget J t) (B t)
        (signH row N) p x
        (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j t p)) := by
    induction t with
    | zero =>
        intro p _
        exact hseed p
    | succ t ih =>
        intro p hp
        have h := hbg t (by omega) p hp (ih (by omega))
        simpa [sgeBackgroundStep, show t+1 ≠ n by omega, SgePathStep.outputScale] using h
  have hfinal : ∀ p ∈ predictionIndexSet i j, SgePathMajorizes ω J (sgePathBudget J n)
      (linkD row N * B n) (signH row N) p x
      (sgePathCoordinates row (backgroundPath α χ row Φ n s N i j n p)) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    intro p hp
    simpa [sgeBackgroundStep, SgePathStep.outputScale] using
      hbg t (Nat.lt_succ_self t) p hp (hprev t (Nat.lt_succ_self t))
  refine ⟨hfinal, ?_⟩
  have htest' (t : ℕ) (ht : t ≤ n) :
      ∀ p : Fin N, p = i ∨ p = j →
        SgePathMajorizes ω J (sgePathBudget J (n+t)) (B (n+t)) (signH row N) p x
          (sgePathCoordinates row (testedPath α χ row Φ n s N i j p t)) := by
    induction t with
    | zero =>
        intro p _
        exact (hseed p).relax hw (hBpos _) (hB (Nat.zero_le _))
          (hmb (Nat.zero_le _)) ((hmb (by omega)).trans hW)
    | succ t ih =>
        intro p hp
        refine htest t (by omega) p hp (ih (by omega) p hp) ?_
        intro q hq
        exact (hfinal q hq).relax hw (mul_nonneg hD (hBpos _))
          (mul_le_mul_of_nonneg_left (hB (Nat.le_add_right _ _)) hD)
          (hmb (Nat.le_add_right _ _)) ((hmb (by omega)).trans hW)
  exact htest' n le_rfl

#print axioms sge_path_constants_mono
#print axioms sge_path_iterates

end RieszChaos.ProofsB
