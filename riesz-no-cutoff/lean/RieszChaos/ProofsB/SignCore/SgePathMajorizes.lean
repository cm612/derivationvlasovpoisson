module
public import RieszChaos.ProofsB.SignCore.SgeStepInputs
public import RieszChaos.ProofsB.SignCore.SgeStepUpdate
public import RieszChaos.ProofsB.SignCore.SgePathCoordinates
public import RieszChaos.ProofsB.SignCore.SgePathConstant
public import RieszChaos.ProofsB.SignCore.SgePathSeed

@[expose] public section
open Set Finset

namespace RieszChaos.ProofsB

/-- A path bound at one configuration, for all offsets and positive derivatives
through the chosen order. -/
def SgePathMajorizes {N : ℕ} (ω : Sym2 (Fin N) → ℝ) (J m : ℕ) (B h : ℝ)
    (p : Fin N) (x : Config N) (P : ℝ → Config N → Phase) : Prop :=
  ∀ u ∈ Icc 0 h, ∀ j, 1 ≤ j → j ≤ J →
    ∀ a : Fin j → Fin N × {v : Phase // ‖v‖ ≤ 1},
      ‖iteratedFDeriv ℝ j (P u) x (fun i => Pi.single (a i).1 (a i).2.val)‖ ≤
        B * sgwAn ω m (insert p (sgeDirLabels a))

theorem SgePathMajorizes.relax {N : ℕ} {ω : Sym2 (Fin N) → ℝ}
    {J m m' W : ℕ} {B B' C D h : ℝ} {p : Fin N} {x : Config N}
    {P : ℝ → Config N → Phase}
    (hm : SgePathMajorizes ω J m B h p x P)
    (hw : SgeStepWeights ω W C D) (hB : 0 ≤ B') (hBB : B ≤ B') (hmm : m ≤ m') (hmW : m' ≤ W) :
    SgePathMajorizes ω J m' B' h p x P := by
  intro u hu j hj hjJ a
  exact (hm u hu j hj hjJ a).trans
    (mul_le_mul hBB (hw.mono hmm hmW (subset_refl _)) (hw.wnonneg _ _) hB)

theorem sge_path_majorizes_independent {N J m : ℕ} {b h l s : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (I : ScaledPathDerivInput b h l (fun r z => independentPath Φ s r z) J)
    {row : ScalesRow} (hb : b = signBPrime row N) (hh : h = signH row N)
    (ω : Sym2 (Fin N) → ℝ) (hω : ∀ e, 0 ≤ ω e)
    (p : Fin N) (x : Config N) {B : ℝ} (hbl : 0 ≤ b/l)
    (hI : ∀ j, 1 ≤ j → j ≤ J → I.D j * (b/l)^(j-1) ≤ B) :
    SgePathMajorizes ω J m B h p x
      (sgePathCoordinates row (fun u Z => independentPath Φ s u (Z p))) := by
  intro u hu j hj hjJ a
  have ha (i : Fin j) : ‖(a i).2.val‖ ≤ 1 := (a i).2.property
  have h := sge_path_independent_graph I ω hω m p x hu hj hjJ
    (fun i => ((a i).1, (a i).2.val)) ha hbl
  have he := h.trans (mul_le_mul_of_nonneg_right (hI j hj hjJ)
    (sge_sgw_nonneg hω _ _))
  rw [hb, hh] at he
  exact he

#print axioms SgePathMajorizes.relax
#print axioms sge_path_majorizes_independent

end RieszChaos.ProofsB
