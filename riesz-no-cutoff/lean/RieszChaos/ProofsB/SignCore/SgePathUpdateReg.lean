module

public import RieszChaos.ProofsB.SignCore.SgePathFreeReg
public import RieszChaos.ProofsB.SignCore.SgePathTimeAdd

@[expose] public section
open Set Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

theorem SgePathTimeReg.increase {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : E → ℝ → F} {J : ℕ} {h A B : ℝ}
    (hP : SgePathTimeReg P J h A) (hA : 0 ≤ A) (hAB : A ≤ B) :
    SgePathTimeReg P J h B where
  smooth := hP.smooth
  time := hP.time
  bound := fun j hj hjJ r hr x => (hP.bound j hj hjJ r hr x).trans (pow_le_pow_left₀ hA hAB _)

/-- All-mark time jets propagate through a free term and the finite sum
of integrated, bounded regularized forces. -/
theorem sge_path_update_reg {N J : ℕ} {b h : ℝ} (hh : 0 < h)
    (p : Fin N) (S : Finset (Fin N))
    (P : Config N → ℝ → Phase) (Q : Fin N → Config N → ℝ → Phase)
    (G : Phase × Phase → Pos) {A : ℝ} (hA : 0 ≤ A) (hG : ContDiff ℝ (J : ℕ∞) G)
    (hGb : ∀ j ≤ J, ∀ z, ‖iteratedFDeriv ℝ j G z‖ ≤ A)
    (hP : ∃ R, 1 ≤ R ∧ SgePathTimeReg P J h R)
    (hQ : ∀ q ∈ S, ∃ R, 1 ≤ R ∧ SgePathTimeReg (Q q) J h R) :
    ∃ R, 1 ≤ R ∧ SgePathTimeReg
      (fun x r => freeScaled h r (x p) +
        ∑ q ∈ S, sgePathKick b h r (fun v => G (P x v, Q q x v))) J h R := by
  classical
  obtain ⟨R₀, hR₀, hP⟩ := hP
  have hterm (q : Fin N) (hq : q ∈ S) : ∃ cap : ℕ → ℝ, (∀ j, 0 ≤ cap j) ∧
      SgePathTimeJets (fun x r => sgePathKick b h r (fun v => G (P x v, Q q x v))) J h cap := by
    obtain ⟨R₁, hR₁, hQ⟩ := hQ q hq
    let R := max R₀ R₁
    have hR : 0 ≤ R := (zero_le_one.trans hR₀).trans (le_max_left _ _)
    have hPr := hP.increase (zero_le_one.trans hR₀) (le_max_left _ R₁)
    have hQr := hQ.increase (zero_le_one.trans hR₁) (le_max_right R₀ _)
    have hterm := sge_path_time_comp (hPr.prod hQr) hG hGb
    let B (j : ℕ) := (j.factorial : ℝ) * A * R^j
    have hB (j : ℕ) : 0 ≤ B j := by dsimp [B]; positivity
    refine ⟨fun j => max (|b⁻¹| * (B j * h * h)) (|h/b| * (B j * h)), ?_, ?_⟩
    · intro j
      exact (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (hB j) hh.le) hh.le)).trans
        (le_max_left _ _)
    · exact sge_path_kick_jets hh.le (fun j _ => hB j) hterm
  let cap (q : Fin N) : ℕ → ℝ := if hq : q ∈ S then Classical.choose (hterm q hq) else 0
  have hc (q : Fin N) (hq : q ∈ S) := Classical.choose_spec (hterm q hq)
  have hk (q : Fin N) (hq : q ∈ S) : SgePathTimeJets
      (fun x r => sgePathKick b h r (fun v => G (P x v, Q q x v))) J h (cap q) := by
    simpa [cap, hq] using (hc q hq).2
  have hnonneg (j : ℕ) (hj : j ≤ J) : 0 ≤ ∑ q ∈ S, cap q j := by
    exact sum_nonneg fun q hq => by simpa [cap, hq] using (hc q hq).1 j
  exact sge_path_time_add (by norm_num) hnonneg (sge_path_free_reg hh p) (SgePathTimeJets.sum S hk)

#print axioms SgePathTimeReg.increase
#print axioms sge_path_update_reg

end RieszChaos.ProofsB
