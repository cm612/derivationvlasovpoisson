module
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

theorem frame_tested_confidence {N : ℕ} {E : Env} {a a' : ℝ} (ha : a≤a')
    {mt : ℕ} {Q : (ℝ→Config N)→ℝ→Prop}
    (h : Tested E a' mt Q) (hp : 0≤likelihoodScale N) : Tested E a mt Q := by
  obtain ⟨T,G,hcard,htest,himpl⟩ := h
  refine ⟨T,G,hcard,fun s hs=>⟨(htest s hs).1,(htest s hs).2.1,?_⟩,himpl⟩
  exact (htest s hs).2.2.trans (ENNReal.ofReal_le_ofReal (by
    rw [one_mul,one_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ha hp]))

theorem frame_tested_map {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ}
    {Q Q' : (ℝ→Config N)→ℝ→Prop} (h : Tested E a mt Q)
    (hi : ∀ te∈obsMesh E.T N,∀ Z,E.Solution Z→Q Z te→Q' Z te) : Tested E a mt Q' := by
  obtain ⟨T,G,hcard,htest,himpl⟩ := h
  exact ⟨T,G,hcard,htest,fun te hte Z hZ hpass=>hi te hte Z hZ (himpl te hte Z hZ hpass)⟩

noncomputable def frameFiveMt (m₁ m₂ m₃ m₄ m₅ : ℕ) : ℕ :=
  max (max (max (max m₁ m₂+1) m₃+1) m₄+1) m₅+1

/-- Bring the five independent input events to a single tested event.
The four lost confidence units are paid in advance. -/
theorem frame_tested_five {N : ℕ} (hN : 2≤N) {E : Env} {a : ℝ}
    {m₁ m₂ m₃ m₄ m₅ : ℕ} {Q₁ Q₂ Q₃ Q₄ Q₅ : (ℝ→Config N)→ℝ→Prop}
    (h₁ : Tested E (a+4) m₁ Q₁) (h₂ : Tested E (a+4) m₂ Q₂)
    (h₃ : Tested E (a+4) m₃ Q₃) (h₄ : Tested E (a+4) m₄ Q₄) (h₅ : Tested E (a+4) m₅ Q₅)
    (hp : 1≤likelihoodScale N) :
    Tested E a (frameFiveMt m₁ m₂ m₃ m₄ m₅) (fun Z te=>Q₁ Z te∧Q₂ Z te∧Q₃ Z te∧Q₄ Z te∧Q₅ Z te) := by
  have h12 := tested_and_proof hN (a:=a+3) (by linarith) h₁ h₂ hp
  have h3' := frame_tested_confidence (a:=a+3) (by linarith) h₃ (zero_le_one.trans hp)
  have h123 := tested_and_proof hN (a:=a+2) (by linarith) h12 h3' hp
  have h4' := frame_tested_confidence (a:=a+2) (by linarith) h₄ (zero_le_one.trans hp)
  have h1234 := tested_and_proof hN (a:=a+1) (by linarith) h123 h4' hp
  have h5' := frame_tested_confidence (a:=a+1) (by linarith) h₅ (zero_le_one.trans hp)
  have hAll := tested_and_proof hN (a:=a) (by linarith) h1234 h5' hp
  exact frame_tested_map hAll (fun te _ Z _ h=>⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩)

end ChaosF.Proofs
