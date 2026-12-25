module

public import ChaosF.Section7.Proofs.PdoC

/-! # The predictor setup and the restart conditions on the outer steps -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

/-- The order of the times of the outer step `jo` and of its averaging interval. -/
def pdo_Times (T te : ℝ) (N jo : ℕ) : Prop :=
  let α := startOf (avgLen T N) (jo / nAvg T N)
  let θ := endOf (avgLen T N) te (jo / nAvg T N)
  let a := startOf (outerLen T N) jo
  let b := endOf (outerLen T N) te jo
  jo < nSteps (innerLen T N) te ∧ 0 ≤ α ∧ α ≤ a ∧ a ≤ b ∧ b ≤ θ ∧ θ ≤ T ∧ b - a ≤ sch1 N ∧ θ - α ≤ scTau N

theorem pdo_setup {P : Prof} (Bs : ℕ → ℝ) {T pad Cf cf : ℝ} {E : Env} {Kt KR : Pos → Pos} {N : ℕ} {te : ℝ} {jo : ℕ}
    (hE : E.Good pad Cf cf) (hET : E.T = T) (hN2 : 2 ≤ N) (hKt : IsSmoothed Bs (E.K N) (scRho N) Kt)
    (hKR : IsTrunc Bs (scRf N) KR) (h : pdo_Times T te N jo) (s : ℝ)
    (hs : s ∈ Icc (startOf (outerLen T N) jo) (endOf (outerLen T N) te jo)) :
    (pdo_F P E Kt KR N te jo).Setup s P Bs T pad Cf cf N := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨hE, hET, rfl, ?_, ?_, hN2⟩
  · refine ⟨hKt, hKR, ?_, ?_, ?_, ?_⟩ <;> simp only [pdo_F, hET]
    · exact h1
    · exact h2.trans (h3.trans h4)
    · exact h5
    · exact h7
  · simp only [pdo_F, hET]
    exact ⟨h2.trans hs.1, hs.2.trans h4⟩

theorem pdo_ok {P : Prof} (hP : P.Ok) {T te : ℝ} {E : Env} {Kt KR : Pos → Pos} {N jo : ℕ} {Λ : ℝ} (hET : E.T = T)
    (hN2 : 2 ≤ N) (h : pdo_Times T te N jo) (J : Finset (Fin N)) (Pa : ℝ)
    (hPa : likelihoodScale N ≤ Pa ∧ Pa ≤ Λ * pPlus (sch1 N) N) :
    Restart.Ok (N := N) ⟨⟨startOf (outerLen E.T N) jo, endOf (outerLen E.T N) te jo, sch1 N, scd1 N, J, Pa⟩,
      endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N (endOf (outerLen E.T N) te jo)⟩
      (pdo_F P E Kt KR N te jo) Λ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [hET]
  have hm := pdo_mark_ok P hP _ _ N hN2 h3 h6
  refine ⟨Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_, h3, h6, ?_, ?_, ?_, hPa, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · simpa only [pdo_F, hET] using h2
  · exact h4
  · simp only [pdo_F, hET]; exact le_rfl
  · change endOf (avgLen T N) te (jo / nAvg T N) - startOf (outerLen T N) jo ≤ scTau N
    linarith

end ChaosF.Proofs
