module

public import RepulsiveChaos.Final.Main

/-! # The main theorems of Part D

`repulsive_main` (Theorem I:result) and `repulsive_main_extended` (the remark after it: every `0 < σ < δ/2`).
The statements were moved verbatim from `Setting/Law.lean`, which lies below the whole proof; the proof is
`repulsive_main_from_plan`. -/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- T1: constants before the particular f and N; N=1 included. -/
theorem repulsive_main (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ ≤ δ/1000)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact repulsive_main_from_plan δ σ T pad Cdata cdata hδ hδ' hσ (by linarith) hT hpad hC hc

/-- T2: extended core exponent (remark after I:result). -/
theorem repulsive_main_extended (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  exact repulsive_main_from_plan δ σ T pad Cdata cdata hδ hδ' hσ hσ' hT hpad hC hc

end RepulsiveChaos
