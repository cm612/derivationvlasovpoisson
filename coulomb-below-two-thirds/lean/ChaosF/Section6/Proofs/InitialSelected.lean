module
public import ChaosF.Section6.Proofs.InitialConditional
public import ChaosF.Section6.Proofs.InitialMeas
public import ChaosF.Section6.Proofs.OffsetDensity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The signed matching node, as an explicit input. The proof of the
initial sum uses no unproved theorem as an axiom. -/
def InitialMatchingInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) : Prop :=
    ∀ (C : ℝ) (m : ℕ) (a : ℝ), 0 < a →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ ξ : Fin N → Pos,
        Measure.pi (F.pairLaw s Zh M) {ω | (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) < |∑ e, F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N))

noncomputable def initialSigned {N n : ℕ} (F : Pred) (s a b : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) : ℝ :=
  ∑ e, F.mult s (shift Zh ξ) (M e).1 (M e).2 * F.work s (shift Zh ξ) (Icc a b) (M e).1 (M e).2

theorem initial_freeze_singleton {N n : ℕ} (M : Fin n → Fin N × Fin N) (e : Fin n) (ξ : Fin N → Pos) :
    freeze M {e} e ξ = ξ := by
  funext l
  simp [freeze]

theorem initial_signed_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (H : InitialMatchingInput P Bs T pad Cf cf A) (C : ℝ) (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      (Measure.pi fun l => F.offLaw N s (Zh l)) {ξ |
        (N:ℝ)^(-c)*(likelihoodScale N*scTau N) < |initialSigned F s t₁ t₂ Zh M ξ|} ≤
      ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  obtain ⟨c,hc,N₁,hmatch⟩ := H C m a ha
  obtain ⟨_,_,N₂,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨c,hc,max N₁ N₂,?_⟩
  intro F N s hN h Zh S hS n M hM t₁ t₂ ht₁ ht₁₂ ht₂
  have hp : F.P.Ok := h.prof ▸ hP
  obtain ⟨_,hpOff,hunit,_⟩ := hdens F N s (by omega) h
  letI (l : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh l)) := hpOff _
  let B : Set (Fin N → Pos) := {ξ | (N:ℝ)^(-c)*(likelihoodScale N*scTau N) < |initialSigned F s t₁ t₂ Zh M ξ|}
  have hshift : Measurable (shift Zh) := by
    apply Measurable.of_eval
    intro l
    exact (measurable_const.sub ((measurable_const (a := scRf N)).smul (measurable_pi_apply l))).prodMk measurable_const
  have hmeas (e : Fin n) : Measurable (fun Z : Config N =>
      F.mult s Z (M e).1 (M e).2*F.work s Z (Icc t₁ t₂) (M e).1 (M e).2) :=
    (xv_mult_meas s (M e).1 (M e).2 P Bs T pad Cf cf h hp).mul
      (xv_work_meas s (M e).1 (M e).2 P Bs T pad Cf cf h hp t₁ t₂ ht₁ ht₂)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (Finset.measurable_sum _ (fun e _ => (hmeas e).comp hshift)).abs
  apply initial_conditional_tail M hM.matching _ (fun l => hunit (Zh l)) B hB
  intro ξ
  have hh := hmatch F N s (by omega) h Zh S hS n M hM t₁ t₂ ht₁ ht₁₂ ht₂ ξ
  change (Measure.pi fun e => (F.offLaw N s (Zh (M e).1)).prod (F.offLaw N s (Zh (M e).2))) {ω | (N:ℝ)^(-c)*(likelihoodScale N*scTau N) < |∑ e, F.Xval s Zh (Icc t₁ t₂) M ξ {e} ω e|} ≤ _ at hh
  simpa only [B,mem_setOf_eq,initialSigned,Pred.pairLaw,Pred.Xval,initial_freeze_singleton] using hh
end ChaosF.Proofs
