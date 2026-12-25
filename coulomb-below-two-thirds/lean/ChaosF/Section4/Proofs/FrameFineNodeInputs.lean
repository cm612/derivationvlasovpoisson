module
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6

/-- The canonical predictor sum (definitionally the frozen Pred.PiC).
Kept here to avoid importing Section6.RestartNodes into proof files. -/
noncomputable def frameFinePi (F : Pred) {N : ℕ} (A : ℝ) (m₀ : ℕ) (s : ℝ)
    (Z : Config N) (Em : ℝ→ℝ) (J : Set ℝ) : ℝ := F.Pi s Z Em J (F.canon s Z A m₀)

def FrameFineMarkerOuterInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) ,
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ sch1 N → ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := frameFinePi F A m₁ a Z
        |Pj (outMark P N a) (Icc b₁ F.θ) - Pj (outMark P N b₁) (Icc b₁ F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a F.θ) - Pj (fun _ => 0) (Icc a F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N)

def FrameFineMarkerInnerInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) ,
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ a' ∈ Icc F.α a, a - a' ≤ scH N → ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ scH N → ∀ T' ∈ Icc b₁ F.θ, T' - a ≤ sch1 N → ∀ Ea : ℝ → ℝ, (Ea = inMark a' a ∨ Ea = fun _ => 0) →
        ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := frameFinePi F A m₁ a Z
          |Pj Ea (Icc b₁ T') - Pj (inMark a b₁) (Icc b₁ T')| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) ∧
          |Pj Ea (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameFineOuterRestartInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) ,
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (jo / nAvg T N), endOf (avgLen T N) te (jo / nAvg T N)⟩
          let a := startOf (outerLen T N) jo
          let b₁ := endOf (outerLen T N) te jo
          |frameFinePi F A m₁ a (Z a) (outMark P N b₁) (Icc b₁ F.θ) - frameFinePi F A m₁ b₁ (Z b₁) (outMark P N b₁) (Icc b₁ F.θ)| ≤
            C * logScale N ^ m * (R.outerP E Z te jo * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N)

def FrameFineInnerRestartInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) ,
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
          let I := R.inner E Z te j
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩
          let T' := endOf (outerLen T N) te (j / nInner T N)
          |frameFinePi F A m₁ I.a (Z I.a) (inMark I.a I.b) (Icc I.b T') - frameFinePi F A m₁ I.b (Z I.b) (inMark I.a I.b) (Icc I.b T')| ≤
            C * logScale N ^ m * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameFineCurrentInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) ,
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ ∃ m₃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
          let I := R.inner E Z te j
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩
          ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₂ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |frameFinePi F A m₁ I.a (Z I.a) (fun _ => 0) (Icc I.a I.b) - I.work E (fineK E Kt N) S' (I.ref E Z false)| ≤
              C₁ * logScale N ^ m₃ * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

def FrameFineInitialInput : Prop :=
  ∀ (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) ,
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      SampleGood a 1 (productLaw F.E.f s N) {Z | |F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N)}

end ChaosF.Proofs
