module

public import ChaosF.Section7.ArrayNodes
public import ChaosF.Section7.OuterNodes
public import ChaosF.Section6.Proofs.CurrentStepFinal
public import ChaosF.Section7.SignedNodes
public import ChaosF.Section7.PathNodes
public import ChaosF.Section6.Proofs.RstOuter
public import ChaosF.Section6.Proofs.RstInner
public import ChaosF.Section6.CanonDefs
public import ChaosF.Section7.Proofs.MkrMatchings
public import ChaosF.Section7.Proofs.MkrRestoreProd
public import ChaosF.Section7.Proofs.MkrMean
public import ChaosF.Section7.Proofs.MkrNodes
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section6.Proofs.TestedFamily
public import ChaosF.Section6.PredNodes

/-! # Part F, Section 7: restarting the predictor (L5927-9907), the top level

`Π_s^E[J]` is `Pred.Pi` on the canonical list at `s`.  With `E_a` the marker at `a`, `I = [a, b₁]` and `T̂` the end of the interval at the level considered,
`Π_a^{E_a}[a, T̂] = Π_a^{E_a}[I] + Π_{b₁}^{I}[b₁, T̂] + O_L(P_I s_*²) + O(p h N^{-c})` is the sum of `marker_outer`/`marker_inner` (one array: change of the marker) and `outer_restart`/`inner_restart` (two arrays, the same marker).
Outer level: `T̂ = θ`, markers `outMark`; inner level: `T̂` the end of the outer step, markers `inMark` of the preceding inner step, zero at the start of the outer step.
`current_step` compares `Π_a^∅[I]` with the reference work on an inner step.  Together with `initial_sum` and `contact_count` they give `fine_work` by telescoping (`avgLen` is a multiple of `outerLen`, so each outer step lies in one averaging interval).
The power savings `N^{-c}` in these statements are small: some comparisons have the margin `6·10^{-5}` only, so `c < 6·10^{-5}`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S6

/-! ## Rules used in the assembly -/

/-- Finitely many sample events, at most `N^k` of them, give one tested statement; the confidence `a + 1` absorbs their number. -/
theorem Tested.of_family (a : ℝ) (k : ℕ) : ∃ N₀ : ℕ, ∀ (E : Env) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ k → ∀ (s : ι → ℝ) (G : ι → Set (Config N)),
    (∀ j, s j ∈ Icc 0 E.T ∧ SampleGood (a + 1) 1 (productLaw E.f (s j) N) (G j)) → ∀ Q : (ℝ → Config N) → ℝ → Prop,
      (∀ te ∈ obsMesh E.T N, ∀ Z : ℝ → Config N, E.Solution Z → (∀ j, s j ≤ te → Z (s j) ∈ G j) → Q Z te) → Tested E a k Q :=
  ChaosF.Proofs.tested_of_family_proof a k

/-- Additivity in the interval of integration, and the values of the marker. -/
theorem Pred.Pi_add (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Z : Config N) (Em : ℝ → ℝ) (S : Finset (Fin N)),
      (∀ t₁ t₂ t₃, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ F.θ → F.Pi s Z Em (Icc t₁ t₃) S = F.Pi s Z Em (Icc t₁ t₂) S + F.Pi s Z Em (Icc t₂ t₃) S) ∧
      (∀ t, F.Pi s Z Em (Icc t t) S = 0) ∧ (∀ i j, F.mark s Z (fun _ => 0) i j = 1) ∧ ((∀ t, Em t ∈ Icc (0 : ℝ) 1) → ∀ i j, F.mark s Z Em i j ∈ Icc (0 : ℝ) 1) :=
  ChaosF.Proofs.pi_add_proof P hP Bs T pad Cf cf

/-! ## Absolute charges -/

/-- **The price of a label** (L6010-6022): on the canonical list each label has a bounded number of partners with a non-zero integral, each `≤ Λ s_*²`, whatever the marker.  Hence deleting the labels of a set `Q` costs `≤ C m₁ |Q| q/ε`. -/
theorem pair_cap (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Z : Config N) (Em : ℝ → ℝ), (∀ t, Em t ∈ Icc (0 : ℝ) 1) →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → ∀ Q : Finset (Fin N), let S := F.canon s Z A m₁
        ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |F.mult s Z i j * F.mark s Z Em i j * F.work s Z (Icc t₁ t₂) i j| ≤ C * Q.card * sStar2 F.E N ∧
        |F.Pi s Z Em (Icc t₁ t₂) S - F.Pi s Z Em (Icc t₁ t₂) (S \ Q)| ≤ C * Q.card * sStar2 F.E N :=
  ChaosF.Proofs.pair_cap_proof P hP Bs T pad Cf cf A hA m₁

/-! ## Change of the marker on one array (L6912-7225) -/

/-- **Outer markers.**  For a restart `a ≤ b₁`, `b₁ - a ≤ h₁`: the change from `E_a` to `E_{b₁}` on the suffix `[b₁, θ]` and the removal of `E_a` on `[a, b₁]` cost `≪ p h₁`; the removal of `E_a` on the whole `[a, θ]` costs `≪ p τ` (used at `a = α`). -/
theorem marker_outer (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ sch1 N → ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := F.PiC A m₁ a Z
        |Pj (outMark P N a) (Icc b₁ F.θ) - Pj (outMark P N b₁) (Icc b₁ F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a F.θ) - Pj (fun _ => 0) (Icc a F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) :=
  S6.marker_outer_proof P hP Bs T pad Cf cf
    ⟨fun A hA C m => S7.marker_mean_proof P Bs T pad Cf cf hP A hA C m, fun A hA C m => S7.marker_restore_proof P hP Bs T pad Cf cf A hA C m,
    fun A hA => S7.marker_matchings_proof P Bs T pad Cf cf hP A hA⟩

/-- **Inner markers.**  `E_a` is the indicator of the preceding inner step `[a', a]`, or zero; the suffix ends at `T̂ ≤ a + h₁`. -/
theorem marker_inner (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ a' ∈ Icc F.α a, a - a' ≤ scH N → ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ scH N → ∀ T' ∈ Icc b₁ F.θ, T' - a ≤ sch1 N → ∀ Ea : ℝ → ℝ, (Ea = inMark a' a ∨ Ea = fun _ => 0) →
        ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := F.PiC A m₁ a Z
          |Pj Ea (Icc b₁ T') - Pj (inMark a b₁) (Icc b₁ T')| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) ∧
          |Pj Ea (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  S6.marker_inner_proof P hP Bs T pad Cf cf
    ⟨fun A hA C m => S7.marker_mean_proof P Bs T pad Cf cf hP A hA C m, fun A hA C m => S7.marker_restore_proof P hP Bs T pad Cf cf A hA C m,
    fun A hA => S7.marker_matchings_proof P Bs T pad Cf cf hP A hA⟩

/-! ## The two arrays -/

/-- **Outer restart** (L6250-9650): the predictors launched at the two ends of the outer step `jo`, both with the marker of its end, on the rest of the averaging interval.
From `S7.path_data_outer`, `S7.suffix_outer`, `S7.signed_sum` and `marker_outer`; the lists of the first two, and the canonical lists of the two arrays, are exchanged by `pair_cap`, on each array with `Q` the canonical labels outside the common sublist. -/
theorem outer_restart (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (jo / nAvg T N), endOf (avgLen T N) te (jo / nAvg T N)⟩
          let a := startOf (outerLen T N) jo
          let b₁ := endOf (outerLen T N) te jo
          |F.PiC A m₁ a (Z a) (outMark P N b₁) (Icc b₁ F.θ) - F.PiC A m₁ b₁ (Z b₁) (outMark P N b₁) (Icc b₁ F.θ)| ≤
            C * logScale N ^ m * (R.outerP E Z te jo * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) :=
  ChaosF.Proofs.rst_outer_restart P hP Bs T pad Cf cf a₀ ha₀ r
    (fun a₀ ha₀ A hA => S7.path_data_outer P Bs T pad Cf cf P.χ hP hP.χ a₀ ha₀ r hr A hA)
    (S7.suffix_outer P Bs T pad Cf cf P.χ hP hP.χ)

/-- **Inner restart**: the same on an inner step, with the marker of the step itself, up to the end of its outer step. -/
theorem inner_restart (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
          let I := R.inner E Z te j
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩
          let T' := endOf (outerLen T N) te (j / nInner T N)
          |F.PiC A m₁ I.a (Z I.a) (inMark I.a I.b) (Icc I.b T') - F.PiC A m₁ I.b (Z I.b) (inMark I.a I.b) (Icc I.b T')| ≤
            C * logScale N ^ m * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.rst_inner_restart P hP Bs T pad Cf cf a₀ ha₀ r
    (fun a₀ ha₀ => S7.path_data_inner P Bs T pad Cf cf P.χ hP hP.χ a₀ ha₀ r hr)
    (S7.suffix_inner P Bs T pad Cf cf P.χ hP hP.χ)

/-- **The current inner step** (L9660-9907): the predictor sum launched at `a`, without marker, on `[a, b₁]`, against the reference work of the fine force on the lists of the step.  The slow pairs, which the cutoff `ω` leaves out, and the
one-variable projections are included in the error. -/
theorem current_step (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst) (hr : r.Pos) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧ ∃ m₃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
          let I := R.inner E Z te j
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩
          ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₂ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |F.PiC A m₁ I.a (Z I.a) (fun _ => 0) (Icc I.a I.b) - I.work E (fineK E Kt N) S' (I.ref E Z false)| ≤
              C₁ * logScale N ^ m₃ * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.current_step_proof S7.inner_step_list
      (fun P Bs T pad Cf cf hP χ hχ => S7.cur_shift P Bs T pad Cf cf χ hP hχ)
      (fun P Bs T pad Cf cf hP χ hχ => S7.cur_signed P Bs T pad Cf cf χ hP hχ)
      S7.cur_slow S7.annulus_omission
      (fun P Bs T pad Cf cf hP χ hχ => S7.cur_cap P Bs T pad Cf cf χ hP hχ) P hP Bs T pad Cf cf a₀ ha₀ r hr

end S6

end ChaosF
