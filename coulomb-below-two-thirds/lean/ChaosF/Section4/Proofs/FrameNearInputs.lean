module
public import ChaosF.Section4.Proofs.FrameNearAssembly
public import ChaosF.Section4.Proofs.FrameNearTested
public import ChaosF.Section4.Proofs.FrameStopRemoved
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter Topology
open scoped Interval

def FrameRunExistsStatement : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ r : RunConst, r.Pos ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∃ R : Run N, R.Valid E Z te pad Cf cf r
def FrameStepComparisonStatement : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ back,
          (∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * scH N) ∧
          ∑ i ∈ S, I.err E Z back i ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) ∧
          ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)
def FrameMidStepStatement : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N),
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          let Pr := fun t => pairSum (canon t (Z t)) (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) (Z t)
          |Pr 0| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧ |Pr te| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧
          ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
            ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
              |I.work E (midK χ Kt N) S' (I.ref E Z false) - (Pr I.a - Pr I.b)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)
def FrameFineWorkStatement : Prop :=
  ∀ (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
            ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
              ∀ g : ℕ, |∑ j ∈ (Finset.range (nSteps (innerLen T N) te)).filter (fun j => j / (nAvg T N * nInner T N) = g),
                (R.inner E Z te j).work E (fineK E Kt N) (S' j) ((R.inner E Z te j).ref E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N)
def FrameOmittedWorkStatement : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
          ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
            |(∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)) - ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (R.inner E Z te j).work E (nearK E χ N) (S' j) Z| ≤
              (N : ℝ) ^ (-c) * likelihoodScale N ∧
            ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
              ∫ u in I.a..I.b, ∑ i ∈ (S' j)ᶜ, ∑ i' ∈ (S' j)ᶜ.filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < I.d ∧ ¬ (i ∈ I.J ∧ i' ∈ I.J)),
                charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ * min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) ≤ (N : ℝ) ^ (-c) * likelihoodScale N
end ChaosF.Proofs
