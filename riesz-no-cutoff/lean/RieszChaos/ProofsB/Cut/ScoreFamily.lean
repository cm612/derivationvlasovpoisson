module

public import RieszChaos.ProofsB.Cut.ClipFinal
public import RieszChaos.ProofsB.VarSup.OverlapData

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The two score regimes share their estimates, with a separate law in
each particle number. For a mixture Φ is the generating clamped flow. -/
def cut_score_family (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  (∃ f, StrongProfile α T f ∧ ∀ N, F N = f) ∨
  (0 < T ∧ ∃ g Φ, CutMixture α T g Φ F ∧
    CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)

/-- Definitionally the mixture hypothesis in the zero-density overlap
argument. No dependence on the file containing the application. -/
def cut_zov (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
∀ S : (N : ℕ) → ℝ → Config N → Config N,
      (∀ N, IsRieszParticleFlow 2 (S N)) →
      ∃ P : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N, Measurable (Function.uncurry (P N))) ∧
        (∀ N, VarSupTransport T (S N) (P N)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N r, r ∈ Icc (0 : ℝ) T → ∀ z, |P N r z| ≤ C) ∧
        (∀ N r, r ∈ Icc (0 : ℝ) T →
          Integrable (P N r) (productLaw (F N) r N) ∧
          Integrable (varSupResidualAt T (F N) (S N) (P N) r) (productLaw (F N) r N)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
          sSup (range fun r : Icc (0 : ℝ) T =>
            ENNReal.ofReal ((N : ℝ) ^ coulombOmega * (∫ z, |P N r z| ∂productLaw (F N) r N) +
              (N : ℝ) ^ (-coulombOmega) *
                (∫ z, |varSupResidualAt T (F N) (S N) (P N) r z| ∂productLaw (F N) r N)))
            ≤ ENNReal.ofReal (K * (N : ℝ) ^ ε)

def cut_E8c : Prop :=
  ∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (_hf : cut_score_family 2 T F)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T (F N) (S N) (P N) (bKernel (linearisedKernel 2 (F N))) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T (F N) (S N) (P N)
          (bKernel (linearisedKernel 2 (F N))) s ≤ C * (N : ℝ)^ε

def cut_upper_family : Prop :=
  ∀ {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (_hα1 : 1 < α) (_hαmax : α ≤ maxSubcriticalAlpha)
    (_hF : cut_score_family α T F)
    (χ : ℝ → ℝ) (_hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N)) (_hge : shortProofThreshold ≤ α),
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T (F N) (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α (F N)) r z z' -
            bKernel (regularisedLinearisedKernel α χ R (F N)) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T (F N) χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0)


def cut_E8d : Prop :=
  ∀ {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (_hα1 : 1 < α) (_hαmax : α ≤ maxSubcriticalAlpha)
    (_hF : cut_score_family α T F)
    (χ : ℝ → ℝ) (_hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N)) (_hge : shortProofThreshold ≤ α),
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T (F N) (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α (F N)) r z z' -
            bKernel (regularisedLinearisedKernel α χ R (F N)) r z z') s) ∧
      ∃ B : ℝ → ℝ, Tendsto B (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ R : ℝ in 𝓝[>] 0,
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T,
          microSubcriticalError α T (F N) χ (S N) (P N R) R s ≤ B R

/-- Take the time suprema after obtaining constants uniform in s. In the
upper row the limit in the radius is outside the particle-number limsup. -/
theorem cut_score_limits (hc : cut_E8c) (hd : cut_E8d) :
    (∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F) ∧
    cut_upper_family := by
  constructor
  · intro T F hF S hS
    obtain ⟨P,hm,ht,hb,hi,he⟩ := hc hF S hS
    refine ⟨P,hm,ht,hb,hi,fun ε hε => ?_⟩
    obtain ⟨C,hC,H⟩ := he ε hε
    refine ⟨C,hC,H.mono fun N hN => sSup_le ?_⟩
    rintro _ ⟨t,rfl⟩
    exact ENNReal.ofReal_le_ofReal (hN t t.property)
  · intro α T F hα hmax hF χ hχ S hS hge
    obtain ⟨P,hreg,hi,B,hB,H⟩ := hd hα hmax hF χ hχ S hS hge
    refine ⟨P,hreg,hi,?_⟩
    have ht := ENNReal.tendsto_ofReal hB
    rw [ENNReal.ofReal_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun _ => zero_le
    · filter_upwards [H] with R hR
      refine Filter.limsup_le_of_le (by isBoundedDefault) (hR.mono fun N hN => sSup_le ?_)
      rintro _ ⟨t,rfl⟩
      exact ENNReal.ofReal_le_ofReal (hN t t.property)

end RieszChaos.ProofsB
