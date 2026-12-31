module

public import RieszChaos.ProofsB.MaxwellLayer.MxwMain
public import RieszChaos.ProofsB.MaxwellLayer.MxwConv
public import RieszChaos.ProofsB.PolySymbol.PsjFinal

/-! # The initial layer for Maxwellian velocities (TeX 2154–2233)

`MaxwellProfile` collects the assumptions of the section. The score of such a profile grows linearly
in the velocity, so that `lemma_micro_symbol` does not apply to it; `micro_symbol_flat` is the part
of `lem:micro` on general smooth symbols which the section uses, for every flat profile. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos

/-- The general-symbol part of `lem:micro` for a flat profile, whose score may be unbounded. The
kernel is centred separately in its two variables. -/
theorem micro_symbol_flat {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc (0 : ℝ) T → ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Icc (0 : ℝ) T → MicroIntegrable T f (S N) (P N)
        (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T,
        microCoulombError T f (S N) (P N)
          (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s ≤
            C * (N : ℝ) ^ ε :=
  ProofsB.psj_symbol hf ha hS

/-- The part of `lem:micro` which the section uses. -/
theorem maxwell_symbol_input {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) : ProofsB.Mxw.SymbolInput T f :=
  have h := ProofsB.Mxw.mxt_profile hf
  fun a ha S hS => micro_symbol_flat
    (ProofsB.psj_flat h.hT h.positive h.classical h.schwartz h.initial_mass_one h.log_poly) a ha S hS

/-- `eq:maxwell`, TeX 2162–2166: the distance of the particle law to the product law in the initial
layer, uniformly in the particle flow and in time. -/
theorem maxwell_layer {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ t ∈ Icc (0 : ℝ) T,
          tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t +
              t ^ 3 * (N : ℝ) ^ coulombOmega) :=
  ProofsB.Mxw.mxw_target hf (maxwell_symbol_input hf)

/-- Convergence up to the time `N^(-γ)` for every `γ > ω/3`, TeX 2167–2168. -/
theorem maxwell_layer_convergence {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) {γ : ℝ}
    (hγ : coulombOmega / 3 < γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (min T ((N : ℝ) ^ (-γ))),
      tvDistPaper (particleLaw (S N) (f 0) t) (productLaw f t N) ≤ ε :=
  ProofsB.Mxw.mxw_convergence ProofsB.Mxw.mxw_target hf (maxwell_symbol_input hf) S hS hγ

end RieszChaos
