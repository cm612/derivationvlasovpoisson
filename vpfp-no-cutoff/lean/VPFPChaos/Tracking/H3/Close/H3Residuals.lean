module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.FluxExt

/-!
# H3 closing residuals

The isolated analytic inputs used by `H3Closing.lean` to derive the frozen block
interface `Interface.trkH3All`:

* `trkH3Close_MomentInput`: uniform centred first and second moments of the
  backward test `u 0 - m_t` against `f_in`, with `lam0` fixed before constants
  which are otherwise independent of `C₀'`, `N`, `ν`, `b` and the data;
* `trkH3Close_FiniteInput`: finiteness of the weighted `L^q` moments of the
  stopped marginals `h_l(s)` for every `l ≤ n`;
* `trkH3Close_FluxRepInput`: the per-time measurable flux decomposition
  `Jc + Jext` with the `c`-bound, agreement of `Jext` with `extProfile` (or
  vanishing at `k = n`), and the velocity-gradient pairing;
* `trkH3Close_ExtNormInput`: integrability and the uniform weighted `L^q`
  estimate of the exterior flux profile `extProfile`, with a constant chosen
  before `b`, `N`, `ν`, `C₀'`, the data and `λ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3

/-- Uniform centred first and second moments of the backward test `u 0 - m_t`
against the initial density `f_in`, with `lam0` fixed before constants chosen
before `b`, `L0`, `N`, `ν`, `C₀'` and the data. -/
def trkH3Close_MomentInput : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∃ (Cmom K : ℝ), 0 ≤ Cmom ∧ 0 ≤ K ∧
  ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' →
    trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH3_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH3_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
    Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume ∧
    Integrable (fun z : Phase => (u 0 z - mfun t) ^ 2 * fIn z) volume ∧
    (∫ z : Phase, (u 0 z - mfun t) * fIn z = 0) ∧
    (∫ z : Phase, (u 0 z - mfun t) ^ 2 * fIn z ≤ Cmom / trkH3_a N) ∧
    (∀ z : Phase, |(trkH3_a N) ^ 2 * (u 0 z - mfun t)| ≤ K)

/-- Finiteness of the weighted `L^q` moments of the stopped marginals at every
level `l ≤ n` and every time `s ∈ [0,t]`. -/
def trkH3Close_FiniteInput : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' →
    trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH3_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH3_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
  ∀ (s : ℝ), s ∈ Icc (0 : ℝ) t →
  ∀ (l : ℕ) (hl : l ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
    (∫⁻ w : Fin l → Phase,
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N l w) *
          trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s w) ^ q *
          trkH3_Wcal m q l w)
        ∂(volume : Measure (Fin l → Phase))) ≠ ⊤

/-- Canonical decomposition of the H3 flux at every time `s ∈ [0,t]`: a
measurable `c`-part density with the stopped bound `B h_k`, an exterior part
which agrees a.e. with `extProfile` when `k + 1 ≤ n` (and vanishes when `k = n`),
and the velocity-gradient pairing equal to `trkH3_fluxPair`. -/
def trkH3Close_FluxRepInput : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' →
    trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH3_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH3_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
  ∀ (s : ℝ), s ∈ Icc (0 : ℝ) t →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ i, ∀ (_hk1 : k + 1 ≤ n),
        Jext i =ᵐ[volume]
          trkH3_m6_extProfile φ m N b M0 T E k _hk1 α u Gfun mfun
            fIn W Z t s i) ∧
      (∀ i, k = n → Jext i =ᵐ[volume] (fun _ => (0 : Pos))) ∧
      (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + Jext i z)
            (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
            ∂(volume : Measure (Fin k → Phase))) =
          trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ)

/-- Uniform weighted `L^q` estimate for the exterior flux profile
`trkH3_m6_extProfile` when `k + 1 ≤ n`, together with its integrability:
the initial rate `lam0` is fixed before `Cext > 0`, which is then chosen before
`b`, `L0`, `N`, `ν`, `C₀'` and the data, such that for every `s ∈ [0,t]` and label `i`,
`fluxNorm (extProfile_i) ≤ Cext * trkH3_a N * Y_{k+1}`. -/
def trkH3Close_ExtNormInput : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∃ (Cext : ℝ), 0 < Cext ∧
  ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' →
    trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH3_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH3_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) →
  ∀ (s : ℝ), s ∈ Icc (0 : ℝ) t →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) →
  ∀ (hk1 : k + 1 ≤ n) (i : Fin k),
    Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
            fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) ∧
    trkH3_fluxNorm φ m N q lam s k
        (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) ≤
      Cext * trkH3_a N *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun
          fIn W Z lam t s

/-- Bundle of the residual analytic inputs to block H3. -/
def trkH3Close_Residuals : Prop :=
  trkH3Close_MomentInput ∧ trkH3Close_FiniteInput ∧
    trkH3Close_FluxRepInput ∧ trkH3Close_ExtNormInput


end VPFPChaos.Tracking.H3Close
