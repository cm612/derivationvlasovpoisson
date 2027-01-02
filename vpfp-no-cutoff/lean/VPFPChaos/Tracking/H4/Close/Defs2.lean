module

public import VPFPChaos.Tracking.H4.Close.Defs
public import VPFPChaos.Tracking.Interface.A4

/-!
# H4: the targets of the second round

`trkH4c_BoundsClaim` (flux and source at a fixed time, from the projection of H3), `trkH4c_YineqClaim` (the inequality for
`Y_k`). Then `trkH4All` follows from `trkH4c_YineqClaim`, `trkH3All` and `trkA4All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H1Time VPFPChaos.Tracking.H1Sharp
open scoped NNReal ENNReal

/-- The conclusion of `trkH4c_WeakClaim` as a predicate. -/
def trkH4c_IsWeak (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (ν b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t : ℝ)
    (g S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (𝒦 : Set (Fin k → Phase)) (M : ℝ) : Prop :=
    IsCompact 𝒦 ∧
    Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2) ∧
    Measurable (fun p : ℝ × (Fin k → Phase) => S p.1 p.2) ∧
    (∀ i, Measurable fun p : ℝ × (Fin k → Phase) => J p.1 i p.2) ∧
    (∀ s z, 0 ≤ g s z ∧ g s z ≤ M ∧ 0 ≤ S s z ∧ S s z ≤ M ∧ ∀ i, ‖J s i z‖ ≤ M) ∧
    (∀ s z, (z ∉ 𝒦 ∨ ∃ i j, i ≠ j ∧ ‖(z i).1 - (z j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)) →
      g s z = 0 ∧ S s z = 0 ∧ ∀ i, J s i z = 0) ∧
    (∀ s ∈ Icc (0 : ℝ) t,
      trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
        = volume.withDensity (fun z => ENNReal.ofReal (g s z))) ∧
    (∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ, Continuous ψ → HasCompactSupport ψ →
      (∀ z, 0 ≤ ψ z) → ∫ z, S s z * ψ z
        = trkH2_absSourcePair φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) ∧
    (∀ s ∈ Icc (0 : ℝ) t, ∀ i, ∀ Ψ : (Fin k → Phase) → Pos, Continuous Ψ → HasCompactSupport Ψ →
      ∫ z, inner ℝ (J s i z) (Ψ z)
        = trkH4c_fluxVec φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s i Ψ) ∧
    trkH1WeakTime k ν t (trkH4c_driftR φ N T E k) (fun _ _ => 0) S J g

/-- **Target 4.** Flux and source at a fixed time. `C3` is the constant of the projection and of the norm of `A` in H3. -/
def trkH4c_BoundsClaim : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH4_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∀ (C3 : ℝ), 0 < C3 →
  ∃ C : ℝ, 0 < C ∧
  ∀ (b : ℝ), 0 < b → ∀ (L0 : ℝ), 2 * b + 1 < L0 →
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' → trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH4_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH4_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
    (∀ s ∈ Icc (0 : ℝ) t, ∀ (j : ℕ), (j = 1 ∨ j = 2) → ∀ (hkj : k + j ≤ n)
        (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ),
      trkH3_projection φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C3 j hkj Φ) →
    trkH3_A_norm φ N q ≤ ENNReal.ofReal (C3 * trkH4_a N) →
  ∀ (g S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (𝒦 : Set (Fin k → Phase)) (M : ℝ),
    trkH4c_IsWeak φ m N ν b M0 T E k hk α u Gfun mfun fIn W Z t g S J 𝒦 M →
  ∀ s ∈ Icc (0 : ℝ) t,
    let Y : ℕ → ℝ := fun l => trkH4_Yc φ m N b M0 T E l q α u Gfun mfun fIn W Z lam t s
    (∀ i : Fin k, trkH3_fluxNorm φ m N q lam s k (fun z => J s i z)
        ≤ C * (trkH4_B b N * Y k + trkH4_a N * Y (k + 1))) ∧
    ∫ z, g s z ^ (q - 1) * S s z * (Real.exp ((q : ℝ) * (lam s * trkH4_Hk φ N k z)) * trkH4_Wcal m q k z)
      ≤ Y k ^ (q - 1) *
        (C * (k : ℝ) * (|α| * trkH4_B b N * trkH4_U Gfun s) * Y k
          + C * (k : ℝ) * |α| * trkH4_a N * trkH4_U Gfun s * Y (k + 1)
          + C * (N : ℝ) * |α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun s * Y (k + 2)
          + C * (N : ℝ) * ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun s * Y (k + 1))

/-- **Target 5.** The first clause of `trkH4All`, for every large constant. -/
def trkH4c_YineqClaim : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH4_Mollifier φ →
  ∀ (M0 : ℝ), 0 < M0 →
  ∀ (lam0 : ℝ), 0 < lam0 → lam0 < min (κ / 2) (1 / 2) →
  ∃ C : ℝ, 0 < C ∧ ∀ C' : ℝ, C ≤ C' →
  ∀ (b : ℝ), 0 < b →
  ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' → trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (q : ℕ), q = trkH4_q N →
  ∀ (lam : ℝ → ℝ), trkH4_lamODE lam T → lam 0 = lam0 →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos), trkH4_Backward ν t E u Gfun →
  ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
    (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
    (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
    trkH4_Yineq φ m N ν b M0 T E k hk q α C' u Gfun mfun fIn W Z lam t

/-- Form of the energy step to be proved in the second round. -/
def trkH4c_EnergyStep : Prop :=
  trkH1SharpTime → trkH4c_WeightClaim → trkH4c_WeakClaim → trkH4c_BoundsClaim → trkH3All →
    trkH4c_YineqClaim

/-- Form of the final step. -/
def trkH4c_FinalStep : Prop := trkH4c_YineqClaim → trkH3All → trkA4All → trkH4All

end VPFPChaos.Tracking.H4.Close
