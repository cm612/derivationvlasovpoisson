module

public import VPFPChaos.Tracking.H1Sharp.Interface
public import VPFPChaos.Tracking.H2.Close.All
public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Interface.H4
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# H4: the regularised weight and the targets of the first round

The pair potential `g_a` and the force `A` are singular at `0`. Before the stop the distances are at least `N^{-4}`,
so the interaction may be changed below `ρ = N^{-4}/2` (TeX: "extend the interaction smoothly below half the
stopping distance"). `trkH4c_gR` is this potential; `trkH4c_AR = -∇ trkH4c_gR`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H1Time VPFPChaos.Tracking.H1Sharp
open scoped NNReal ENNReal

/-- The cut-off distance `N^{-4}/2`. -/
noncomputable def trkH4c_rho (N : ℕ) : ℝ := (N : ℝ) ^ (-4 : ℝ) / 2

/-- Smooth radial cut-off: `0` for `‖x‖ ≤ ρ/2`, `1` for `‖x‖ ≥ ρ`. -/
noncomputable def trkH4c_eta (ρ : ℝ) (x : Pos) : ℝ :=
  Real.smoothTransition ((‖x‖ ^ 2 - (ρ / 2) ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2))

/-- The regularised potential; equal to `g_a` for `‖x‖ ≥ N^{-4}/2`. -/
noncomputable def trkH4c_gR (φ : Pos → ℝ) (N : ℕ) (x : Pos) : ℝ :=
  trkH4c_eta (trkH4c_rho N) x * trkH4_g φ (trkH4_a N) x

/-- The regularised internal force. -/
noncomputable def trkH4c_AR (φ : Pos → ℝ) (N : ℕ) (x : Pos) : Pos :=
  -gradient (trkH4c_gR φ N) x

/-- The regularised drift, with time clamped to `[0,T]`. -/
noncomputable def trkH4c_driftR (φ : Pos → ℝ) (N : ℕ) (T : ℝ) (E : ℝ → Pos → Pos) (k : ℕ)
    (s : ℝ) (z : Fin k → Phase) : Fin k → Pos :=
  fun i => E (trkS2_clamp 0 T s) (z i).1
    + (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)

/-- The regularised energy `𝔥_k`. -/
noncomputable def trkH4c_HkR (φ : Pos → ℝ) (N : ℕ) (k : ℕ) (z : Fin k → Phase) : ℝ :=
  ∑ i : Fin k, ‖(z i).2‖ ^ 2
    + (2 / (N : ℝ)) * ∑ i : Fin k, ∑ j : Fin k,
        if i < j then trkH4c_gR φ N ((z i).1 - (z j).1) else 0

/-- A smooth positive extension to `ℝ` of the solution `lam0 / (1 + 64 lam0 s)` of `λ' = -64 λ²`, `λ(0) = lam0`. -/
noncomputable def trkH4c_lamExt (lam0 s : ℝ) : ℝ :=
  lam0 / (1 + 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s)))

/-- The weight `w = exp(q λ 𝔥_k) 𝒲_k`, regularised. -/
noncomputable def trkH4c_wR (φ : Pos → ℝ) (m : ℝ) (N q k : ℕ) (lam0 s : ℝ)
    (z : Fin k → Phase) : ℝ :=
  Real.exp ((q : ℝ) * (trkH4c_lamExt lam0 s * trkH4c_HkR φ N k z)) * trkH4_Wcal m q k z

/-- The bracket of `trkH1SharpTime` without killing. -/
noncomputable def trkH4c_bracket {k : ℕ} (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos) (w : ℝ → (Fin k → Phase) → ℝ)
    (u : ℝ) (z : Fin k → Phase) : ℝ :=
  (fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
      (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)))) / w u z
    + σ * ∑ i : Fin k, (
        ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 / (q : ℝ)
        - (((q : ℝ) - 2) / (q : ℝ)) *
          Laplacian.laplacian (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2)
    + (1 / (2 * (q : ℝ))) * ∑ i : Fin k,
        ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2

/-- **Target 2.** The weight is admissible in H1 and its bracket costs `C q` per label; the drift is Lipschitz. -/
def trkH4c_WeightClaim : Prop :=
  ∀ (T C0 m lam0 : ℝ), 0 < T → 0 ≤ C0 → 3 < m → 0 < lam0 →
  ∀ (φ : Pos → ℝ), trkH4_Mollifier φ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ (E : ℝ → Pos → Pos),
    (∀ s ∈ Icc (0 : ℝ) T, ∀ x, ‖E s x‖ ≤ C0) →
    (∀ s ∈ Icc (0 : ℝ) T, ∀ x y, ‖E s x - E s y‖ ≤ C0 * ‖x - y‖) →
  ∀ (q : ℕ), 3 ≤ q → ∀ (k : ℕ),
    ContDiff ℝ 2 (fun p : ℝ × (Fin k → Phase) => trkH4c_wR φ m N q k lam0 p.1 p.2) ∧
    (∀ s z, 0 < trkH4c_wR φ m N q k lam0 s z) ∧
    (∃ Lb : ℝ≥0, ∀ s, LipschitzWith Lb (trkH4c_driftR φ N T E k s)) ∧
    (∃ Mb : ℝ, ∀ s z, ‖trkH4c_driftR φ N T E k s z‖ ≤ Mb) ∧
    (∀ (ν : ℝ), 0 < ν → ν ≤ 1 → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Fin k → Phase,
      trkH4c_bracket q ν (trkH4c_driftR φ N T E k) (trkH4c_wR φ m N q k lam0) s z
        ≤ C * (q : ℝ) * (k : ℝ))

/-- The flux projected on the label `i`, against a vector test: `E[weight ⟨c_i + N⁻¹ ∑_{j>k} A_ij, Ψ(Z_{1:k})⟩]`. -/
noncomputable def trkH4c_fluxVec (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (i : Fin k)
    (Ψ : (Fin k → Phase) → Pos) : ℝ :=
  ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
    inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) s (Fin.castLE hk i)
        + (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
            trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
      (Ψ (fun l : Fin k => Z ω s (Fin.castLE hk l)))
    ∂(sampleLaw n fIn W)

/-- **Target 3.** Jointly measurable densities of the weighted marginal, of the absolute source and of the flux, with
all the qualitative hypotheses of `trkH1SharpTime` on `[0,t]`, and the weak inequality for the regularised drift. -/
def trkH4c_WeakClaim : Prop :=
  ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkH2_Mollifier φ →
  ∀ (b M0 : ℝ), 0 < b → 0 < M0 →
  ∀ (L0 : ℝ), 2 * b + 1 < L0 →
  ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
  ∀ (C₀' : ℝ), 0 < C₀' → trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
  ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
  ∀ Z : Config n × Noise n → ℝ → Config n,
    (∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω)) →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ),
    trkH2_Backward ν t E u Gfun →
  ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
    (α = 0 ∨ α = (trkH2_a N) ^ 2 ∨ α = -((trkH2_a N) ^ 2)) →
  ∃ (g S : ℝ → (Fin k → Phase) → ℝ) (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (𝒦 : Set (Fin k → Phase)) (M : ℝ), IsCompact 𝒦 ∧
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

end VPFPChaos.Tracking.H4.Close
