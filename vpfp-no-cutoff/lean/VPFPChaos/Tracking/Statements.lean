module

public import VPFPChaos.Setting.SecondaryStatements

/-!
# Statements for `VPFP-tracking.tex` (frozen; changed only by the chief)

Repulsive Coulomb interaction on `ℝ³`, kernel `K(x) = x/|x|³`, `K(0) = 0`, velocity diffusivity `ν ≥ 0`.

* The sample space of `N` particles is the canonical one: initial configuration and noises, with the product measure `sampleLaw`.
  A solution is any map `Z` on it which solves `eq:sde` for almost every sample. Its measurability is part of the conclusions, so
  that no law below is the default value `0` of `Measure.map`.
* Moments are lower Lebesgue integrals in `[0,∞]`, hence no default value for a non-integrable function.
* `tvDist` is the total variation dual to the supremum norm, as in the paper.
* The constants depend only on `T, C₀, m, κ` (and `p, r` where displayed): they are chosen before `ν, N, k, f_in, E`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The Coulomb kernel `K(x) = x/|x|³`, `K(0) = 0`. -/
noncomputable def kC (x : Pos) : Pos := (‖x‖ ^ 3)⁻¹ • x

/-- `F_i = N⁻¹ ∑_{j ≠ i} K(X_i - X_j)`. -/
noncomputable def forceC (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, kC ((z i).1 - (z j).1)

/-- The noises of `N` particles. -/
abbrev Noise (N : ℕ) := Fin N → C(ℝ≥0, Pos)

/-- `eq:sde` on `[0,T]` for one sample: continuous, without collision, in integral form. -/
structure IsSol (ν : ℝ) {N : ℕ} (T : ℝ) (z0 : Config N) (w : Noise N) (Z : ℝ → Config N) : Prop where
  continuousOn : ContinuousOn Z (Icc 0 T)
  noCollision : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → (Z t i).1 ≠ (Z t j).1
  position : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  velocity : ∀ t ∈ Icc 0 T, ∀ i, (Z t i).2 = (z0 i).2 + (∫ s in (0 : ℝ)..t, forceC N (Z s) i)
    + Real.sqrt (2 * ν) • noiseAt (w i) t

/-- The reference equation with field `E` on `[0,T]` for one sample. -/
structure IsRef (ν : ℝ) (E : ℝ → Pos → Pos) (T : ℝ) (z0 : Phase) (w : C(ℝ≥0, Pos)) (γ : ℝ → Phase) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 T)
  integrable : IntervalIntegrable (fun s => E s (γ s).1) volume 0 T
  position : ∀ t ∈ Icc 0 T, (γ t).1 = z0.1 + ∫ s in (0 : ℝ)..t, (γ s).2
  velocity : ∀ t ∈ Icc 0 T, (γ t).2 = z0.2 + (∫ s in (0 : ℝ)..t, E s (γ s).1) + Real.sqrt (2 * ν) • noiseAt w t

/-- One particle: initial point of density `fIn`, noise of law `W`. -/
noncomputable def oneLaw (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) : Measure (Phase × C(ℝ≥0, Pos)) :=
  (initialMeasure fIn).prod W

/-- `N` independent initial points of density `fIn` and `N` independent noises. -/
noncomputable def sampleLaw (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) : Measure (Config N × Noise N) :=
  (Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)

/-- The hypotheses `eq:data` with the reference process `γ`: `f_in` is a probability density with
`f_in ≤ C₀ ⟨x⟩^{-m} e^{-κ|v|²}`; `E_t = K * ρ_t` on `[0,T]`, where `ρ_t` is the law of the reference position; `E` is bounded by `C₀`
and `C₀`-Lipschitz in `x`. -/
structure IsData (T C₀ m κ ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) : Prop where
  wiener : IsWienerMeasure W
  measurable : Measurable fIn
  nonneg : ∀ z, 0 ≤ fIn z
  mass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1
  bound : ∀ z, fIn z ≤ C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))
  solves : ∀ᵐ p ∂(oneLaw fIn W), IsRef ν E T p.1 p.2 (γ p)
  aemeasurable : ∀ t ∈ Icc 0 T, AEMeasurable (fun p => γ p t) (oneLaw fIn W)
  field_eq : ∀ t ∈ Icc 0 T, ∀ x, E t x = ∫ y, kC (x - y) ∂((oneLaw fIn W).map fun p => (γ p t).1)
  field_le : ∀ t ∈ Icc 0 T, ∀ x, ‖E t x‖ ≤ C₀
  field_lip : ∀ t ∈ Icc 0 T, ∀ x y, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖

/-- `|x - x'| + |v - v'|`, as a number in `[0,∞]`. -/
noncomputable def dPhase (z z' : Phase) : ℝ≥0∞ := ENNReal.ofReal (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖)

/-- `d_i(t)`: distance between particle `i` and its reference process with the same inputs. -/
noncomputable def dev {N : ℕ} (Z : Config N × Noise N → ℝ → Config N) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    (ω : Config N × Noise N) (i : Fin N) (t : ℝ) : ℝ≥0∞ :=
  dPhase (Z ω t i) (γ (ω.1 i, ω.2 i) t)

/-- `‖u‖_{ℓ_N^r}`, `‖u‖^r = N⁻¹ ∑ |u_i|^r`. -/
noncomputable def avgNorm {N : ℕ} (r : ℝ) (u : Fin N → ℝ≥0∞) : ℝ≥0∞ := ((N : ℝ≥0∞)⁻¹ * ∑ i, u i ^ r) ^ (1 / r)

/-- `S_{N,r} = sup_{0 < t ≤ T} ‖d(t)‖_{ℓ_N^r} / t`. -/
noncomputable def trackSup {N : ℕ} (r T : ℝ) (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, avgNorm r (fun i => dev Z γ ω i t) / ENNReal.ofReal t

/-- `‖S‖_{L^p(ℙ)}`. -/
noncomputable def lpNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (S : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, S ω ^ p ∂P) ^ (1 / p)

/-- The paths of one particle on `[0,T]`. -/
abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, Phase)

/-- Uniform distance between two paths, with `|x| + |v|` on phase space. -/
noncomputable def dPath {T : ℝ} (a b : Path T) : ℝ≥0∞ := ⨆ t, dPhase (a t) (b t)

/-- Infimum coupling cost for a cost with values in `[0,∞]`. -/
noncomputable def couplingCost {α : Type*} [MeasurableSpace α] (c : α → α → ℝ≥0∞) (μ μ' : Measure α) : ℝ≥0∞ :=
  ⨅ (π : Measure (α × α)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = μ'), ∫⁻ q, c q.1 q.2 ∂π

/-- `P_N^{(k)}` is `μk` and `P` is `μ₁`: laws of the paths (`G`, `g` are continuous versions). -/
structure ArePathLaws {N : ℕ} (T : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (k : ℕ) (hk : k ≤ N) (μk : Measure (Fin k → Path T)) (μ₁ : Measure (Path T)) : Prop where
  particles : ∃ G : Config N × Noise N → Fin k → Path T, AEMeasurable G (sampleLaw N fIn W) ∧
    (∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i (t : Icc (0 : ℝ) T), G ω i t = Z ω t (Fin.castLE hk i)) ∧ μk = (sampleLaw N fIn W).map G
  reference : ∃ g : Phase × C(ℝ≥0, Pos) → Path T, AEMeasurable g (oneLaw fIn W) ∧
    (∀ᵐ p ∂(oneLaw fIn W), ∀ t : Icc (0 : ℝ) T, g p t = γ p t) ∧ μ₁ = (oneLaw fIn W).map g

/-- `Z` solves `eq:sde` for almost every sample. -/
def Solves {N : ℕ} (T ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (Z : Config N × Noise N → ℝ → Config N) : Prop :=
  ∀ᵐ ω ∂(sampleLaw N fIn W), IsSol ν T ω.1 ω.2 (Z ω)

/-- The range of diffusivities: `ℓ² exp(L₀ L^{1/3}) ≤ ν ≤ 1`, `ℓ = N^{-1/3}`, `L = log(e+N)`. -/
def InRange (L₀ ν : ℝ) (N : ℕ) : Prop :=
  (N : ℝ) ^ (-(2 / 3) : ℝ) * Real.exp (L₀ * Real.log (Real.exp 1 + N) ^ (1 / 3 : ℝ)) ≤ ν ∧ ν ≤ 1

/-- **T0.** Global solutions without collisions, for almost every sample, for every `ν ≥ 0`; hence the statements below are about
an existing object, and the path laws exist. -/
def ExistenceClaim : Prop :=
  ∀ (T C₀ m κ ν : ℝ), 0 < T → 3 < m → 0 < κ → 0 ≤ ν → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ → ∀ N : ℕ, 1 ≤ N →
    (∃ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z) ∧
    ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
      ∀ (k : ℕ) (hk : k ≤ N), ∃ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁

/-- **T1**, `eq:tv`. -/
def TVClaim : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ → ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L₀ ν N → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → ∀ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ →
          tvDist μk (Measure.pi fun _ : Fin k => μ₁) ≤ C * min 1 (k * ((N : ℝ) * ν ^ 2) ^ (-(1 / 3) : ℝ))

/-- **T2**, `eq:path`: both inequalities. -/
def PathClaim : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ → ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L₀ ν N → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        (∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → ∀ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ →
          (k : ℝ≥0∞)⁻¹ * couplingCost (fun a b => ∑ i, dPath (a i) (b i)) μk (Measure.pi fun _ : Fin k => μ₁) ≤
            ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t ∈ Icc 0 T, dev Z γ ω i t ∂(sampleLaw N fIn W)) ∧
        ∫⁻ ω, (N : ℝ≥0∞)⁻¹ * ∑ i, ⨆ t ∈ Icc 0 T, dev Z γ ω i t ∂(sampleLaw N fIn W) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3) : ℝ))

/-- **T3**, upper bound in `eq:track`, with `S_{N,r}` for every `1 ≤ r < 3/2` (`rem:strong`). -/
def TrackUpperClaim : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ → ∃ L₀ : ℝ, 0 < L₀ ∧
    ∀ p r : ℝ, 0 < p → p < 3 / 2 → 1 ≤ r → r < 3 / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L₀ ν N → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          lpNorm (sampleLaw N fIn W) p (trackSup r T Z γ) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3) : ℝ))

/-- **T4**, lower bound in `eq:track`, for `0 ≤ ν ≤ 1`, and the infinite moment of order `3/2` (`rem:strong`). -/
def TrackLowerClaim : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
    (∀ p : ℝ, 0 < p → p < 3 / 2 → ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
        ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
          ENNReal.ofReal (c * (N : ℝ) ^ (-(1 / 3) : ℝ)) ≤ lpNorm (sampleLaw N fIn W) p (trackSup 1 T Z γ)) ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∫⁻ ω, trackSup 1 T Z γ ω ^ (3 / 2 : ℝ) ∂(sampleLaw N fIn W) = ⊤

/-- **T5**, the remark of Section 5: `W_p` with the `ℓ^p` product distance, `1 < p < 3/2`, on phase paths, on position paths and
at fixed times. -/
def WpClaim : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ p : ℝ, 1 < p → p < 3 / 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L₀ ν N → ∀ fIn W E γ, IsData T C₀ m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k → ∀ μk μ₁, ArePathLaws T fIn W Z γ k hk μk μ₁ →
          couplingCost (fun a b => ∑ i, dPath (a i) (b i) ^ p) μk (Measure.pi fun _ : Fin k => μ₁) ^ (1 / p) ≤
            ENNReal.ofReal (C * (k : ℝ) ^ (1 / p) * ((N : ℝ) ^ (-(1 / 3) : ℝ) + (N : ℝ) ^ (1 / 2 - 1 / p))) ∧
          couplingCost (fun a b => ∑ i, (⨆ t, ENNReal.ofReal ‖(a i t).1 - (b i t).1‖) ^ p) μk (Measure.pi fun _ : Fin k => μ₁)
              ^ (1 / p) ≤ ENNReal.ofReal (C * (k : ℝ) ^ (1 / p) * (N : ℝ) ^ (-(1 / 3) : ℝ)) ∧
          ∀ t : Icc (0 : ℝ) T,
            couplingCost (fun a b : Fin k → Phase => ∑ i, dPhase (a i) (b i) ^ p) (μk.map fun a i => a i t)
                ((Measure.pi fun _ : Fin k => μ₁).map fun a i => a i t) ^ (1 / p) ≤
              ENNReal.ofReal (C * (k : ℝ) ^ (1 / p) * (N : ℝ) ^ (-(1 / 3) : ℝ))

/-- Everything to be proved for `VPFP-tracking.tex`. -/
def AllClaims : Prop :=
  ExistenceClaim ∧ TVClaim ∧ PathClaim ∧ TrackUpperClaim ∧ TrackLowerClaim ∧ WpClaim

end VPFPChaos.Tracking
