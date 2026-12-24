module
public import ThermalChaos.Stop.Loss
public import ThermalChaos.Partition.Repulsion

/-! Gate E2b, block A.  A12: relative entropy on a common set of trajectories (TeX L711-743). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- `M_* = ⌊κ log N⌋` (TeX L712), as a real number. -/
noncomputable def Mstar (κ : ℝ) (N : ℕ) : ℝ := (⌊κ * Real.log N⌋₊ : ℝ)

/-- `𝒢_M = {τ_M > T}` (TeX L715); symmetric, increasing in `M` (`stopTime_facts`). -/
def commonLevel (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (A T : ℝ) (N : ℕ)
    (M : ℝ) : Set (Config g N) :=
  {Z | ENNReal.ofReal T < stopTime g s a ρ M A Z}

/-- `m`: least positive integer with `Z ∈ 𝒢_m` (TeX L717-718); `0` if there is none. -/
noncomputable def leastLevel (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g → ℝ) (A T : ℝ)
    {N : ℕ} (Z : Config g N) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z}

/-- The good-event conclusion of `AttractionConclusion` without the marginal clause: measurable,
symmetric, inside `{T < ζ_N}`, positive and almost full mass, and the entropy of the conditional
law at every `t ∈ [0,T]` bounded by `C` (all in `ℝ≥0∞`). -/
def CommonSet (g : Geometry) (s : Sign) (β T C α : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (G : Set (Config g N)) : Prop :=
  MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g s Z) ∧
    0 < initialLaw g β ρ N G ∧
    initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) ∧
    ∀ t ∈ Icc 0 T, klDiv (conditionalF g s β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C

/-- `AttractionConclusion` is "a common set with entropy bound, and the marginal clause" (the split
of the headline into A12 and A13). -/
theorem attractionConclusion_iff (g : Geometry) (β T C α : ℝ) (ρ : Position g → ℝ) (N : ℕ) :
    AttractionConclusion g β T C α ρ N ↔
      ∃ G : Set (Config g N), CommonSet g .attract β T C α ρ N G ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
          tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤
            C * (Real.sqrt ((k:ℝ) / N) + (N:ℝ)^(-α)) := by
  unfold AttractionConclusion CommonSet
  constructor
  · rintro ⟨G, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨G, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  · rintro ⟨G, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    exact ⟨G, h1, h2, h3, h4, h5, h6, h7⟩

/-- A12a (TeX L711-722): choice of `κ` and the common event.  Hypotheses: `a` as in `RowEstimate`,
`A ≥ 0` with the loss estimate `eq:loss` for this sign (A3).  For every `κ` below a threshold `κ₀`
(`κ₀` chosen after the loss constant `C_T`, so that `e^{C_T M_*} ≤ N^{1/12}`), for `N ≥ N₀`:
`𝒢 = 𝒢_{M_*}` is measurable, symmetric, inside `{T < ζ}`, `P(𝒢ᶜ) ≤ C N^{-α}`, `P(𝒢) ≥ 1/2`, every point
of `𝒢` has a least level `1 ≤ m ≤ M_*` with `Z ∈ 𝒢_m`, and `E[m 1_𝒢] ≤ C P(𝒢)` (`E[m | 𝒢] ≤ C_T`).
Proof route: `stopTime_facts` (1: `𝒢 ⊆ {T < ζ}`; 3: monotone in `M`; 4: measurable, symmetric);
`LossEstimate` at `M = M_*` (`e^{-c M_*} ≈ N^{-cκ}`, `e^{C M_*}/N ≤ N^{-11/12}`); summing
`P(𝒢_m^c)` over `m ≤ M_*` gives `E[m 1_𝒢] ≤ 1 + Σ_m P(𝒢_m^c) ≤ C_T`.
Differences from the paper: `κ` is any value below an explicit threshold; `N₀` independent of `ρ`. -/
theorem common_event_mass (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g s β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ G : Set (Config g N), G = commonLevel g s a ρ A T N (Mstar κ N) →
          1 ≤ Mstar κ N ∧ MeasurableSet G ∧ SymmetricEvent g G ∧
          (∀ Z ∈ G, ENNReal.ofReal T < lifetime g s Z) ∧
          initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) ∧
          ENNReal.ofReal (1/2) ≤ initialLaw g β ρ N G ∧
          (∀ Z ∈ G, 1 ≤ leastLevel g s a ρ A T Z ∧ (leastLevel g s a ρ A T Z : ℝ) ≤ Mstar κ N ∧
            ENNReal.ofReal T < stopTime g s a ρ (leastLevel g s a ρ A T Z : ℝ) A Z) ∧
          ∫⁻ Z in G, (leastLevel g s a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal C * initialLaw g β ρ N G := by
  sorry

/-- A12b (TeX L729-733): `E[J(X(t)) 1_𝒢] ≤ C_T N^{-11/12}` for `t ∈ [0,T]` (so `∫ J dP_t ≤ C N^{-11/12}`
after dividing by `P(𝒢) ≥ 1/2`).  `κ` below a threshold (it must make the factor
`e^{C_T M_*} ≤ N^{1/12}` for the constants of `velocity_integration`).
Proof route: `𝒢 ⊆ {t < τ_{M_*}}`, so `E[1_𝒢 J] ≤ E_{M_*,t} J`; `velocity_integration` (position
estimate: `C e^{β(M_*+K(t))} E_Q[P S^{1/2} J]`); on at most one close pair `J = S - 1 ≤ q/r_ij`, so
`E_Q[P S^{1/2} J] ≤ Σ_{i<j} E_Q[P (q/r_ij)^{3/2} 1_{r_ij<q}]`; with `RowEstimate (1)` (`k = 2`
marks) and `∫_{|x|<q} (q/|x|)^{3/2} dx = O(q³)`: `≤ C N² q³ = C/N`; times
`e^{C_T M_*} ≤ N^{1/12}` gives `N^{1/12 - 1}`. -/
theorem jump_mean (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
              ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal (C * (N:ℝ)^(-(11/12 : ℝ))) := by
  sorry

/-- A12c (TeX L723-727): pointwise bound of the likelihood ratio on `𝒢_m`:
`dP_t/dQ (Z(t)) · P(𝒢) = likelihoodFactor ≤ exp(C_T m + σβ(D(X(t)) + J(X(t))))`.  Deterministic.
Proof route: `stopTime_facts` (alive on `[0,T]`), definition of `𝒢_m` gives `|B(0)| ≤ m`,
`|L(X(t))| < K(t) ≤ 2 m e^{AT}`, then `split_decomposition` (`B = L + D + J + O(1)`), `m ≥ 1`;
valid for both signs (for repulsion `-βJ ≤ 0` is kept as `σβJ`). -/
theorem likelihood_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N,
        ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z → ∀ t ∈ Icc 0 T,
          likelihoodFactor g s β ρ Z t ≤
            Real.exp (C * m + s.val * β * (Dval g a ρ (configPos (liveFlow g s t Z)) +
              Jval g (configPos (liveFlow g s t Z)))) := by
  sorry

/-- A12d (TeX L723-743): relative entropy on the common set, attraction.  Hypotheses as in A12a.
For `κ` small, `N ≥ N₀`, the event `𝒢 = 𝒢_{M_*}` satisfies `CommonSet` with `C, α` uniform in `ρ`:
`sup_{t ≤ T} H(Law(Z(t) | 𝒢) | Q) ≤ C` and `P(𝒢ᶜ) ≤ C N^{-α}`.
Proof route: conditional density of `P_t` at `Z(t)` is `likelihoodFactor / P(𝒢)` (`sublaw_density`,
`flow_likelihood`, injectivity of the flow, `P(𝒢) ≥ 1/2` from A12a); `likelihood_bound` gives
`log dP_t/dQ ≤ C m + βD + βJ`; `E[m | 𝒢] ≤ C` (A12a), `∫ J dP_t ≤ C N^{-11/12}` (`jump_mean`);
`gibbs_variational` with `f = 2β D` on `{R ≤ 100}` (support of `P_t`) and `RowEstimate (1)`
(`k = 0`, `λ = 2β`) gives `2β ∫ D dP_t ≤ H(P_t|Q) + C`; absorb half the entropy
(finite for fixed `N` by condition (iv), `stopTime_facts` and `finite_lifetime_close`).
Differences from the paper: the finiteness of `H(P_t|Q)` for fixed `N` ("the entropy is finite for fixed
`N` by (iv)") is part of the proof, not an input. -/
theorem common_set_entropy (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hloss : LossEstimate g .attract β Cρ a A) (T : ℝ) (hT : 0 < T) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        CommonSet g .attract β T C α ρ N (commonLevel g .attract a ρ A T N (Mstar κ N)) := by
  sorry

end ThermalChaos
