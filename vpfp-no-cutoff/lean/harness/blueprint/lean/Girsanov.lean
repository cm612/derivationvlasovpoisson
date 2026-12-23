import Dynkin
import VPFPChaos.Setting.Limit
import VPFPChaos.Infra.ODE.OnePath
import VPFPChaos.Infra.Entropy.LowerSemicontinuity
import VPFPChaos.Infra.Entropy.Density
import VPFPChaos.Infra.Entropy.Gibbs

/-! Blueprint statements for GIRSANOV.md (all proofs `sorry`). Imports the scratch file `Dynkin`. -/

open MeasureTheory ProbabilityTheory CoulombCutoff Filter Topology InformationTheory
open scoped NNReal ENNReal

set_option warn.classDefReducibility false

namespace VPFPChaos.Blueprint

section prog
variable {U : Type*} [MeasurableSpace U] {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Progressive measurability for the filtration `filt`. -/
def IsProg (f : ℝ≥0 → Samp U N → E) : Prop :=
  ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (filt t)]
    (fun q : Set.Iic t × Samp U N => f q.1 q.2)

theorem isProg_of_continuous_adapted (f : ℝ≥0 → Samp U N → E) (hc : ∀ p, Continuous fun t => f t p)
    (ha : ∀ t, Measurable[filt t] (f t)) : IsProg f := by sorry

theorem isProg_indicator_lt (ζ : Samp U N → ℝ≥0∞) (hζ : IsStopTime ζ) (f : ℝ≥0 → Samp U N → E)
    (hf : IsProg f) : IsProg (fun u p => if (u : ℝ≥0∞) < ζ p then f u p else 0) := by sorry

theorem isProg_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] {f : ℝ≥0 → Samp U N → E} (hf : IsProg f) {g : ℝ≥0 → E → F}
    (hg : Measurable fun q : ℝ≥0 × E => g q.1 q.2) : IsProg (fun u p => g u (f u p)) := by sorry

end prog

section gauss
variable {N : ℕ}

/-- **Gaussian shift** (Cameron-Martin for one step): for `δ` and bounded measurable `H`,
`∫ exp(-⟨δ,x⟩ - h|δ|²/2) H(x + hδ) dγ_h(x) = ∫ H dγ_h`, `γ_h = N(0, h I)` on `(ℝ³)^N`. -/
theorem gauss_shift (h : ℝ≥0) (hh : h ≠ 0) (δ : Fin N → Pos) {H : (Fin N → Pos) → ℝ}
    (hH : Measurable H) {B : ℝ} (hB : ∀ x, |H x| ≤ B) :
    ∫ x, Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * H (fun i => x i + (h : ℝ) • δ i) ∂(Measure.pi fun _ : Fin N => gaussPos h)
      = ∫ x, H x ∂(Measure.pi fun _ : Fin N => gaussPos h) := by sorry

end gauss

section mesh
variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- Log-likelihood of a drift frozen on the mesh: `Λ = ∑_m ∑_i (δ_m^i · Δw_m^i + h |δ_m^i|²/2)`. -/
noncomputable def Lam (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range n, ∑ i, (inner ℝ (δf m p i) (incr (mesh 0 T n m) (T / n) p i)
    + ((T / n : ℝ≥0) : ℝ) / 2 * ‖δf m p i‖ ^ 2)

/-- Data of the shifted Gaussian steps: the initial data and `Δw_m + h δ_m`. -/
noncomputable def meshVec (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos) (p : Samp U N) :
    U × (Fin n → Fin N → Pos) :=
  (p.1, fun m i => incr (mesh 0 T n m) (T / n) p i + ((T / n : ℝ≥0) : ℝ) • δf m p i)

theorem measurable_Lam (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable (δf m)) : Measurable (Lam T n δf) := by sorry

theorem measurable_meshVec (T : ℝ≥0) (n : ℕ) (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable (δf m)) : Measurable (meshVec T n δf) := by sorry

/-- **Discrete Girsanov** (decision P2). `Q = e^{-Λ} P` is a probability measure and under `Q` the
pair (initial data, shifted steps) has the product law `ν ⊗ γ_h^{⊗n}`. Induction on the number
of steps, using `indep_incr`, `law_incr` and `gauss_shift`. -/
theorem law_meshVec_density (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    IsProbabilityMeasure ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p)))
      ∧ ((Pr ν W).withDensity fun p => ENNReal.ofReal (Real.exp (-Lam T n δf p))).map
          (meshVec T n δf)
        = ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)) := by
  sorry

/-- `E Λ = (h/2) ∑_m E |δ_m|²` (the martingale part has mean zero). -/
theorem integral_Lam (hW : IsWienerMeasure W) {T : ℝ≥0} {n : ℕ} (δf : ℕ → Samp U N → Fin N → Pos)
    (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m)) {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    ∫ p, Lam T n δf p ∂(Pr ν W)
      = ((T / n : ℝ≥0) : ℝ) / 2 * ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W) := by
  sorry

/-- Entropy of the shifted steps: `KL(P∘meshVec | ν⊗γ^n) ≤ ∫ Λ dP`. -/
theorem klDiv_meshVec_le (hW : IsWienerMeasure W) {T : ℝ≥0} (hT : T ≠ 0) {n : ℕ} (hn : 0 < n)
    (δf : ℕ → Samp U N → Fin N → Pos) (hm : ∀ m, Measurable[filt (mesh 0 T n m)] (δf m))
    {Cδ : ℝ} (hb : ∀ m p i, ‖δf m p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (meshVec T n δf))
        (ν.prod (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin N => gaussPos (T / n)))
      ≤ ENNReal.ofReal (((T / n : ℝ≥0) : ℝ) / 2 *
          ∑ m ∈ Finset.range n, ∫ p, ∑ i, ‖δf m p i‖ ^ 2 ∂(Pr ν W)) := by sorry

end mesh

section interp
variable {N : ℕ}

/-- Piecewise linear path through the partial sums of the steps `y_m`. -/
noncomputable def interp (T : ℝ≥0) (n : ℕ) (y : Fin n → Fin N → Pos) : Fin N → C(ℝ≥0, Pos) :=
  fun i => ⟨fun s => ∑ m : Fin n,
      (max 0 (min 1 ((s - mesh 0 T n m) / ((T / n : ℝ≥0) : ℝ)))) • y m i, by sorry⟩

theorem interp_mesh (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (y : Fin n → Fin N → Pos) (k : ℕ)
    (hk : k ≤ n) (i : Fin N) :
    interp T n y i (mesh 0 T n k) = ∑ m : Fin n, if m.val < k then y m i else 0 := by sorry

theorem continuous_interp (T : ℝ≥0) (n : ℕ) : Continuous (interp (N := N) T n) := by sorry

/-- Sup distance of two noise paths on `[0,T]`. -/
noncomputable def supDist (T : ℝ≥0) (w w' : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ≥0) T, ‖w s - w' s‖

theorem supDist_interp_le (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (w : C(ℝ≥0, Pos)) (η : ℝ)
    (hη : ∀ s s' : ℝ≥0, s ≤ T → s' ≤ T → |(s : ℝ) - s'| ≤ ((T / n : ℝ≥0) : ℝ) →
      ‖w s - w s'‖ ≤ η) (i : Fin N) :
    supDist T (interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i) w ≤ η := by
  sorry

end interp

section solutionMap
variable {N : ℕ}

/-- Interface (`Infra/ODE/OnePath`): Lipschitz dependence of the one-particle solution
on the start and on the noise path in the sup norm on `[0,T]` (Gronwall with the integrable
`ℓ`); `onePath` is the chosen solution of `Setting/Limit.lean`. -/
theorem onePath_lipschitz (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (z z' : Phase) (w w' : C(ℝ≥0, Pos)),
      w 0 = 0 → w' 0 = 0 →
      dist (onePath I T E z w) (onePath I T E z' w') ≤ Cg * (‖z - z'‖ + supDist T w w') := by
  sorry

theorem measurable_onePath (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) :
    Measurable fun q : Phase × C(ℝ≥0, Pos) => onePath I T E q.1 q.2 := by sorry

/-- Solution map of the `N` comparison particles from initial data and noise. -/
noncomputable def compMap (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (q : Config N × (Fin N → C(ℝ≥0, Pos))) : Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (q.1 i) (q.2 i)

end solutionMap

section freeze
/-- Window average of `f` over the previous mesh interval `[t_{m-1}, t_m)`, `t_m = ⌊s/h⌋ h`;
zero on the first interval. -/
noncomputable def winAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0) (n : ℕ)
    (f : ℝ → E) (m : ℕ) : E :=
  if m = 0 then 0 else (((T / n : ℝ≥0) : ℝ))⁻¹ • ∫ u in (mesh 0 T n (m - 1) : ℝ)..(mesh 0 T n m : ℝ), f u

/-- **Lebesgue differentiation along the left window**: for bounded measurable `f` and almost
every `s`, the previous-window average at the mesh interval containing `s` tends to `f s`. -/
theorem winAvg_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : LocallyIntegrable f volume) (T : ℝ≥0) :
    ∀ᵐ s : ℝ, 0 < s → s < T →
      Tendsto (fun n : ℕ => winAvg T n f (⌊s / ((T / n : ℝ≥0) : ℝ)⌋₊)) atTop (𝓝 (f s)) := by
  sorry

end freeze

section main
variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

open Classical in
/-- The drifted noise `w_i + ∫_0^· δ_i` (a continuous path; the fallback `w_i` is never used
for bounded measurable `δ`, see `continuous_driftPath`). -/
noncomputable def driftPath (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (i : Fin N) :
    C(ℝ≥0, Pos) :=
  if h : Continuous fun s : ℝ≥0 => p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i
  then ⟨_, h⟩ else p.2 i

theorem driftPath_apply {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) :
    ∀ s, driftPath δ p i s = p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by sorry

/-- The comparison paths of paper L752-790: `Z̃_i = Ψ(z_i(0), w_i + ∫ δ_i)`. -/
noncomputable def compPaths (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) :
    Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (z0 p.1 i) (driftPath δ p i)

/-- `E ∫_0^T ∑_i |δ_i|² du`. -/
noncomputable def driftEnergy (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) : ℝ :=
  ∫ p, (∫ u in (0 : ℝ)..(T : ℝ), ∑ i, ‖δ u.toNNReal p i‖ ^ 2) ∂(Pr ν W)

/-- **Pair lower semicontinuity of the relative entropy** (new tool, next to
`klDiv_law_le_of_tendstoInMeasure`): both laws move. -/
theorem klDiv_law_le_of_tendstoInMeasure_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω₁ → E} {Y : Ω₁ → E} {X' : ℕ → Ω₂ → E} {Y' : Ω₂ → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hX' : ∀ n, Measurable (X' n))
    (hY' : Measurable Y') (hconv : TendstoInMeasure P₁ X atTop Y)
    (hconv' : TendstoInMeasure P₂ X' atTop Y') {c : ℕ → ℝ} {c0 : ℝ}
    (hc : Tendsto c atTop (𝓝 c0))
    (hK : ∀ n, klDiv (P₁.map (X n)) (P₂.map (X' n)) ≤ ENNReal.ofReal (c n)) :
    klDiv (P₁.map Y) (P₂.map Y') ≤ ENNReal.ofReal c0 := by sorry

/-- **Entropy of the comparison paths** (paper `eq:likelihood`-`eq:entropy`, i.i.d. start).
`δ` is adapted (progressive), bounded, `ν.map z0` is the product law `f_in^{⊗N}`. Then
`H(Law_P(Z̃_{[0,T]}) | P^{⊗N}) ≤ (1/2) E ∫_0^T ∑_i |δ_i|² du`. For the paper's `δ`,
`(1/2) E ∫ ∑ |δ_i|² = 𝒜(T)/(4σ)`. -/
theorem girsanov_klDiv (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    (hz0law : ν.map z0 = Measure.pi fun _ : Fin N => initialMeasure fIn)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδ : IsProg δ)
    (hmeas : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal (driftEnergy ν W T δ / 2) := by sorry

/-- **Entropy case** (general initial law `μ` with finite entropy): additive initial term. -/
theorem girsanov_klDiv_entropy (hW : IsWienerMeasure W) (I : Interaction) {fIn : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fIn)] {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (hz0 : Measurable z0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (hz0law : ν.map z0 = μ)
    (hent : klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn) ≠ ⊤)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (hδ : IsProg δ)
    (hmeas : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) {Cδ : ℝ}
    (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    klDiv ((Pr ν W).map (compPaths I T E z0 δ))
        (Measure.pi fun _ : Fin N => onePathLaw I T fIn E W)
      ≤ ENNReal.ofReal ((klDiv μ (Measure.pi fun _ : Fin N => initialMeasure fIn)).toReal
          + driftEnergy ν W T δ / 2) := by sorry


open Classical in
/-- **The comparison paths agree with the true particles up to `τ_i`.** If `Z_i` solves the
particle equation with drift `b_i` on `[0, τ_i]`, then with
`δ_i(u) = 1_{u<τ_i} (b_i(u) - E_u(X_i(u)))/√(2σ)` the comparison path `Z̃_i = Ψ(z_i(0), w_i + ∫δ_i)`
equals `Z_i` on `[0, τ_i ∧ T]`; the indicator `u ≤ T` keeps `δ` supported in `[0,T]`, where `OneField` controls `E` (uniqueness for the one-particle equation, `oneEq_global_unique`). -/
theorem compPaths_eq_of_sol (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField T E ℓ) (z0 : U → Config N) (τ : Fin N → Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Config N) (b : ℝ≥0 → Samp U N → Fin N → Pos) {Cδ : ℝ}
    (hZc : ∀ p, Continuous fun t => Z t p) (hZ0 : ∀ p, Z 0 p = z0 p.1)
    (hbm : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2) (hbb : ∀ u p i, ‖b u p i‖ ≤ Cδ)
    (p : Samp U N) (hw0 : ∀ i, p.2 i 0 = 0)
    (hpos : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).1 = (Z 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (Z u.toNNReal p i).2)
    (hvel : ∀ (i : Fin N) (t : ℝ≥0), (t : ℝ≥0∞) ≤ τ i p →
      (Z t p i).2 = (Z 0 p i).2 + (∫ u in (0 : ℝ)..(t : ℝ), b u.toNNReal p i)
        + Real.sqrt (2 * I.σ) • p.2 i t)
    (i : Fin N) (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : ((t : ℝ).toNNReal : ℝ≥0∞) ≤ τ i p) :
    compPaths I T E z0
      (fun u q j => if u ≤ T ∧ (u : ℝ≥0∞) < τ j q then
        (Real.sqrt (2 * I.σ))⁻¹ • (b u q j - E u (Z u q j).1) else 0) p i t = Z t.1.toNNReal p i := by
  sorry

end main

end VPFPChaos.Blueprint
