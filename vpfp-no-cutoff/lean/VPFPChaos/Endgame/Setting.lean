module

public import VPFPChaos.Infra.Girsanov.Paths
public import VPFPChaos.Infra.Girsanov.Limit
public import VPFPChaos.Infra.Dynkin.Taylor
public import VPFPChaos.Infra.Dynkin.Space
public import VPFPChaos.Hierarchy.WeakTop
public import VPFPChaos.Hierarchy.Defs
public import VPFPChaos.Stops.Defs
public import VPFPChaos.Endgame.DefsForce
public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Setting.SecondaryStatements
public import VPFPChaos.Setting.Limit
public import VPFPChaos.Setting.Noise
public import VPFPChaos.Setting.Particles
public import VPFPChaos.Forward.SmallOff
public import VPFPChaos.Limit.Marginals
public import Mathlib.Probability.Distributions.Exponential

/-!
# ENDGAME, E0-E2 setting: definitions (blueprint `ENDGAME.md` sections 0-2, `Endgame.lean`)

The sample space `Sp N`, the original probability `PP`, the relabelling `toSp`, the constants of
the stop `StopConsts`, the properties of a good stop `IsGoodStop`, the input bundle `CompSetting`
and the comparison objects `CompSetting.P`, `Z`, `tau`, `delta`, `calA`, `drift2`, `compMap`,
`Iact`, `mAct`, `rho`.

Deviation from the blueprint: the field `dynkin` of `IsGoodStop` quantifies over all horizons
`T' ≤ T` (`DynkinPair I N fIn W T' ζ`). With the single horizon `T`, `IsGoodStop.mono` does not
follow (the right-hand side of `DynkinPair` integrates over `[0,T]`, so it does not shrink with
the left-hand side). The Dynkin formula holds for every horizon, so this is the natural statement.
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-- The sample space of the comparison: `((z_0, e), w)`. -/
abbrev Sp (N : ℕ) : Type := Samp (Config N × ℝ) N

/-- The law of the initial data and the threshold: `f_in^{⊗N} ⊗ Exp(1)`. -/
noncomputable def margin (fIn : Phase → ℝ) (N : ℕ) : Measure (Config N × ℝ) :=
  (Measure.pi fun _ : Fin N => initialMeasure fIn).prod (expMeasure 1)

/-- The original probability `ℙ` of the paper (initial data, threshold, all Brownian motions). -/
noncomputable abbrev PP (fIn : Phase → ℝ) (N : ℕ) (W : Measure C(ℝ≥0, Pos)) : Measure (Sp N) :=
  Pr (N := N) (margin fIn N) W

/-- Reordering `((z_0, w), e) ↦ ((z_0, e), w)`. -/
def toSp {N : ℕ} : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → Sp N :=
  fun ω => ((ω.1.1, ω.2), ω.1.2)

/-- `toSp` is a measure preserving map (a product rearrangement). -/
theorem toSp_measurePreserving (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)] (N : ℕ)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure W] :
    MeasurePreserving (toSp (N := N))
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod (expMeasure 1))
      (PP fIn N W) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h1 := measurePreserving_prodAssoc (Measure.pi fun _ : Fin N => initialMeasure fIn)
    (Measure.pi fun _ : Fin N => W) (expMeasure 1)
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : Fin N => initialMeasure fIn)).prod
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin N => W) (ν := expMeasure 1))
  have h3 := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin N => initialMeasure fIn)
    (expMeasure 1) (Measure.pi fun _ : Fin N => W)).symm MeasurableEquiv.prodAssoc
  convert h3.comp (h2.comp h1) using 1
  all_goals rfl

/-- Relabelling of the sample: `(z_0 ∘ σ, e, w ∘ σ)`. -/
def permSp {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : Sp N) : Sp N :=
  (((fun i => p.1.1 (σ i)), p.1.2), fun i => p.2 (σ i))

/-- The constants delivered by the exit estimates (STOPS). -/
structure StopConsts where
  A : ℝ
  M : ℝ
  l0 : ℝ
  κ : ℝ
  C0 : ℝ
  C : ℝ
  CF : ℝ

/-- Sanity conditions on the constants of `prop_weights`/STOPS. -/
def StopConsts.Ok (c : StopConsts) (I : Interaction) (T : ℝ≥0) : Prop :=
  0 < c.l0 ∧ 2 * I.c * c.l0 ≤ 1 ∧ 0 ≤ c.κ ∧ (T : ℝ) * c.κ ≤ Real.log 2 ∧ 0 ≤ c.A ∧ 1 ≤ c.M ∧ 1 ≤ c.C0

/-- **The dual bound for the original process**, for translation invariant `h`. -/
def DualBound (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0) (c : StopConsts)
    (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (ι : Fin k → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
    ∀ h : (Fin k → Phase) → ℝ≥0∞, Measurable h → (∀ a b z, h (shift a b z) = h z) →
      ∫⁻ p, (if (t : ℝ≥0∞) < ζ p then h (fun l => solAt I p.2 p.1.1 t (ι l)) else 0) ∂(PP fIn N W)
        ≤ ENNReal.ofReal (c.C0 ^ k) ^ (1 / 256 : ℝ) *
          (∫⁻ z in Aset I.ε I.geom N c.A k, h z ^ (256 / 255 : ℝ) *
            ENNReal.ofReal (wk I N hk c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)

/-- `∑_m |∇_{v_m} ψ|` for a function of two labels. -/
noncomputable def gradV (ψ : (Fin 2 → Phase) → ℝ) (z : Fin 2 → Phase) : ℝ :=
  ∑ m : Fin 2, ‖gradient (fun v => ψ (Function.update z m ((z m).1, v))) (z m).2‖

open Classical in
/-- The external flux on the pair `ι` from the other labels. -/
noncomputable def fluxTerm (I : Interaction) (N : ℕ) (ι : Fin 2 → Fin N) (ψ : (Fin 2 → Phase) → ℝ)
    (z : Config N) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => ∀ m, l ≠ ι m), ∑ m : Fin 2, (N : ℝ)⁻¹ *
    inner ℝ (I.K ((z (ι m)).1 - (z l).1))
      (gradient (fun v => ψ (Function.update (fun m' => z (ι m')) m ((z (ι m)).1, v))) (z (ι m)).2)

/-- **The flux bound for the original process**, with the signed flux averaged before the absolute value. -/
def FluxBound (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0) (c : StopConsts)
    (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (ι : Fin 2 → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ),
    IsC3b ψ K → (∀ a b z, ψ (shift a b z) = ψ z) →
    ENNReal.ofReal |∫ p, (if (t : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 t) else 0) ∂(PP fIn N W)|
      ≤ ENNReal.ofReal c.CF * (∫⁻ z in Aset I.ε I.geom N c.A 2, ENNReal.ofReal (gradV ψ z) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (by norm_num : 0 < 2) c.l0 c.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)

/-- **Dynkin's formula for a pair, stopped at `ζ`, for the original process**. -/
def DynkinPair (I : Interaction) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (T : ℝ≥0)
    (ζ : Sp N → ℝ≥0∞) : Prop :=
  ∀ (ι : Fin 2 → Fin N), Function.Injective ι → ∀ (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ), IsC3b ψ K →
    (∀ z, 0 ≤ ψ z) → ∀ φ : (Fin 2 → Phase) → ℝ, Measurable φ → (∀ z, 0 ≤ φ z) →
      (1 / 2 : ℝ≥0∞) * ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
          ENNReal.ofReal (φ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) else 0)) ∂(PP fIn N W)
        ≤ (∫⁻ p, (if 0 < ζ p then ENNReal.ofReal (ψ (fun l => solAt I p.2 p.1.1 0 (ι l))) else 0) ∂(PP fIn N W))
          + ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then
              ENNReal.ofReal (max (genK I.σ ψ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))
                (intForce I N (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l))) + φ (fun l => solAt I p.2 p.1.1 u.toNNReal (ι l)) / 2) 0)
              else 0) ∂(PP fIn N W)
            + ENNReal.ofReal |∫ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then fluxTerm I N ι ψ (solAt I p.2 p.1.1 u.toNNReal) else 0) ∂(PP fIn N W)|)

/-- **The good stop for the comparison** (the properties of `stop_in_original_variables` transported to `Sp N`,
plus the properties the comparison needs). The field `dynkin` holds for every horizon `T' ≤ T`. -/
structure IsGoodStop (I : Interaction) (T : ℝ≥0) (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (c : StopConsts) (ζ : Sp N → ℝ≥0∞) : Prop where
  meas : Measurable ζ
  stop : IsStopTime ζ
  symm : ∀ (σ : Equiv.Perm (Fin N)) (p : Sp N), ζ (permSp σ p) = ζ p
  adapted : ∀ t : ℝ≥0, Measurable[filt t] (fun p : Sp N => solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ p)).toNNReal)
  le_life : ∀ p : Sp N, ζ p ≤ lifetime I p.2 p.1.1
  lt_life : ∀ p : Sp N, ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime I p.2 p.1.1
  prob : PP fIn N W {p | ζ p ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (c.C * failureRate I N)
  good : ∀ (p : Sp N) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I p.2 p.1.1), (t : ℝ≥0∞) < ζ p →
    Good I.ε I.geom N c.M c.A 0 (solOf I h t)
  dual : DualBound I N fIn W T c ζ
  flux : FluxBound I N fIn W T c ζ
  dynkin : ∀ T' : ℝ≥0, T' ≤ T → DynkinPair I N fIn W T' ζ

/-- The properties of `IsGoodStop` are inherited by smaller `T`. -/
theorem IsGoodStop.mono {I : Interaction} {T T' : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {c : StopConsts} {ζ : Sp N → ℝ≥0∞} (h : IsGoodStop I T N fIn W c ζ) (hT : T' ≤ T) :
    IsGoodStop I T' N fIn W c ζ where
  meas := h.meas
  stop := h.stop
  symm := h.symm
  adapted := h.adapted
  le_life := h.le_life
  lt_life := h.lt_life
  prob := le_trans (measure_mono fun p hp => show ζ p ≤ (T : ℝ≥0∞) from
    le_trans hp (ENNReal.coe_le_coe.mpr hT)) h.prob
  good := h.good
  dual := fun k hk ι hι t ht => h.dual k hk ι hι t (ht.trans hT)
  flux := fun ι hι t ht ψ K hψ hψper => h.flux ι hι t (ht.trans hT) ψ K hψ hψper
  dynkin := fun S hS => h.dynkin S (hS.trans hT)

/-- **The bundle of the comparison**: the parameters `(I, α, M_α, Λ, T, c, C_ρ, C_ℓ)` are fixed
before everything else, and the sample `(N, f_in, f, W, ζ)` varies. -/
structure CompSetting (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ) where
  N : ℕ
  hN : 3 ≤ N
  fIn : Phase → ℝ
  f : ℝ → Measure Phase
  W : Measure C(ℝ≥0, Pos)
  ζ : Sp N → ℝ≥0∞
  hα : 0 < α
  hT : 0 < T
  hT1 : T ≤ 1
  hc : c.Ok I T
  hfIn : IsInitialDensity I.geom α Mα Λ fIn
  hW : IsWienerMeasure W
  hsol : ∃ E : ℝ → Pos → Pos, IsProbSolution I T fIn f E
  hstop : IsGoodStop I T N fIn W c ζ
  hρ : ∀ t ∈ Icc (0 : ℝ) T, PosLaw I.geom (marginalX (f t)) Cρ
  hF : OneField T (canonicalField I f) (fun t => Cℓ * t ^ (-(9 / (2 * 256) : ℝ)))
  hE : ∃ ME : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖canonicalField I f t x‖ ≤ ME
  hmarg : ∀ t ∈ Icc (0 : ℝ) T, margAt I T fIn (canonicalField I f) W t = f t

/-- `f_in` is a probability density, so `initialMeasure f_in` is a probability measure. -/
instance CompSetting.instProb {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}
    (S : CompSetting I α Mα Λ T c Cρ Cℓ) : IsProbabilityMeasure (initialMeasure S.fIn) := by
  refine ⟨?_⟩
  rw [initialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact S.hfIn.2.2.2.2.1

namespace CompSetting

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}
  (S : CompSetting I α Mα Λ T c Cρ Cℓ)

/-- The original probability. -/
noncomputable def P : Measure (Sp S.N) := PP S.fIn S.N S.W

/-- The original configuration stopped at `ζ`: `Z(t ∧ ζ)`. -/
noncomputable def Z (t : ℝ≥0) (p : Sp S.N) : Config S.N :=
  solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (S.ζ p)).toNNReal

/-- `τ_i = ζ ∧ inf{t : min_{j ≠ i} r_ij(t) ≤ b}` (paper L754). -/
noncomputable def tau (i : Fin S.N) (p : Sp S.N) : ℝ≥0∞ :=
  min (S.ζ p) (⨅ (t : ℝ≥0) (_ : ∃ j, j ≠ i ∧ rd I.geom (S.Z t p i).1 (S.Z t p j).1 ≤ bR S.N), (t : ℝ≥0∞))

open Classical in
/-- `δ_i(u) = 1_{u<τ_i} (F_i(X(u)) - E_u(X_i(u)))/√(2σ)` (paper L768). -/
noncomputable def delta : ℝ≥0 → Sp S.N → Fin S.N → Pos := fun u q j =>
  if u ≤ T ∧ (u : ℝ≥0∞) < S.tau j q then
    (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z u q) j - canonicalField I S.f (u : ℝ) (S.Z u q j).1)
  else 0

/-- `𝒜(t) = 2σ E ∫_0^t ∑_i |δ_i|² ds` (paper L770). -/
noncomputable def calA (t : ℝ≥0) : ℝ :=
  2 * I.σ * driftEnergy (margin S.fIn S.N) S.W t S.delta

/-- The integrand `E ∑_i |δ_i(t)|²`. -/
noncomputable def drift2 (t : ℝ≥0) : ℝ := ∫ p, ∑ i, ‖S.delta t p i‖ ^ 2 ∂S.P

/-- The comparison paths `Z̃_i` (paper L755), at the time `s ∈ [0,T]`. -/
noncomputable def compMap (s : Set.Icc (0 : ℝ) (T : ℝ)) (p : Sp S.N) (i : Fin S.N) : Phase :=
  compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i s

open Classical in
/-- `I = {i : t < τ_i}` for `t < ζ`, `I = ∅` for `t ≥ ζ` (paper L795). -/
noncomputable def Iact (t : ℝ≥0) (p : Sp S.N) : Finset (Fin S.N) :=
  if (t : ℝ≥0∞) < S.ζ p then Finset.univ.filter (fun i => (t : ℝ≥0∞) < S.tau i p) else ∅

open Classical in
/-- `m(t) = N - |I|` for `t < ζ`, `m = 0` for `t ≥ ζ`. -/
noncomputable def mAct (t : ℝ≥0) (p : Sp S.N) : ℕ :=
  if (t : ℝ≥0∞) < S.ζ p then S.N - (S.Iact t p).card else 0

/-- The wrapped position law at time `t`. -/
noncomputable def rho (t : ℝ≥0) : Measure Pos := marginalX (S.f t)

end CompSetting

end VPFPChaos.Endgame
