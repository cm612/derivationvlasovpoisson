module

public import CoulombCutoff.Long.S4Pair.ADiff
public import CoulombCutoff.Long.S4Pair.R
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Infra.Flow.Group

/-!
# Proposition 5 of rev3: the functions `Q`, `R` and the reduction to large `N` (node B.2.1)

Auxiliary definitions and elementary facts for the assembly `log_correction_of_pieces` of
Proposition 5 (`prop:log`, rev3 L668-681; node B.2.1) in `Long/S4Pair/Assembly.lean`.  This module
realises no numbered statement of the paper; it fixes the explicit `Q` and `R` of the route
described in the module docstring of `Assembly.lean` (rev3 L1509-1517: "all derivatives above can
be taken almost everywhere", "`|𝔇_N P| + R` bounded by a power of `N`").

* `flowDerivCap Kε P M t Z`: the derivative of `P` at `(t, Z)` in the direction
  `(1, particleField Kε Z)` where `P` is (jointly) differentiable and this derivative has absolute
  value `≤ M`, and `0` elsewhere (the `Q` of Proposition 5).
* `shiftPath Ψ tl t Z`: the path `s ↦ tl(s, Ψ_{s-t} Z)` of the new variables `Z̃` through `(t, Z)`
  for a particle flow `Ψ` (the flow exists and is unique, I1).
* `PairEnv.ExtraDiff`, `PairEnv.CutoffNear`, `PairEnv.regSet`: the regular points `(t, Z)`, at which
  the fixed-time identity of §4 is available: `t ∈ (0, T)`, `P = Pfull` differentiable at `(t, Z)`
  with directional derivative of size `≤ M₀`, the path differentiable at `t`, and, if the cutoff of
  `eq:inverse` is identically one near `t` along the trajectory, the primitives `P^m, P^τ`, the
  weights and `d_{ik}` differentiable at the new variables.  Along almost every trajectory almost
  every time is regular (Rademacher, volume preservation).
* `PairEnv.RlongAt`, `PairEnv.logR`: `R = min(Rlong, M)` at regular points, with `e_i = eVelPath`
  along `shiftPath`, and `R = M` elsewhere (`M` a power of `N` dominating `|𝓡| + M₀`).
* `LogCorrectionEventually`: Proposition 5 with the existence of `P, Q, R` required only for
  `N ≥ N₁`; `log_correction_of_eventually` removes `N₁` (for `2 ≤ N < N₁` take `P = Q = R = 0`).

Differs from the paper: the paper's `R` is `Rlong` at the differentiability points of the path; the
cap `min(·, M)` and the value `M` at the non-regular points (a null set of times along almost every
trajectory) make `|Q| + R ≤ N^k` hold everywhere and the fixed-time inequality trivial there.

Main declarations: `flowDerivCap`, `shiftPath`, `PairEnv.regSet`, `PairEnv.logR`,
`LogCorrectionEventually`, `log_correction_of_eventually`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### The functions `Q` and `R` -/

open Classical in
/-- `Q` of Proposition 5 (rev3 L668-681; B.2.1): the derivative of `P` at `(t, Z)` in the
direction `(1, particleField Kε Z)` (the derivative along the particle flow) where `P` is jointly
differentiable at `(t, Z)` and this derivative has absolute value `≤ M`, and `0` elsewhere. -/
noncomputable def flowDerivCap {N : ℕ} (Kε : Pos → Pos) (P : ℝ → Config N → ℝ) (M t : ℝ)
    (Z : Config N) : ℝ :=
  if DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z) ∧
      |fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z) (1, particleField Kε Z)| ≤ M then
    fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z) (1, particleField Kε Z)
  else 0

/-- The path `s ↦ tl(s, Ψ_{s-t} Z)` of the new variables through `(t, Z)` (rev3 L1086, L1513:
`e_i` is taken along this path), for a particle flow `Ψ`. -/
def shiftPath {N : ℕ} (Ψ tl : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) : ℝ → Config N :=
  fun s => tl s (Ψ (s - t) Z)

namespace PairEnv

variable (e : PairEnv)

/-- Differentiability at the new variables `(t, Z̃)` of the objects of the fixed-time identity of
§4 (rev3 L1313-1318, L1093-1101): the primitives `P^m, P^τ` of each pair (jointly in `(t, Z̃)`),
the weights `w_i`, and `d_{ik}` (jointly in `(t, z_i, z_k)`). -/
def ExtraDiff (N : ℕ) (t : ℝ) (Zn : Config N) : Prop :=
  (∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ i j : Fin N, i ≠ j →
    DifferentiableAt ℝ (fun q : ℝ × Config N => e.primP N l q.1 (q.2 i) (q.2 j)) (t, Zn)) ∧
  (∀ i : Fin N, DifferentiableAt ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn)) ∧
  (∀ i k : Fin N, i ≠ k →
    DifferentiableAt ℝ (fun p : ℝ × Phase × Phase => e.dik N p.1 p.2.1 p.2.2) (t, Zn i, Zn k))

/-- The cutoff factor of `eq:inverse` (B.3.7) is identically one near `t` along the trajectory
`s ↦ Ψ_{s-t} Z` (so that `ṽ = v + d(Z̃)` near `t` and `eq:res` holds, B.4.1). -/
def CutoffNear (Cb cc : ℝ) (N : ℕ) (Ψ : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) :
    Prop :=
  ∀ᶠ s in 𝓝 t,
    shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s (Ψ (s - t) Z) = 1

/-- The regular points `(t, Z)` of Proposition 5 (see the module docstring): `t ∈ (0, T)`,
`P = Pfull N tl` differentiable at `(t, Z)` with derivative along the particle field of size
`≤ M₀`, `shiftPath Ψ tl t Z` differentiable at `t`, and `ExtraDiff` at `(t, tl t Z)` whenever
`CutoffNear` holds. -/
def regSet (Cb cc : ℝ) (N : ℕ) (T M₀ : ℝ) (tl Ψ : ℝ → Config N → Config N) :
    Set (ℝ × Config N) :=
  {q | q.1 ∈ Ioo 0 T ∧
    DifferentiableAt ℝ (fun q' : ℝ × Config N => e.Pfull N tl q'.1 q'.2) q ∧
    |fderiv ℝ (fun q' : ℝ × Config N => e.Pfull N tl q'.1 q'.2) q (1, particleField e.Kε q.2)| ≤
      M₀ ∧
    DifferentiableAt ℝ (shiftPath Ψ tl q.1 q.2) q.1 ∧
    (e.CutoffNear Cb cc N Ψ q.1 q.2 → e.ExtraDiff N q.1 (tl q.1 q.2))}

/-- `Rlong` (`eq:R`) at `(t, Z)`: new variables `tl t Z`, `e_i = eVelPath` along `shiftPath`, the
omitted set `𝒢fun t (tl t Z)`. -/
noncomputable def RlongAt (Cb : ℝ) (N : ℕ) (tl Ψ : ℝ → Config N → Config N)
    (𝒢fun : ℝ → Config N → Finset (Fin N)) (t : ℝ) (Z : Config N) : ℝ :=
  e.Rlong Cb N t (tl t Z) (fun i => e.eVelPath (shiftPath Ψ tl t Z) t i) (𝒢fun t (tl t Z))

open Classical in
/-- `R` of Proposition 5 (rev3 `eq:R`, L1256-1266, L1509-1517; B.2.1): `min(Rlong, M)` at the
regular points, `M` elsewhere. -/
noncomputable def logR (Cb cc : ℝ) (N : ℕ) (T M₀ M : ℝ) (tl Ψ : ℝ → Config N → Config N)
    (𝒢fun : ℝ → Config N → Finset (Fin N)) (t : ℝ) (Z : Config N) : ℝ :=
  if (t, Z) ∈ e.regSet Cb cc N T M₀ tl Ψ then min (e.RlongAt Cb N tl Ψ 𝒢fun t Z) M else M

end PairEnv

/-! ### Elementary properties of `Q` and `R` -/

/-- `|Q| ≤ M` for `M ≥ 0`. -/
theorem abs_flowDerivCap_le {N : ℕ} (Kε : Pos → Pos) (P : ℝ → Config N → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (t : ℝ) (Z : Config N) : |flowDerivCap Kε P M t Z| ≤ M := by
  unfold flowDerivCap
  split_ifs with h
  · exact h.2
  · simpa using hM

/-- `Q` is jointly measurable (the differentiability set and `fderiv` are Borel measurable for any
function, `measurableSet_of_differentiableAt`, `measurable_fderiv`). -/
theorem measurable_flowDerivCap {N : ℕ} {Kε : Pos → Pos} (hK : Continuous (particleField Kε :
    Config N → Config N)) (P : ℝ → Config N → ℝ) (M : ℝ) :
    Measurable (Function.uncurry (flowDerivCap Kε P M)) := by
  set F : ℝ × Config N → ℝ := fun q => P q.1 q.2 with hF
  have hD : MeasurableSet {q : ℝ × Config N | DifferentiableAt ℝ F q} :=
    measurableSet_of_differentiableAt ℝ F
  have hv : Measurable fun q : ℝ × Config N => ((1 : ℝ), particleField Kε q.2) :=
    measurable_const.prodMk (hK.measurable.comp measurable_snd)
  have hd : Measurable fun q : ℝ × Config N => fderiv ℝ F q (1, particleField Kε q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × Config N) (F := ℝ)).continuous.measurable.comp
      ((measurable_fderiv ℝ F).prodMk hv)
  have hS : MeasurableSet {q : ℝ × Config N | DifferentiableAt ℝ F q ∧
      |fderiv ℝ F q (1, particleField Kε q.2)| ≤ M} :=
    hD.inter (measurableSet_le hd.abs measurable_const)
  classical
  have : Function.uncurry (flowDerivCap Kε P M) = fun q =>
      if q ∈ {q : ℝ × Config N | DifferentiableAt ℝ F q ∧
        |fderiv ℝ F q (1, particleField Kε q.2)| ≤ M} then
        fderiv ℝ F q (1, particleField Kε q.2) else 0 := by
    funext q
    simp only [Function.uncurry, flowDerivCap, hF, Set.mem_ofPred_eq]
  rw [this]
  exact Measurable.ite hS hd measurable_const

namespace PairEnv

variable (e : PairEnv)

/-- `0 ≤ R` (`Rlong_nonneg`, `Cb ≥ 0`, `M ≥ 0`). -/
theorem logR_nonneg {Cb : ℝ} (hCb : 0 ≤ Cb) (cc : ℝ) (N : ℕ) (T M₀ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (tl Ψ : ℝ → Config N → Config N) (𝒢fun : ℝ → Config N → Finset (Fin N)) (t : ℝ)
    (Z : Config N) : 0 ≤ e.logR Cb cc N T M₀ M tl Ψ 𝒢fun t Z := by
  unfold logR
  split_ifs
  · exact le_min (Rlong_nonneg e hCb N t _ _ _) hM
  · exact hM

/-- `R ≤ M`. -/
theorem logR_le (Cb cc : ℝ) (N : ℕ) (T M₀ M : ℝ) (tl Ψ : ℝ → Config N → Config N)
    (𝒢fun : ℝ → Config N → Finset (Fin N)) (t : ℝ) (Z : Config N) :
    e.logR Cb cc N T M₀ M tl Ψ 𝒢fun t Z ≤ M := by
  unfold logR
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- At a regular point `R ≤ Rlong`. -/
theorem logR_le_RlongAt {Cb cc : ℝ} {N : ℕ} {T M₀ M : ℝ} {tl Ψ : ℝ → Config N → Config N}
    {𝒢fun : ℝ → Config N → Finset (Fin N)} {t : ℝ} {Z : Config N}
    (h : (t, Z) ∈ e.regSet Cb cc N T M₀ tl Ψ) :
    e.logR Cb cc N T M₀ M tl Ψ 𝒢fun t Z ≤ e.RlongAt Cb N tl Ψ 𝒢fun t Z := by
  unfold logR
  simp only [h, ↓reduceIte]
  exact min_le_left _ _

end PairEnv

/-! ### Reduction to large `N` -/

/-- Proposition 5 with `P, Q, R` required only for `N ≥ N₁` (and `CR ≥ 0`); otherwise as
`LogCorrectionStatement` (rev3 L668-681; B.2.1). -/
def LogCorrectionEventually : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
  ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000),
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∀ ϕ : Phase → ℝ, IsMollifier ϕ → ∀ Cg : ℝ, MollifierConstant ϕ Cg W fin →
  ∃ C c₁ k : ℝ, ∃ N₀ : ℝ → ℝ → ℝ → ℕ, ∃ cR CR : ℝ → ℝ → ℝ → ℝ, ∃ N₁ : ℕ,
    0 < c₁ ∧ (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧ (∀ B Cs D : ℝ, 0 ≤ CR B Cs D) ∧
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → N₁ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∃ P Q R : ℝ → Config N → ℝ,
        Measurable (Function.uncurry R) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, 0 ≤ R t Z ∧ |Q t Z| + R t Z ≤ (N : ℝ) ^ k) ∧
        (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s t ∧
              P t (Φ t Z₀) - P s (Φ s Z₀) = ∫ r in s..t, Q r (Φ r Z₀)) ∧
        (∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → N₀ A C₁ C₂ ≤ N →
          ∃ G : Set (ℝ × Config N), MeasurableSet G ∧
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              LogCorrectionBad ω f (referenceDensity ϕ Cg W fin φ N) Kε P Q R β κ C c₁ A C₁ C₂ t ⊆
                Prod.mk t ⁻¹' G ∧
              Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (Prod.mk t ⁻¹' G) ≤
                ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))) ∧
        (∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
            initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
                (∀ t ∈ Set.Icc (0 : ℝ) ts,
                  logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
                  ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
                CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
                  ∫ t in (0 : ℝ)..ts, R t (Φ t Z₀)} ≤
              ENNReal.ofReal (CR B Cs D * (N : ℝ) ^ (-D)))

/-- **Removing `N₁`** (B.2.1): Proposition 5 follows from its version for large `N`; for
`2 ≤ N < N₁` the functions `P = Q = R = 0` satisfy every clause (the fixed-time clause is vacuous
since the new `N₀ A C₁ C₂ ≥ N₁`, and the event of the last clause is empty since
`CR L^{-cR} p ≥ 0`). -/
theorem log_correction_of_eventually (h : LogCorrectionEventually) : LogCorrectionStatement := by
  intro ω hω T hT β hβ c hc C₀ κ hκ W n fin hfin ϕ hϕ Cg hCg
  obtain ⟨C, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, H⟩ :=
    h ω hω T hT β hβ c hc C₀ κ hκ W n fin hfin ϕ hϕ Cg hCg
  refine ⟨C, c₁, max k 0, fun A C₁ C₂ => max (N₀ A C₁ C₂) N₁, cR, CR, hc₁, hcR, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN Kε hK
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ k ≤ (N : ℝ) ^ max k 0 := Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
  by_cases hNb : N₁ ≤ N
  · obtain ⟨P, Q, R, hRm, hbd, hflow, hfix, hint⟩ := H f hf hf0 hdisp φ hφ N hN hNb Kε hK
    refine ⟨P, Q, R, hRm, fun t ht Z => ⟨(hbd t ht Z).1, (hbd t ht Z).2.trans hpow⟩, hflow,
      fun A hA C₁ C₂ hC₁ hN₀ => hfix A hA C₁ C₂ hC₁ ((le_max_left _ _).trans hN₀), hint⟩
  · push Not at hNb
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, measurable_const, ?_, ?_, ?_, ?_⟩
    · intro t _ Z
      simp only [le_refl, abs_zero, add_zero, true_and]
      positivity
    · intro Φ _
      refine Filter.Eventually.of_forall fun Z₀ s _ t _ => ⟨intervalIntegrable_const, ?_⟩
      simp
    · intro A _ C₁ C₂ _ hN₀
      exact absurd ((le_max_right _ _).trans hN₀) (not_le.mpr hNb)
    · intro B Cs D _ _ _ Φ _
      have hL : 0 < lScale N := by unfold lScale; positivity
      have hp : 0 < pLong β κ N := by unfold pLong; positivity
      have hE : {Z₀ : Config N | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (∀ t ∈ Set.Icc (0 : ℝ) ts,
            logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
            ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N <
            ∫ t in (0 : ℝ)..ts, (fun (_ : ℝ) (_ : Config N) => (0 : ℝ)) t (Φ t Z₀)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun Z₀ ⟨ts, _, _, hlt⟩ => ?_
        simp only [intervalIntegral.integral_zero] at hlt
        have : 0 ≤ CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N := by
          have := hCR B Cs D
          positivity
        linarith
      rw [hE, measure_empty]
      exact bot_le

end CoulombCutoff
