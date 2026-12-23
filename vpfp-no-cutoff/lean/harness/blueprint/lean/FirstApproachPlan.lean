module

public import VPFPChaos.Stops.HierStopped
public import VPFPChaos.Stops.HitSign
public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.Angular
public import VPFPChaos.Setting.Oddness

/-! # Decomposition of `first_approach_pair` -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

/-! ## Definitions -/

/-- The conclusion of `AngularStatement` for `ε = -1`, `a = 2c/N`, `r₀ = 1/8`. -/
structure IsAngular (I : Interaction) (N : ℕ) (M l0 C : ℝ) (Φ : Pos → Pos → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => Φ q.1 q.2) {q | q.1 ≠ 0}
  range : ∀ z u, 0 ≤ Φ z u ∧ Φ z u ≤ 1
  supp : ∀ z u, 1 / 8 < ‖z‖ → Φ z u = 0
  star : ∀ lam ∈ Set.Icc (l0 / 2) l0,
    starInt N (2 * I.c / N) lam Φ ≤ ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
    starInt N (2 * I.c / N) lam (fun z u => max (pairOp (-1) (2 * I.c / N) I.σ Φ z u) 0) ≤
      ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
    starInt N (2 * I.c / N) lam (fun z u => ‖gradient (fun u' => Φ z u') u‖) ≤
      ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ))
  lower : ∀ z u, ‖z‖ = rStar N → inner ℝ z u ≤ 0 → ‖u‖ ≤ 2 * M * Real.sqrt (logN N) →
    Real.exp (-4 * M ^ 2) / 2 ≤ Φ z u

/-- Bound of the relative velocity beyond which the test function is cut: `2M√L + 1`. -/
noncomputable def velU (N : ℕ) (M : ℝ) : ℝ := 2 * M * Real.sqrt (Lg N) + 1

/-- The cut test function: `Φ` times a smooth function of `|z|²` (`0` for `|z| ≤ r_*/2`, `1` for `|z| ≥ r_*`) and a
smooth function of `|u|²` (`1` for `|u| ≤ U`, `0` for `|u|² ≥ 2U²`). The angular lemma does not bound the derivatives of `Φ` for
large `u`; the cut in `u` is invisible since `|u| < 2M√L` before the exit. -/
noncomputable def phiCut (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) (z u : Pos) : ℝ :=
  Real.smoothTransition ((4 * ‖z‖ ^ 2 / rStar N ^ 2 - 1) / 3) *
    (1 - Real.smoothTransition (‖u‖ ^ 2 / velU N M ^ 2 - 1)) * Φ z u

/-- Sum over the periods of a function of the relative variables (one term on `ℝ³`). -/
noncomputable def perSum {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (G : Geometry) (h : Phase → β) (q : Phase) : β :=
  ∑' n : G.periods, h (q.1 - (n : Pos), q.2)

/-- The relative variables of a pair. -/
def relOf (w : Fin 2 → Phase) : Phase := ((w 0).1 - (w 1).1, (w 0).2 - (w 1).2)

/-- The test function on pairs. -/
noncomputable def psiPair (I : Interaction) (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) (w : Fin 2 → Phase) : ℝ :=
  perSum I.geom (fun q : Phase => phiCut N M Φ q.1 q.2) (relOf w)

/-- The region of the relative variables visited before the exit (an open set, on which `phiCut = Φ`). -/
def relS (N : ℕ) (M : ℝ) : Set Phase := {q | rStar N < ‖q.1‖ ∧ ‖q.2‖ < velU N M}

/-- Majorants: the value, `(𝒟Φ)₊` and `|∇_uΦ|`, restricted to `relS`. -/
noncomputable def valMaj (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal (phiCut N M Φ q.1 q.2)
/-- See `valMaj`. -/
noncomputable def opMaj (I : Interaction) (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ (phiCut N M Φ) q.1 q.2)
/-- See `valMaj`. -/
noncomputable def gradMaj (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal ‖gradient (fun u' => phiCut N M Φ q.1 u') q.2‖

variable {I : Interaction}

/-! ## A. The cut test function (file `Stops/FirstTest.lean`) -/

theorem phiCut_contDiff {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => phiCut N M Φ q.1 q.2) := by sorry

theorem phiCut_compact {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    HasCompactSupport (fun q : Phase => phiCut N M Φ q.1 q.2) := by sorry

theorem phiCut_supp {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (z u : Pos) (hz : 1 / 8 < ‖z‖) :
    phiCut N M Φ z u = 0 := by sorry

theorem phiCut_nonneg {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (z u : Pos) :
    0 ≤ phiCut N M Φ z u := by sorry

theorem phiCut_eq {N : ℕ} (hN : 3 ≤ N) {M : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} {z u : Pos} (hz : rStar N ≤ ‖z‖)
    (hu : ‖u‖ ≤ velU N M) : phiCut N M Φ z u = Φ z u := by sorry

/-- Two periods are at distance `≥ 1`: a function supported in `|z| ≤ 1/8` has at most one nonzero term. -/
theorem perSum_eq {β : Type*} [AddCommMonoid β] [TopologicalSpace β] [T2Space β] (G : Geometry) {h : Phase → β}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) {n : Pos} (hn : n ∈ G.periods) {z u : Pos} (hz : ‖z - n‖ < 1 / 2) :
    perSum G h (z, u) = h (z - n, u) := by sorry

theorem perSum_eq_zero {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (G : Geometry) {h : Phase → β}
    (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) {z u : Pos} (hz : 1 / 8 < Metric.infDist z G.periods) :
    perSum G h (z, u) = 0 := by sorry

/-- The periodic sum of a smooth compactly supported function is smooth (locally one term). -/
theorem perSum_contDiff (G : Geometry) {h : Phase → ℝ} (hs : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0)
    (hc : ContDiff ℝ (⊤ : ℕ∞) h) : ContDiff ℝ (⊤ : ℕ∞) (perSum G h) := by sorry

/-- The derivatives are bounded: they are those of a compactly supported function at `(z - n, u)`. -/
theorem psiPair_C3b {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    ∃ K : ℝ, IsC3b (psiPair I N M Φ) K := by sorry

theorem psiPair_nonneg {N : ℕ} {M l0 C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase) :
    0 ≤ psiPair I N M Φ w := by sorry

/-! ## B. The hit (file `Stops/FirstHit.lean`) -/

/-- Relabelling of an exit mass. Proof: as `E_relabel`, with the time `t` replaced by the time `ζ_1 ∧ T` (which is itself invariant, `zeta1_permShift`). -/
theorem exitMass_relabel (D : ExitData I) {k : ℕ} (hk : 0 < k) (hkN : k ≤ D.N) (ι : Fin k → Fin D.N)
    (hι : Function.Injective ι) {F : (Fin k → Phase) → Prop} (hF : MeasurableSet {w | F w}) (hinv : ∀ a w, F (translate a w) ↔ F w) :
    D.exitMass (fun _ z => F (fun l => z (ι l))) = D.exitMass (fun _ z => F (fun l => z (Fin.castLE hkN l))) := by sorry

/-- Lower bound at a hit: `hit_sign`, `phiCut_eq`, `perSum_eq`, `IsAngular.lower`; for `ζ_1 ≤ T`: `Zk … T = Zr ζ_1` and `Aint T = Aint ζ_1`. -/
theorem hit_lower (hε : I.ε = -1) : ∃ N0 : ℕ, ∀ (D : ExitData I) (h2 : 2 ≤ D.N), N0 ≤ D.N → ∀ (C : ℝ) (Φ : Pos → Pos → ℝ),
    IsAngular I D.N D.M D.l0 C Φ →
    ENNReal.ofReal (Real.exp (-4 * D.M ^ 2) / 2) * D.exitMass (fun _ z =>
        rd I.geom (z (Fin.castLE h2 0)).1 (z (Fin.castLE h2 1)).1 ≤ rStarE D.N I.ε) ≤
      ENNReal.ofReal (∫ p in {p | 0 < D.z1 p}, Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        psiPair I D.N D.M Φ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P) := by sorry

/-- Before the exit the relative velocity is `< 2M√L`. Proof: as `mu_supported`, from `good_of_lt_zeta1` (second clause of `Good`; `B_0` cancels). -/
theorem mu_speed (D : ExitData I) {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) (i j : Fin k) :
    ∀ᵐ w ∂(D.mu hk t), ‖(w i).2 - (w j).2‖ < 2 * D.M * Real.sqrt (Lg D.N) := by sorry

/-! ## C. The generator (file `Stops/FirstGen.lean`) -/

/-- `K` is the Coulomb kernel up to a bounded term near the origin (`g_singular` near `0`, `K_region_bound` elsewhere; exact on `ℝ³`). -/
theorem K_near_regular (I : Interaction) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 →
    ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK := by sorry

/-- The two-particle generator on a function of the relative variables. -/
theorem genK_rel {F : Phase → ℝ} (hF : ContDiff ℝ 2 F) (σ : ℝ) (w : Fin 2 → Phase) (β : Fin 2 → Pos) :
    genK σ (fun w => F (relOf w)) w β =
      inner ℝ (relOf w).2 (gradient (fun x => F (x, (relOf w).2)) (relOf w).1)
        + inner ℝ (β 0 - β 1) (gradient (fun u => F ((relOf w).1, u)) (relOf w).2)
        + 2 * σ * Laplacian.laplacian (fun u => F ((relOf w).1, u)) (relOf w).2 := by sorry

/-- Pointwise bound of the generator: `intForce 0 - intForce 1 = (2/N) K(x_0 - x_1)`, `K` periodic, `K_near_regular`, `genK_rel`, `perSum_eq`. -/
theorem gen_pointwise (hε : I.ε = -1) {CK : ℝ} (hCK : ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 → ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK)
    (hCK0 : 0 ≤ CK) {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase)
    (hr : rStar N < rd I.geom (w 0).1 (w 1).1) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) :
    ENNReal.ofReal (genK I.σ (psiPair I N M Φ) w (intForce I N w)) ≤
      perSum I.geom (opMaj I N M Φ) (relOf w) + ENNReal.ofReal (2 * CK) * perSum I.geom (gradMaj N M Φ) (relOf w) := by sorry

/-- The velocity gradients of the test function, on the visited region. -/
theorem grad_pointwise {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) (w : Fin 2 → Phase)
    (hr : rStar N < rd I.geom (w 0).1 (w 1).1) (hu : ‖(w 0).2 - (w 1).2‖ < velU N M) (i : Fin 2) :
    ENNReal.ofReal ‖gradient (fun v => psiPair I N M Φ (Function.update w i ((w i).1, v))) (w i).2‖ ≤
      perSum I.geom (gradMaj N M Φ) (relOf w) := by sorry

/-! ## D. The dual norm (file `Stops/FirstDual.lean`) -/

theorem measurable_valMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (valMaj N M Φ) := by sorry
theorem measurable_opMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (opMaj I N M Φ) := by sorry
theorem measurable_gradMaj {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    Measurable (gradMaj N M Φ) := by sorry

/-- Admissible majorants: measurable, supported in `r_* < |z| ≤ 1/8`, with the bound of the angular lemma. -/
structure IsMaj (I : Interaction) (N : ℕ) (l0 B : ℝ) (h : Phase → ℝ≥0∞) : Prop where
  meas : Measurable h
  supp : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0
  low : ∀ z u, ‖z‖ ≤ rStar N → h (z, u) = 0
  bound : ∀ lam ∈ Set.Icc (l0 / 2) l0, ∫⁻ q : Phase, h q ^ (256 / 255 : ℝ) *
    ENNReal.ofReal (Real.exp ((lam * (2 * I.c / N) / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255)) ≤ ENNReal.ofReal (B ^ (256 / 255 : ℝ))

/-- On the open set `relS` one has `phiCut = Φ` and the same derivatives; then `starInt` monotone. -/
theorem isMaj_all {N : ℕ} (hN : 3 ≤ N) {M l0 C : ℝ} (hM : 1 ≤ M) {Φ : Pos → Pos → ℝ} (h : IsAngular I N M l0 C Φ) :
    IsMaj I N l0 (C * dStar N ^ 2) (valMaj N M Φ) ∧ IsMaj I N l0 (C * dStar N ^ 2) (opMaj I N M Φ) ∧
      IsMaj I N l0 (C * dStar N ^ 2) (gradMaj N M Φ) := by sorry

/-- **The dual integral of a function of the relative variables.** On `𝒜_2`: `-g ≤ c/|z-n| + C_g` (`g_lower_attr`),
`|v_0|²+|v_1|² = 2|v_1+u/2|² + |u|²/2`; integrate in `v_1` (translation), in `x_1` with the weight `ω`, and sum over the periods (`lattice_weight_sum_le`). -/
theorem pair_dual_integral (hε : I.ε = -1) (l0 : ℝ) (hl0 : 0 < l0) : ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ (D : ExitData I), D.l0 = l0 →
    ∀ t : ℝ≥0, t ≤ D.T → ∀ h : Phase → ℝ≥0∞, Measurable h → (∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0) →
      ∫⁻ w in Aset I.ε I.geom D.N D.A 2, perSum I.geom h (relOf w) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I D.N (k := 2) (by norm_num) D.l0 D.κ t w) ^ (-(1 / 255 : ℝ)) ≤
        Cd * ∫⁻ q : Phase, h q ^ (256 / 255 : ℝ) * ENNReal.ofReal (Real.exp
          ((lam D.l0 D.κ t * (2 * I.c / D.N) / ‖q.1‖ - lam D.l0 D.κ t * ‖q.2‖ ^ 2 / 2) / 255)) := by sorry

/-- `λ(t) ∈ [λ_0/2, λ_0]` for `t ≤ T` (inside the proof of `dual_free_bound`). -/
theorem lam_mem (D : ExitData I) {t : ℝ≥0} (ht : t ≤ D.T) : lam D.l0 D.κ t ∈ Set.Icc (D.l0 / 2) D.l0 := by sorry

/-- Integral of a majorant against `μ^{(2)}_t`: `dual_estimate` (the measure is carried by `𝒜_2`: apply it to `h·1_{𝒜_2}`), `hY`, `pair_dual_integral`. -/
theorem pair_mu_bound (hε : I.ε = -1) (l0 C0 : ℝ) (hl0 : 0 < l0) : ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ (D : ExitData I) (h2 : 2 ≤ D.N), D.l0 = l0 → D.C0 = C0 →
    ∀ t : ℝ≥0, t ≤ D.T → ∀ (B : ℝ) (h : Phase → ℝ≥0∞), 0 ≤ B → IsMaj I D.N l0 B h →
      ∫⁻ w, perSum I.geom h (relOf w) ∂(D.mu h2 t) ≤ ENNReal.ofReal (Cm * B) := by sorry

/-- The same against the flux (`hJ` with `k = 2`; Hölder with exponents `256`, `256/255` and `w = w^{1/256} w^{-1/256}`). -/
theorem pair_flux_bound (hε : I.ε = -1) (l0 C0 CA : ℝ) (hl0 : 0 < l0) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (D : ExitData I) (h3 : 3 ≤ D.N), D.l0 = l0 → D.C0 = C0 →
    D.CA = CA → ∀ t : ℝ≥0, t ≤ D.T → ∀ (B : ℝ) (h : Phase → ℝ≥0∞), 0 ≤ B → IsMaj I D.N l0 B h → ∀ i : Fin 2,
      ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ * perSum I.geom h (relOf w) ≤ ENNReal.ofReal (Cf * B) := by sorry

/-! ## E. The three terms (file `Stops/FirstTerms.lean`) -/

theorem init_term (D : ExitData I) (hε : I.ε = -1) (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) :
    ENNReal.ofReal (∫ w, psiPair I D.N D.M Φ w ∂(D.mu h2 0)) ≤ ∫⁻ w, perSum I.geom (valMaj D.N D.M Φ) (relOf w) ∂(D.mu h2 0) := by sorry

theorem gen_term (D : ExitData I) (hε : I.ε = -1) {CK : ℝ} (hCK : ∀ x : Pos, 0 < ‖x‖ → ‖x‖ ≤ 1 / 8 → ‖I.K x - (I.ε * I.c / ‖x‖ ^ 3) • x‖ ≤ CK)
    (hCK0 : 0 ≤ CK) (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) {t : ℝ≥0} (ht : t ≤ D.T) :
    ENNReal.ofReal (∫ w, (genK I.σ (psiPair I D.N D.M Φ) w (intForce I D.N w) - Wk I.geom D.N 2 D.Cs w * psiPair I D.N D.M Φ w) ∂(D.mu h2 t)) ≤
      ∫⁻ w, perSum I.geom (opMaj I D.N D.M Φ) (relOf w) ∂(D.mu h2 t) +
        ENNReal.ofReal (2 * CK) * ∫⁻ w, perSum I.geom (gradMaj D.N D.M Φ) (relOf w) ∂(D.mu h2 t) := by sorry

/-- Fubini: `μ^{(3)}_t = g_3 dz` (`muK_density`), `K` is bounded on `r > r_*`, so
`((N-2)/N) ∫ ⟨K(x_i - y), ∇_{v_i}ψ⟩ dμ^{(3)} = ∫ ⟨J_i, ∇_{v_i}ψ⟩ dz`, and `J_i = 0` a.e. off `𝒜_2 ∩ {|u| < 2M√L}`. -/
theorem flux_term (D : ExitData I) (hε : I.ε = -1) (h3 : 3 ≤ D.N) {C : ℝ} {Φ : Pos → Pos → ℝ} (h : IsAngular I D.N D.M D.l0 C Φ) {t : ℝ≥0} (ht : t ≤ D.T) :
    ENNReal.ofReal ((((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
        inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
          (gradient (fun v => psiPair I D.N D.M Φ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
            ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2) ∂(D.mu h3 t)) ≤
      ∑ i : Fin 2, ∫⁻ w in Aset I.ε I.geom D.N D.A 2, ‖Jflux I D.N 2 i (D.mu h3 t) w‖ₑ * perSum I.geom (gradMaj D.N D.M Φ) (relOf w) := by sorry

/-! ## F. Assembly (file `Stops/FirstApproach.lean`): proved -/

/-- A pointwise upper bound of the integrand bounds the interval integral, also without integrability. -/
theorem integral_le_of_le {f : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (h : ∀ u ∈ Set.Icc 0 T, f u ≤ B) :
    ∫ u in (0 : ℝ)..T, f u ≤ T * B := by
  by_cases hf : IntervalIntegrable f volume 0 T
  · have := intervalIntegral.integral_mono_on hT hf intervalIntegrable_const h
    simpa using this
  · rw [intervalIntegral.integral_undef hf]; positivity

theorem first_approach_pair (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → ∀ ι : Fin 2 → Fin D.N, Function.Injective ι →
        D.exitMass (fun _ z => rd I.geom (z (ι 0)).1 (z (ι 1)).1 ≤ rStarE D.N I.ε) ≤
          ENNReal.ofReal (C * Real.exp (4 * M ^ 2) * dStar D.N ^ 2) := by
  by_cases hl : 0 < l0 ∧ 2 * I.c * l0 ≤ 1
  swap
  · exact ⟨0, fun M _ => ⟨0, fun D h _ _ _ _ _ => absurd ⟨h ▸ D.hl0, h ▸ D.h2c⟩ hl⟩⟩
  obtain ⟨C, hC, hA⟩ := hang (-1) (Or.inr rfl) I.c I.σ l0 (1 / 8) I.c_pos I.σ_pos hl.1 hl.2 (by norm_num) (by norm_num)
  obtain ⟨CK, hCK0, hCK⟩ := K_near_regular I
  obtain ⟨Cm, hCm, hm⟩ := pair_mu_bound (I := I) hε l0 C0 hl.1
  obtain ⟨Cf, hCf, hf⟩ := pair_flux_bound (I := I) hε l0 C0 CA hl.1
  obtain ⟨Nh, hh⟩ := hit_lower (I := I) hε
  set K1 : ℝ := Cm + 2 * CK * Cm + 2 * Cf with hK1
  have hK1p : 0 ≤ K1 := by positivity
  refine ⟨2 * ((Cm + T0 * K1) * C), fun M hM => ?_⟩
  obtain ⟨Na, hNa, hA'⟩ := hA M hM
  refine ⟨max Na Nh, fun D h1 h2C h3C h4 h5 hN ι hι => ?_⟩
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := hA' D.N ((le_max_left _ _).trans hN)
  have hang' : IsAngular I D.N D.M D.l0 C Φ := by rw [h1, h4]; exact ⟨a1, a2, a3, a4, a5⟩
  have h3 : 3 ≤ D.N := hNa.trans ((le_max_left _ _).trans hN)
  have h2 : 2 ≤ D.N := by omega
  obtain ⟨m1, m2, m3⟩ := isMaj_all h3 D.hM hang'
  rw [h1] at m1 m2 m3
  set B : ℝ := C * dStar D.N ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨K, hK⟩ := psiPair_C3b (I := I) h3 D.hM hang'
  have hS := hier_stopped_ineq D h2 h3 hK (psiPair_nonneg hang')
  -- the three terms
  have e1 : ∫ w, psiPair I D.N D.M Φ w ∂(D.mu h2 0) ≤ Cm * B := by
    have := (init_term D hε h2 h3 hang').trans (hm D h2 h1 h2C 0 zero_le B _ hB0 m1)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (D.T : ℝ), u.toNNReal ≤ D.T := fun u hu => by
    rw [← Real.toNNReal_coe (r := D.T)]; exact Real.toNNReal_le_toNNReal hu.2
  have e2 := integral_le_of_le (f := fun u : ℝ => ((∫ z, (genK I.σ (psiPair I D.N D.M Φ) z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * psiPair I D.N D.M Φ z)
            ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => psiPair I D.N D.M Φ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal))) (T := D.T) (B := K1 * B) D.T.coe_nonneg (by positivity) (fun u hu => by
    have ht := hle u hu
    have g1 := (gen_term D hε hCK hCK0 h2 h3 hang' ht).trans
      (add_le_add (hm D h2 h1 h2C _ ht B _ hB0 m2) (mul_le_mul_right (hm D h2 h1 h2C _ ht B _ hB0 m3) _))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at g1
    have g2 := (flux_term D hε h3 hang' ht).trans (Finset.sum_le_sum fun i _ => hf D h3 h1 h2C h3C _ ht B _ hB0 m3 i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, ENNReal.ofReal_le_ofReal_iff (by positivity), nsmul_eq_mul] at g2
    have : K1 * B = (Cm * B + 2 * CK * (Cm * B)) + ((2 : ℕ) : ℝ) * (Cf * B) := by rw [hK1]; push_cast; ring
    rw [this]
    exact add_le_add g1 g2)
  have hT0 : (D.T : ℝ) ≤ T0 := NNReal.coe_le_coe.2 h5
  have hS' := hS.trans (add_le_add e1 e2)
  have hS2 : Cm * B + D.T * (K1 * B) ≤ (Cm + T0 * K1) * B := by
    have : (D.T : ℝ) * (K1 * B) ≤ T0 * (K1 * B) := mul_le_mul_of_nonneg_right hT0 (by positivity)
    nlinarith
  -- relabel and conclude
  have hr := exitMass_relabel D (k := 2) (by norm_num) h2 ι hι (F := fun w => rd I.geom (w 0).1 (w 1).1 ≤ rStarE D.N I.ε)
    (measurableSet_le (measurable_rd_coord I.geom 0 1) measurable_const) (fun a w => by simp only [translate, rd_add_common])
  rw [hr]
  have hlow := (hh D h2 ((le_max_right _ _).trans hN) C Φ hang').trans (ENNReal.ofReal_le_ofReal (hS'.trans hS2))
  set X := D.exitMass (fun _ z => rd I.geom (z (Fin.castLE h2 0)).1 (z (Fin.castLE h2 1)).1 ≤ rStarE D.N I.ε) with hX
  set e : ℝ := Real.exp (-4 * D.M ^ 2) / 2 with he
  have hep : 0 < e := by positivity
  calc X = ENNReal.ofReal e⁻¹ * (ENNReal.ofReal e * X) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hep.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal e⁻¹ * ENNReal.ofReal ((Cm + T0 * K1) * B) := mul_le_mul_right hlow _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : e⁻¹ = 2 * Real.exp (4 * M ^ 2) := by
          rw [he, h4, inv_div, show -4 * M ^ 2 = -(4 * M ^ 2) by ring, Real.exp_neg]; field_simp
        rw [this, hB]; ring

/-- **`R`-exit, attraction** (eq:survive): union over the pairs. -/
theorem exit_R_attractive (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤
        ENNReal.ofReal (C * Real.exp (4 * M ^ 2) / Lg D.N) := by sorry

end VPFPChaos.Stops
