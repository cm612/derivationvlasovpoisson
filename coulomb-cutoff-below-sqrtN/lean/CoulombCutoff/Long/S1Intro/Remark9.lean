module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Infra.Fluct.FournierGuillin
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S1Intro.EntropyAux
public import CoulombCutoff.Long.S1Intro.Remark9Aux

/-!
# Remark 9 of rev3: `W₁` rate `N^{-1/6}` on path space

Realises Remark 9 of rev3 (L789-800; node B.1.15): "For independent initial data with a phase moment
of order `q > 6/5`, the expected `W₁` distance on paths with the uniform metric between the empirical
law and the law of a Vlasov characteristic is of order `N^{-1/6}`. Indeed use Fournier and Guillin
[FG, Theorem 1] at time zero, Lipschitz continuity of the map into path space and `eq:max`, with the
deterministic bound `ℰ_N ≲_T 1 + ε^{-2}` on the exception. Conversely `N` balls of radius `c N^{-1/6}` at
time zero cover at most half the mass for `c` small. A first moment suffices for convergence by the
law of large numbers."

Lean form (the Wasserstein distance and the empirical measure are `wasserstein1`, `empiricalMeasure`,
B.I7.7; the path space is `C([0,T], Phase)` with the uniform metric and Borel `σ`-algebra
(`pathMeasurableSpace`)):
* `particlePath`, `pathEmpirical`: the paths `t ↦ Z_i(t)` of the particles and their empirical law
  `N⁻¹ ∑_i δ_{Z_i(·)}`; `refPath`, `vlasovPathLaw`: the law of the Vlasov characteristic
  `t ↦ φ_{t,0}(Z)`, `Z ∼ f_in dz`;
* `remark9_upper`: `E W₁(empirical law, law of a Vlasov characteristic) ≤ C N^{-1/6}` for a datum with a
  moment of order `q > 6/5`;
* `remark9_lower`: for every datum (no moment) there is `c > 0` such that for every `N` and every
  initial configuration `c N^{-1/6} ≤ W₁(…)` (the time-zero marginal already forces it);
* `remark9_lln`: with a first moment only, `E W₁ → 0`.
"Of order" is the pair of bounds `remark9_upper`/`remark9_lower`.

Differs from the paper: the paths are continuous maps `[0,T] → Phase` with the sup-product
(max) metric on `Phase` (equivalent to the paper's, constants change); `E` is a lower integral in
`ℝ≥0∞`; the hypotheses of Theorem 1 as in `LongMainStatement` (extended range, D17), `C` chosen before
`f, N, K_ε, Φ`; `particlePath`, `refPath` have the junk value `0` off the event that the path is
continuous (it always is for a flow and for characteristics).

Main declarations: `pathMeasurableSpace`, `particlePath`, `pathEmpirical`, `refPath`,
`vlasovPathLaw`, `remark9_upper`, `remark9_lower`, `remark9_lln`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The Borel `σ`-algebra of path space `C([0,T], Phase)` (Mathlib has no instance; B.1.15). -/
noncomputable instance pathMeasurableSpace (T : ℝ) : MeasurableSpace C(Set.Icc (0 : ℝ) T, Phase) :=
  borel _

/-- The path `t ↦ Z_i(t)` of particle `i` (junk value `0` if not continuous; B.1.15). -/
noncomputable def particlePath (T : ℝ) {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N)
    (i : Fin N) : C(Set.Icc (0 : ℝ) T, Phase) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => Φ (t : ℝ) Z₀ i) then ⟨_, h⟩ else 0

/-- The empirical law `N⁻¹ ∑_i δ_{Z_i(·)}` of the particle paths on `C([0,T], Phase)` (B.1.15). -/
noncomputable def pathEmpirical (T : ℝ) {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N) :
    Measure C(Set.Icc (0 : ℝ) T, Phase) :=
  empiricalMeasure (fun i => particlePath T Φ Z₀ i)

/-- The reference path `t ↦ φ_{t,0}(z)` (junk value `0` if not continuous; B.1.15). -/
noncomputable def refPath (T : ℝ) (φ : ℝ → ℝ → Phase → Phase) (z : Phase) :
    C(Set.Icc (0 : ℝ) T, Phase) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => φ (t : ℝ) 0 z) then ⟨_, h⟩ else 0

/-- The law of a Vlasov characteristic with `f_in dz`-distributed initial point (B.1.15). -/
noncomputable def vlasovPathLaw (T : ℝ) (φ : ℝ → ℝ → Phase → Phase) (fin : Phase → ℝ) :
    Measure C(Set.Icc (0 : ℝ) T, Phase) :=
  (initialMeasure fin).map (refPath T φ)

/-- The Borel structure of path space (the `σ`-algebra is `borel`, B.1.15). -/
instance pathBorelSpace (T : ℝ) : BorelSpace C(Set.Icc (0 : ℝ) T, Phase) := ⟨rfl⟩

/-- The particle path at `t` is the flow `Φ_t(Z₀)_i` (B.1.15). -/
theorem particlePath_apply {T : ℝ} {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) (i : Fin N) (t : Set.Icc (0 : ℝ) T) :
    particlePath T Φ Z₀ i t = Φ t Z₀ i := by
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) T => Φ (t : ℝ) Z₀ i) :=
    (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_pi.1 (hΦ.deriv Z₀ s) i).continuousAt).comp continuous_subtype_val
  unfold particlePath
  rw [dif_pos hc]
  rfl

/-- The reference path at `t` is the characteristic `φ_{t,0}(z)` (B.1.15). -/
theorem refPath_apply {ω : ℝ} {f : ℝ → Phase → ℝ} {T : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (z : Phase) (t : Set.Icc (0 : ℝ) T) :
    refPath T φ z t = φ t 0 z := by
  have hc : Continuous (fun t : Set.Icc (0 : ℝ) T => φ (t : ℝ) 0 z) :=
    (continuous_iff_continuousAt.2 fun s => (hφ.deriv 0 z s).continuousAt).comp
      continuous_subtype_val
  unfold refPath
  rw [dif_pos hc]
  rfl

/-- The reference path starts at the initial point. -/
theorem refPath_zero_apply {ω : ℝ} {f : ℝ → Phase → ℝ} {T : ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (hT : 0 ≤ T) (z : Phase) :
    refPath T φ z ⟨0, le_rfl, hT⟩ = z := by
  rw [refPath_apply hφ z ⟨0, le_rfl, hT⟩]
  exact hφ.self 0 z

/-- The reference paths are `C_w`-Lipschitz in the initial point, uniformly in time. -/
theorem refPath_dist_le {ω : ℝ} {W : Phase → ℝ} {n : ℝ} {f : ℝ → Phase → ℝ} {T : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {Cw α : ℝ} (hφ : IsVlasovCharacteristic ω f φ)
    (hvb : VPBoundsLong ω W n f φ T Cw α) (hT : 0 ≤ T) (z z' : Phase) :
    dist (refPath T φ z) (refPath T φ z') ≤ Cw * dist z z' := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hCw : 0 ≤ Cw := (norm_nonneg _).trans (((hvb.flow_bounds 0 h0 0 h0).2 0).1)
  rw [ContinuousMap.dist_le (mul_nonneg hCw dist_nonneg)]
  intro t
  have ht : (t : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hd : Differentiable ℝ (fun y => φ t 0 y) :=
    ((hvb.flow_bounds t ht 0 h0).1).differentiable (by norm_num)
  have hC : ∀ y, ‖fderiv ℝ (fun y => φ t 0 y) y‖ ≤ Cw := fun y =>
    ((hvb.flow_bounds t ht 0 h0).2 y).1
  rw [refPath_apply hφ z t, refPath_apply hφ z' t, dist_eq_norm, dist_eq_norm]
  exact flow_lipschitz_of_fderiv hd hC z z'

/-- The reference-path map is measurable (it is continuous, B.1.15). -/
theorem measurable_refPath {ω : ℝ} {W : Phase → ℝ} {n : ℝ} {f : ℝ → Phase → ℝ} {T : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {Cw α : ℝ} (hφ : IsVlasovCharacteristic ω f φ)
    (hvb : VPBoundsLong ω W n f φ T Cw α) (hT : 0 ≤ T) :
    Measurable (refPath T φ) :=
  (LipschitzWith.of_dist_le' (fun z z' => refPath_dist_le hφ hvb hT z z')).continuous.measurable

/-- The sup-metric on `Phase` is bounded by the `ℓ¹`-type distance `phaseDist`. -/
theorem dist_le_phaseDist (z z' : Phase) : dist z z' ≤ phaseDist z z' := by
  unfold phaseDist
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- The scale `η_N = (N · N^{-β})^{-1/2}` is nonnegative (B.1.12). -/
theorem etaScale_nonneg (β : ℝ) (N : ℕ) : 0 ≤ etaScale β N := by
  unfold etaScale cutoffScale
  positivity

/-- The scale `η_N ≤ N^{-1/6}` for `β ∈ [1/2, 14/25]` (B.1.12). -/
theorem etaScale_le_rpow {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 1 ≤ N) :
    etaScale β N ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e : (N : ℝ) * cutoffScale β N = (N : ℝ) ^ (1 + -β) := by
    unfold cutoffScale
    rw [Real.rpow_add hN0, Real.rpow_one]
  unfold etaScale
  rw [e, ← Real.rpow_mul hN0.le]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])

/-- `(N^{-β})^{-2} = N^{2β}`: the inverse squared cutoff is a power of `N`. -/
theorem inv_cutoffScale_sq (β : ℝ) {N : ℕ} (hN : 0 < N) :
    (cutoffScale β N)⁻¹ ^ 2 = (N : ℝ) ^ (2 * β) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cutoffScale
  rw [← Real.rpow_neg hN0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  ring_nf

/-- The bad-event weight `N^{2β} N^{-2}` is at most `N^{-1/6}` for `β ≤ 14/25`. -/
theorem bad_term_le_rpow {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (2 * β) * (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_add hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])

/-- Each particle stays within `((1+|C₀|) ε⁻² + C_w) e^t` of its characteristic (B.1.15). -/
theorem particle_flow_dist_le {ω ε C₀ T α n : ℝ} {N : ℕ} {Kε : Pos → Pos}
    {Φ : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε)
    (hK : IsCutoffKernel ω ε C₀ Kε) (hΦ : IsParticleFlow Kε Φ)
    (hφ : IsVlasovCharacteristic ω f φ) {Cw : ℝ} (hvb : VPBoundsLong ω fin n f φ T Cw α)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (Z : Config N) (i : Fin N) :
    dist (Φ t Z i) (φ t 0 (Z i)) ≤ ((1 + |C₀|) * ε⁻¹ ^ 2 + Cw) * Real.exp t := by
  have hωm : ω ∈ ({1, -1} : Set ℝ) := by rcases hω with rfl | rfl <;> simp
  have hIt : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : φ 0 0 (Z i) = Φ 0 Z i := by rw [hφ.self 0 (Z i), hΦ.zero Z]
  rw [dist_eq_norm]
  refine particle_displacement_le (a := fun s => φ s 0 (Z i))
    (b := fun s => Φ s Z i) (E := selfField ω f) (F := fun s => particleForce Kε (Φ s Z) i)
    (M := (1 + |C₀|) * ε⁻¹ ^ 2) (C := Cw) ht.1 (fun s _ => hφ.deriv 0 (Z i) s)
    (fun s _ => hasDerivAt_pi.1 (hΦ.deriv Z s) i) ?_ ?_ h0
  · intro s hs x
    exact hvb.field_le s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ x
  · intro s _
    exact particleForce_norm_le (fun x => cutoffKernel_norm_le hωm hε hK x) _ i


/-- Pointwise path-space bound on the good event, with the bad-event weight (B.1.15).
The good event of `long_main_holds` gives the particle-characteristic distance; the bad
set has initial mass `O(N^{-2})` and the weight is `O(N^{2β})` there. -/
theorem remark9_pointwise (ω : ℝ) (hωmem : ω ∈ ({1, -1} : Set ℝ)) (T : ℝ) (hT : 0 < T)
    (β : ℝ) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (c : ℝ) (hc : 0 < c) (C₀ : ℝ)
    (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ) (hdata : IsLongDatum W n fin) :
    ∃ Cl Cw Kd : ℝ, 0 ≤ Kd ∧ ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∃ B : Set (Config N), MeasurableSet B ∧
        initialLaw fin N B ≤ ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) ∧
        ∃ D : ℝ, 0 ≤ D ∧ D ≤ Kd * (N : ℝ) ^ (2 * β) ∧ ∀ Z₀ : Config N,
          wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ≤
            ENNReal.ofReal (|Cw| + 1) * wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
            (ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal D) Z₀)
:= by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hωmem
  obtain ⟨Cl, hCl⟩ := long_main_holds ω hωmem T hT β hβ c hc C₀ 2 1 (by norm_num) (by norm_num)
    W n fin hdata
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT W n fin hdata
  haveI : IsProbabilityMeasure (initialMeasure fin) :=
    isProbabilityMeasure_initialMeasure_of_isLongDatum hdata
  obtain ⟨Kd, hKd⟩ : ∃ K : ℝ, K = ((1 + |C₀|) + |Cw|) * Real.exp T := ⟨_, rfl⟩
  have hKd0 : 0 ≤ Kd := by rw [hKd]; positivity
  refine ⟨Cl, Cw, Kd, hKd0, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ
  have hN1' : 1 ≤ N := by omega
  have hN0' : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN0'
  haveI : IsProbabilityMeasure (initialLaw fin N) :=
    isProbabilityMeasure_initialLaw_of_isLongDatum hdata N
  have hvbf := hvb f hf hf0 φ hφ
  have hεpos : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hE1 : 1 ≤ (cutoffScale β N)⁻¹ ^ 2 := by
    rw [inv_cutoffScale_sq β hN0']
    exact Real.one_le_rpow hN1 (by linarith [hβ.1])
  obtain ⟨Dbad, hDbad⟩ : ∃ D : ℝ,
      D = ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp T := ⟨_, rfl⟩
  have hDbad0 : 0 ≤ Dbad := by
    rw [hDbad]
    have : 0 ≤ (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| := by positivity
    exact mul_nonneg this (Real.exp_nonneg T)
  -- the bad set of `long_main_holds` and a measurable superset with the same measure
  obtain ⟨Bad, hBad⟩ : ∃ B : Set (Config N), B = {Z₀ : Config N | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cl * etaScale β N) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
        0 < ∏ i, f t (Φ t Z₀ i) ∧
        |logRatio Φ f fin t Z₀| ≤ Cl * (N : ℝ) ^ (alphaBeta β + 1))} := ⟨_, rfl⟩
  have hbad : initialLaw fin N Bad ≤ ENNReal.ofReal (Cl * (N : ℝ) ^ (-(2 : ℝ))) := by
    rw [hBad]
    exact (hCl f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ).2.1
  have hgood : ∀ Z₀ : Config N, Z₀ ∉ Bad → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cl * etaScale β N := by
    intro Z₀ hZ
    rw [hBad] at hZ
    simp only [Set.mem_ofPred_eq, not_not] at hZ
    exact fun i t ht => hZ.1 i t ht
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Config N), B = toMeasurable (initialLaw fin N) Bad := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    rw [hBdef]; exact measurableSet_toMeasurable _ _
  have hBbad : ∀ Z₀, Z₀ ∈ Bad → Z₀ ∈ B := by
    intro Z₀ h; rw [hBdef]; exact subset_toMeasurable _ _ h
  have hμB : initialLaw fin N B ≤ ENNReal.ofReal (Cl * (N : ℝ) ^ (-(2 : ℝ))) := by
    rw [hBdef, measure_toMeasurable]; exact hbad
  -- the pointwise displacement bound and the path-space comparison
  have hdisp' : ∀ Z₀ : Config N, ∀ i, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      dist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Dbad := by
    intro Z₀ i t ht
    have h := particle_flow_dist_le hω hεpos hKε hΦ hφ hvbf ht Z₀ i
    rw [hDbad]
    refine h.trans ?_
    have he : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 ht.2
    have hB : 0 ≤ (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| := by positivity
    calc ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + Cw) * Real.exp t
        ≤ ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp t :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cw]) (Real.exp_nonneg t)
      _ ≤ ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp T :=
          mul_le_mul_of_nonneg_left he hB
  obtain ⟨δf, hδf⟩ : ∃ δ : Config N → ℝ, δ = fun Z₀ =>
      |Cl| * etaScale β N + B.indicator (fun _ => Dbad) Z₀ := ⟨_, rfl⟩
  have hδ0 : ∀ Z₀, 0 ≤ δf Z₀ := by
    intro Z₀
    rw [hδf]
    have h1 : 0 ≤ |Cl| * etaScale β N := mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)
    have h2 : 0 ≤ B.indicator (fun _ => Dbad) Z₀ :=
      Set.indicator_nonneg (fun _ _ => hDbad0) Z₀
    exact add_nonneg h1 h2
  have hP : ∀ Z₀ : Config N, ∀ i, dist (particlePath T Φ Z₀ i) (refPath T φ (Z₀ i)) ≤ δf Z₀ := by
    intro Z₀ i
    rw [ContinuousMap.dist_le (hδ0 Z₀)]
    intro t
    rw [particlePath_apply hΦ, refPath_apply hφ]
    have hηC : Cl * etaScale β N ≤ |Cl| * etaScale β N :=
      mul_le_mul_of_nonneg_right (le_abs_self Cl) (etaScale_nonneg β N)
    have hηnn : 0 ≤ |Cl| * etaScale β N := mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)
    rw [hδf]
    by_cases hZ : Z₀ ∈ B
    · simp only [Set.indicator_of_mem hZ]
      linarith [hdisp' Z₀ i (t : ℝ) t.2]
    · have hZB : Z₀ ∉ Bad := fun h => hZ (hBbad Z₀ h)
      have h1 := hgood Z₀ hZB i (t : ℝ) t.2
      have h2 := dist_le_phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))
      simp only [Set.indicator_of_notMem hZ, add_zero]
      linarith
  have hK0 : 0 < |Cw| + 1 := by positivity
  have hlip : ∀ z z' : Phase, dist (refPath T φ z) (refPath T φ z') ≤
      (|Cw| + 1) * dist z z' := fun z z' =>
    (refPath_dist_le hφ hvbf hT.le z z').trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cw, abs_nonneg Cw]) dist_nonneg)
  -- pointwise `W₁` bound with the good/bad split
  have hpt : ∀ Z₀ : Config N, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ≤
      ENNReal.ofReal (|Cw| + 1) * wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
        (ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀) := by
    intro Z₀
    have h1 := wasserstein1_empirical_map_le (X := C(Set.Icc (0 : ℝ) T, Phase)) hN0'
      (fun i => particlePath T Φ Z₀ i) Z₀ (initialMeasure fin) (refPath T φ)
      (measurable_refPath hφ hvbf hT.le) hK0 hlip (hδ0 Z₀) (fun i => hP Z₀ i)
    have h2 : ENNReal.ofReal (δf Z₀) ≤
        ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀ := by
      by_cases hZ : Z₀ ∈ B
      · simp only [hδf, Set.indicator_of_mem hZ]
        rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)) hDbad0]
      · simp only [hδf, Set.indicator_of_notMem hZ, add_zero]
        exact le_rfl
    exact (show _ ≤ _ from h1).trans ((add_comm _ _).le.trans (add_le_add le_rfl h2))
  have hμB' : initialLaw fin N B ≤ ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) :=
    hμB.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self Cl) (Real.rpow_nonneg hN0.le _)))
  have hDE : Dbad ≤ Kd * (cutoffScale β N)⁻¹ ^ 2 := by
    rw [hDbad, hKd]
    have key : (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| ≤
        (1 + |C₀| + |Cw|) * (cutoffScale β N)⁻¹ ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg Cw) (sub_nonneg.2 hE1)]
    have key2 := mul_le_mul_of_nonneg_right key (Real.exp_nonneg T)
    linarith [key2]
  rw [inv_cutoffScale_sq β hN0'] at hDE
  exact ⟨B, hBm, hμB', Dbad, hDbad0, hDE, hpt⟩

/-- **Remark 9, upper bound** (rev3 L789-797; B.1.15): with a moment of order `q > 6/5`,
`E W₁(μ_N, Law(φ_{·,0}(Z))) ≤ C N^{-1/6}` on path space. -/
theorem remark9_upper :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ q : ℝ, 6 / 5 < q →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      Integrable (fun z : Phase => ‖z‖ ^ q) (initialMeasure fin) → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        ∫⁻ Z₀, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ∂(initialLaw fin N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
  intro ω hωmem T hT β hβ c hc C₀ q hq W n fin hdata hmom
  have hω : ω = 1 ∨ ω = -1 := by simpa using hωmem
  obtain ⟨Cfg, hCfg0, hFG⟩ := fournierGuillin_W1 (q := q) (by linarith) hq.ne'
  obtain ⟨Cl, hCl⟩ := long_main_holds ω hωmem T hT β hβ c hc C₀ 2 1 (by norm_num) (by norm_num)
    W n fin hdata
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT W n fin hdata
  haveI : IsProbabilityMeasure (initialMeasure fin) :=
    isProbabilityMeasure_initialMeasure_of_isLongDatum hdata
  obtain ⟨Mq, hMq⟩ : ∃ M : ℝ, M = (∫ z, ‖z‖ ^ q ∂(initialMeasure fin)) ^ (1 / q) := ⟨_, rfl⟩
  have hMq0 : 0 ≤ Mq := by
    rw [hMq]
    exact Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) _
  have hFG' := hFG (initialMeasure fin) hmom
  rw [← hMq] at hFG'
  obtain ⟨Kd, hKd⟩ : ∃ K : ℝ, K = ((1 + |C₀|) + |Cw|) * Real.exp T := ⟨_, rfl⟩
  have hKd0 : 0 ≤ Kd := by rw [hKd]; positivity
  refine ⟨2 * (|Cw| + 1) * Cfg * Mq + |Cl| + Kd * |Cl|, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ
  have hN1' : 1 ≤ N := by omega
  have hN0' : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN0'
  haveI : IsProbabilityMeasure (initialLaw fin N) :=
    isProbabilityMeasure_initialLaw_of_isLongDatum hdata N
  have hvbf := hvb f hf hf0 φ hφ
  have hεpos : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hE1 : 1 ≤ (cutoffScale β N)⁻¹ ^ 2 := by
    rw [inv_cutoffScale_sq β hN0']
    exact Real.one_le_rpow hN1 (by linarith [hβ.1])
  obtain ⟨Dbad, hDbad⟩ : ∃ D : ℝ,
      D = ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp T := ⟨_, rfl⟩
  have hDbad0 : 0 ≤ Dbad := by
    rw [hDbad]
    have : 0 ≤ (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| := by positivity
    exact mul_nonneg this (Real.exp_nonneg T)
  -- the bad set of `long_main_holds` and a measurable superset with the same measure
  obtain ⟨Bad, hBad⟩ : ∃ B : Set (Config N), B = {Z₀ : Config N | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cl * etaScale β N) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
        0 < ∏ i, f t (Φ t Z₀ i) ∧
        |logRatio Φ f fin t Z₀| ≤ Cl * (N : ℝ) ^ (alphaBeta β + 1))} := ⟨_, rfl⟩
  have hbad : initialLaw fin N Bad ≤ ENNReal.ofReal (Cl * (N : ℝ) ^ (-(2 : ℝ))) := by
    rw [hBad]
    exact (hCl f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ).2.1
  have hgood : ∀ Z₀ : Config N, Z₀ ∉ Bad → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cl * etaScale β N := by
    intro Z₀ hZ
    rw [hBad] at hZ
    simp only [Set.mem_ofPred_eq, not_not] at hZ
    exact fun i t ht => hZ.1 i t ht
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Config N), B = toMeasurable (initialLaw fin N) Bad := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by
    rw [hBdef]; exact measurableSet_toMeasurable _ _
  have hBbad : ∀ Z₀, Z₀ ∈ Bad → Z₀ ∈ B := by
    intro Z₀ h; rw [hBdef]; exact subset_toMeasurable _ _ h
  have hμB : initialLaw fin N B ≤ ENNReal.ofReal (Cl * (N : ℝ) ^ (-(2 : ℝ))) := by
    rw [hBdef, measure_toMeasurable]; exact hbad
  -- the pointwise displacement bound and the path-space comparison
  have hdisp' : ∀ Z₀ : Config N, ∀ i, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) T →
      dist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Dbad := by
    intro Z₀ i t ht
    have h := particle_flow_dist_le hω hεpos hKε hΦ hφ hvbf ht Z₀ i
    rw [hDbad]
    refine h.trans ?_
    have he : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 ht.2
    have hB : 0 ≤ (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| := by positivity
    calc ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + Cw) * Real.exp t
        ≤ ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp t :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cw]) (Real.exp_nonneg t)
      _ ≤ ((1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw|) * Real.exp T :=
          mul_le_mul_of_nonneg_left he hB
  obtain ⟨δf, hδf⟩ : ∃ δ : Config N → ℝ, δ = fun Z₀ =>
      |Cl| * etaScale β N + B.indicator (fun _ => Dbad) Z₀ := ⟨_, rfl⟩
  have hδ0 : ∀ Z₀, 0 ≤ δf Z₀ := by
    intro Z₀
    rw [hδf]
    have h1 : 0 ≤ |Cl| * etaScale β N := mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)
    have h2 : 0 ≤ B.indicator (fun _ => Dbad) Z₀ :=
      Set.indicator_nonneg (fun _ _ => hDbad0) Z₀
    exact add_nonneg h1 h2
  have hP : ∀ Z₀ : Config N, ∀ i, dist (particlePath T Φ Z₀ i) (refPath T φ (Z₀ i)) ≤ δf Z₀ := by
    intro Z₀ i
    rw [ContinuousMap.dist_le (hδ0 Z₀)]
    intro t
    rw [particlePath_apply hΦ, refPath_apply hφ]
    have hηC : Cl * etaScale β N ≤ |Cl| * etaScale β N :=
      mul_le_mul_of_nonneg_right (le_abs_self Cl) (etaScale_nonneg β N)
    have hηnn : 0 ≤ |Cl| * etaScale β N := mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)
    rw [hδf]
    by_cases hZ : Z₀ ∈ B
    · simp only [Set.indicator_of_mem hZ]
      linarith [hdisp' Z₀ i (t : ℝ) t.2]
    · have hZB : Z₀ ∉ Bad := fun h => hZ (hBbad Z₀ h)
      have h1 := hgood Z₀ hZB i (t : ℝ) t.2
      have h2 := dist_le_phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))
      simp only [Set.indicator_of_notMem hZ, add_zero]
      linarith
  have hK0 : 0 < |Cw| + 1 := by positivity
  have hlip : ∀ z z' : Phase, dist (refPath T φ z) (refPath T φ z') ≤
      (|Cw| + 1) * dist z z' := fun z z' =>
    (refPath_dist_le hφ hvbf hT.le z z').trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cw, abs_nonneg Cw]) dist_nonneg)
  -- pointwise `W₁` bound with the good/bad split
  have hpt : ∀ Z₀ : Config N, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ≤
      ENNReal.ofReal (|Cw| + 1) * wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
        (ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀) := by
    intro Z₀
    have h1 := wasserstein1_empirical_map_le (X := C(Set.Icc (0 : ℝ) T, Phase)) hN0'
      (fun i => particlePath T Φ Z₀ i) Z₀ (initialMeasure fin) (refPath T φ)
      (measurable_refPath hφ hvbf hT.le) hK0 hlip (hδ0 Z₀) (fun i => hP Z₀ i)
    have h2 : ENNReal.ofReal (δf Z₀) ≤
        ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀ := by
      by_cases hZ : Z₀ ∈ B
      · simp only [hδf, Set.indicator_of_mem hZ]
        rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)) hDbad0]
      · simp only [hδf, Set.indicator_of_notMem hZ, add_zero]
        exact le_rfl
    exact (show _ ≤ _ from h1).trans ((add_comm _ _).le.trans (add_le_add le_rfl h2))
  -- integration over the initial configurations
  have hmeasB : Measurable (fun Z₀ : Config N => ENNReal.ofReal (|Cl| * etaScale β N) +
      B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀) :=
    (measurable_const.indicator hBm).const_add _
  have hI1 : ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) ∂(initialLaw fin N) ≤
      ENNReal.ofReal (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) :=
    hFG' N hN1'
  have hμB' : initialLaw fin N B ≤ ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) :=
    hμB.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self Cl) (Real.rpow_nonneg hN0.le _)))
  have hmain : ∫⁻ Z₀, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin)
      ∂(initialLaw fin N) ≤
      ENNReal.ofReal (|Cw| + 1) * ENNReal.ofReal
          (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) +
        (ENNReal.ofReal (|Cl| * etaScale β N) +
          ENNReal.ofReal Dbad * ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))) := by
    calc ∫⁻ Z₀, wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) ∂(initialLaw fin N)
        ≤ ∫⁻ Z₀, (ENNReal.ofReal (|Cw| + 1) *
            wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
            (ENNReal.ofReal (|Cl| * etaScale β N) +
              B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀)) ∂(initialLaw fin N) :=
          lintegral_mono fun Z₀ => hpt Z₀
      _ = ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) ∂(initialLaw fin N) +
          ∫⁻ Z₀, (ENNReal.ofReal (|Cl| * etaScale β N) +
            B.indicator (fun _ => ENNReal.ofReal Dbad) Z₀) ∂(initialLaw fin N) := by
          rw [lintegral_add_right _ hmeasB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) ∂(initialLaw fin N) +
          (ENNReal.ofReal (|Cl| * etaScale β N) +
            ENNReal.ofReal Dbad * initialLaw fin N B) := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hBm,
            measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (|Cw| + 1) * ENNReal.ofReal
            (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) +
          (ENNReal.ofReal (|Cl| * etaScale β N) +
            ENNReal.ofReal Dbad * ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 zero_le)
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hμB' zero_le))
  -- the real-number estimate
  have hCM : 0 ≤ Cfg * Mq := mul_nonneg hCfg0.le hMq0
  have hap : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hbp : 0 ≤ (N : ℝ) ^ (-((q - 1) / q)) := Real.rpow_nonneg hN0.le _
  have h16 : (1 / 6 : ℝ) ≤ (q - 1) / q := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hb_le : (N : ℝ) ^ (-((q - 1) / q)) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg h16)
  have hF : Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q))) ≤
      2 * Cfg * Mq * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    nlinarith [mul_nonneg hCM (sub_nonneg.2 hb_le)]
  have hc : |Cl| * etaScale β N ≤ |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
    mul_le_mul_of_nonneg_left (etaScale_le_rpow hβ hN1') (abs_nonneg _)
  have hE : (cutoffScale β N)⁻¹ ^ 2 * (N : ℝ) ^ (-(2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [inv_cutoffScale_sq β hN0']
    exact bad_term_le_rpow hβ hN1'
  have hDE : Dbad ≤ Kd * (cutoffScale β N)⁻¹ ^ 2 := by
    rw [hDbad, hKd]
    have key : (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 + |Cw| ≤
        (1 + |C₀| + |Cw|) * (cutoffScale β N)⁻¹ ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg Cw) (sub_nonneg.2 hE1)]
    have key2 := mul_le_mul_of_nonneg_right key (Real.exp_nonneg T)
    linarith [key2]
  have hG0 : 0 ≤ |Cl| * (N : ℝ) ^ (-(2 : ℝ)) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hN0.le _)
  have hDG : Dbad * (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) ≤ Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    calc Dbad * (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))
        ≤ Kd * (cutoffScale β N)⁻¹ ^ 2 * (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hDE hG0
      _ = Kd * |Cl| * ((cutoffScale β N)⁻¹ ^ 2 * (N : ℝ) ^ (-(2 : ℝ))) := by ring
      _ ≤ Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hKd0 (abs_nonneg _))
  have hreal : (|Cw| + 1) * (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) +
      (|Cl| * etaScale β N + Dbad * (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))) ≤
      (2 * (|Cw| + 1) * Cfg * Mq + |Cl| + Kd * |Cl|) * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have h1 : (|Cw| + 1) * (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) +
        (N : ℝ) ^ (-((q - 1) / q)))) ≤ (|Cw| + 1) * (2 * Cfg * Mq * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
      mul_le_mul_of_nonneg_left hF hK0.le
    calc _ ≤ (|Cw| + 1) * (2 * Cfg * Mq * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
          (|Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) + Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
          add_le_add h1 (add_le_add hc hDG)
      _ = _ := by ring
  -- conversion to `ENNReal.ofReal`
  have hK0' : 0 ≤ |Cw| + 1 := hK0.le
  have hFnn : 0 ≤ Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q))) :=
    mul_nonneg hCM (add_nonneg hap hbp)
  have hcnn : 0 ≤ |Cl| * etaScale β N := mul_nonneg (abs_nonneg _) (etaScale_nonneg β N)
  have hDGnn : 0 ≤ Dbad * (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) := mul_nonneg hDbad0 hG0
  calc _ ≤ _ := hmain
    _ = ENNReal.ofReal ((|Cw| + 1) * (Cfg * Mq * ((N : ℝ) ^ (-(1 / 6 : ℝ)) +
          (N : ℝ) ^ (-((q - 1) / q)))) +
          (|Cl| * etaScale β N + Dbad * (|Cl| * (N : ℝ) ^ (-(2 : ℝ))))) := by
        rw [← ENNReal.ofReal_mul hK0', ← ENNReal.ofReal_mul hDbad0,
          ← ENNReal.ofReal_add hcnn hDGnn,
          ← ENNReal.ofReal_add (mul_nonneg hK0' hFnn) (add_nonneg hcnn hDGnn)]
    _ ≤ ENNReal.ofReal ((2 * (|Cw| + 1) * Cfg * Mq + |Cl| + Kd * |Cl|) *
          (N : ℝ) ^ (-(1 / 6 : ℝ))) := ENNReal.ofReal_le_ofReal hreal

/-- **Remark 9, lower bound** (rev3 L797-798; B.1.15): `N` balls of radius `c N^{-1/6}` at time zero
cover at most half the mass for `c` small, so `W₁ ≥ c' N^{-1/6}` for every configuration. -/
theorem remark9_lower :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ c' : ℝ, 0 < c' ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 1 ≤ N → ∀ Kε : Pos → Pos, ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ Z₀ : Config N,
        ENNReal.ofReal (c' * (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤
          wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) := by
  intro ω hωmem T hT W n fin hdata
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT W n fin hdata
  obtain ⟨M, hM0, hMb⟩ := exists_fin_bound_of_isLongDatum hdata
  haveI : IsProbabilityMeasure (initialMeasure fin) :=
    isProbabilityMeasure_initialMeasure_of_isLongDatum hdata
  have hVfin : volume (Metric.ball (0 : Phase) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hVne : volume (Metric.ball (0 : Phase) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Phase) one_pos).ne'
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume (Metric.ball (0 : Phase) 1)).toReal := ⟨_, rfl⟩
  have hVofReal : volume (Metric.ball (0 : Phase) 1) = ENNReal.ofReal V := by
    rw [hV, ENNReal.ofReal_toReal hVfin]
  have hV0 : 0 < V := by
    rw [hV]; exact ENNReal.toReal_pos hVne hVfin
  have hx : 0 < 2 * M * V := by positivity
  have hpow6 : ∀ x : ℝ, 0 < x → (x ^ (-(1 / 6 : ℝ))) ^ 6 = x⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      show -(1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * M * V) ^ (-(1 / 6 : ℝ)) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc6 : c ^ 6 = (2 * M * V)⁻¹ := by rw [hc, hpow6 _ hx]
  refine ⟨c / 2, by positivity, ?_⟩
  intro f hf hf0 φ hφ N hN Kε Φ hΦ Z₀
  have hvbf := hvb f hf hf0 φ hφ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c * (N : ℝ) ^ (-(1 / 6 : ℝ)) := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; positivity
  have hr6 : r ^ 6 = c ^ 6 * (N : ℝ)⁻¹ := by rw [hr, mul_pow, hpow6 _ hNpos]
  have hkey : (N : ℝ) * (M * r ^ 6 * V) = 1 / 2 := by
    rw [hr6, hc6]
    field_simp
  -- the balls of radius `r` around the initial points carry mass at most `1/2`
  have hball : ∀ x : Phase, initialMeasure fin (Metric.ball x r) ≤
      ENNReal.ofReal (M * r ^ 6 * V) := by
    intro x
    unfold initialMeasure
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
    calc ∫⁻ z in Metric.ball x r, ENNReal.ofReal (fin z)
        ≤ ∫⁻ _ in Metric.ball x r, ENNReal.ofReal M :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hMb z)
      _ = ENNReal.ofReal M * volume (Metric.ball x r) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal M * (ENNReal.ofReal (r ^ 6) * ENNReal.ofReal V) := by
          rw [volume_ball_phase x hrpos.le, hVofReal]
      _ = ENNReal.ofReal (M * r ^ 6 * V) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hrpos.le 6), ← ENNReal.ofReal_mul hM0.le]
          congr 1
          ring
  have hA : initialMeasure fin (⋃ i : Fin N, Metric.ball (Z₀ i) r) ≤
      ENNReal.ofReal (1 / 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ i : Fin N, initialMeasure fin (Metric.ball (Z₀ i) r)
        ≤ ∑ _i : Fin N, ENNReal.ofReal (M * r ^ 6 * V) :=
          Finset.sum_le_sum fun i _ => hball (Z₀ i)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hkey]
  obtain ⟨A, hAdef⟩ : ∃ A : Set Phase, A = ⋃ i : Fin N, Metric.ball (Z₀ i) r := ⟨_, rfl⟩
  rw [← hAdef] at hA
  have hAm : MeasurableSet A := by
    rw [hAdef]
    exact (isOpen_iUnion fun i => Metric.isOpen_ball).measurableSet
  have hAcm : MeasurableSet Aᶜ := hAm.compl
  have hmass : (1 / 2 : ℝ) ≤ (initialMeasure fin Aᶜ).toReal := by
    rw [prob_compl_eq_one_sub hAm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one]
    have h1 : (initialMeasure fin A).toReal ≤ 1 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hA
    linarith
  -- the Lipschitz test function on `Phase` and its integral against the initial measure
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Set Phase, S = Set.range Z₀ := ⟨_, rfl⟩
  have hSne : S.Nonempty := by
    rw [hS]; exact Set.range_nonempty _
  have hfar : ∀ z, z ∉ A → r ≤ Metric.infDist z S := by
    intro z hz
    rw [Metric.le_infDist hSne]
    intro y hy
    rw [hS] at hy
    obtain ⟨i, rfl⟩ := hy
    by_contra hlt
    push_neg at hlt
    exact hz (by rw [hAdef]; exact Set.mem_iUnion.2 ⟨i, Metric.mem_ball.2 hlt⟩)
  have hhcont : Continuous (fun z : Phase => min (Metric.infDist z S) r) :=
    (Metric.lipschitz_infDist_pt S).continuous.min continuous_const
  have hh0 : ∀ z, 0 ≤ min (Metric.infDist z S) r := fun z =>
    le_min Metric.infDist_nonneg hrpos.le
  have hhr : ∀ z, min (Metric.infDist z S) r ≤ r := fun z => min_le_right _ _
  have hint : r / 2 ≤ ∫ z, min (Metric.infDist z S) r ∂(initialMeasure fin) := by
    have hpt : ∀ z, Aᶜ.indicator (fun _ => r) z ≤ min (Metric.infDist z S) r := by
      intro z
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_notMem (show z ∉ Aᶜ from fun h => h hz)]
        exact hh0 z
      · rw [Set.indicator_of_mem hz]
        exact le_min (hfar z hz) le_rfl
    have hI1 : Integrable (Aᶜ.indicator (fun _ => r)) (initialMeasure fin) :=
      (integrable_const r).indicator hAcm
    have hI2 : Integrable (fun z => min (Metric.infDist z S) r) (initialMeasure fin) :=
      Integrable.of_bound hhcont.aestronglyMeasurable r (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh0 z)]
        exact hhr z)
    have hmono := integral_mono hI1 hI2 hpt
    rw [integral_indicator_const r hAcm, smul_eq_mul, measureReal_def] at hmono
    have := mul_le_mul_of_nonneg_right hmass hrpos.le
    linarith
  -- the test function on path space: `-min(dist(Z(0), S), r)`
  have hev : LipschitzWith 1 (fun p : C(Set.Icc (0 : ℝ) T, Phase) => p ⟨0, le_rfl, hT.le⟩) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      simpa using ContinuousMap.dist_apply_le_dist (f := p) (g := q) ⟨0, le_rfl, hT.le⟩
  have hgL := lipschitz_neg_min_infDist hev S r
  have hgm : Measurable (fun p : C(Set.Icc (0 : ℝ) T, Phase) =>
      -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r) := hgL.continuous.measurable
  have hPt : ∀ i : Fin N, particlePath T Φ Z₀ i ⟨0, le_rfl, hT.le⟩ = Z₀ i := fun i => by
    rw [particlePath_apply hΦ Z₀ i]
    exact congrFun (hΦ.zero Z₀) i
  have hz0 : ∀ i : Fin N, Metric.infDist (Z₀ i) S = 0 := fun i =>
    Metric.infDist_zero_of_mem (by rw [hS]; exact Set.mem_range_self i)
  have hEmp : ∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
      ∂(pathEmpirical T Φ Z₀) = 0 := by
    unfold pathEmpirical
    rw [remark9_integral_empiricalMeasure (fun i => particlePath T Φ Z₀ i) hgm]
    simp [hPt, hz0, min_eq_left hrpos.le]
  have hNu : ∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
      ∂(vlasovPathLaw T φ fin) = -∫ z, min (Metric.infDist z S) r ∂(initialMeasure fin) := by
    unfold vlasovPathLaw
    rw [integral_map (measurable_refPath hφ hvbf hT.le).aemeasurable hgm.aestronglyMeasurable,
      ← integral_neg]
    simp only [refPath_zero_apply hφ hT.le]
  have hfinal : r / 2 ≤ (∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
      ∂(pathEmpirical T Φ Z₀)) - ∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
      ∂(vlasovPathLaw T φ fin) := by
    rw [hEmp, hNu]
    linarith [hint]
  calc ENNReal.ofReal (c / 2 * (N : ℝ) ^ (-(1 / 6 : ℝ))) = ENNReal.ofReal (r / 2) := by
        rw [hr]
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
          ∂(pathEmpirical T Φ Z₀)) - ∫ p, -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r
          ∂(vlasovPathLaw T φ fin)) := ENNReal.ofReal_le_ofReal hfinal
    _ ≤ wasserstein1 (pathEmpirical T Φ Z₀) (vlasovPathLaw T φ fin) :=
        ofReal_integral_sub_le_wasserstein1 _ _
          (fun p : C(Set.Icc (0 : ℝ) T, Phase) => -min (Metric.infDist (p ⟨0, le_rfl, hT.le⟩) S) r)
          hgL r (fun p => abs_neg_min_infDist_le (fun p : C(Set.Icc (0 : ℝ) T, Phase) =>
            p ⟨0, le_rfl, hT.le⟩) S hrpos p)

/-- **Remark 9, first moment** (rev3 L798-799; B.1.15): with only a first moment, `E W₁ → 0`. -/
theorem remark9_lln :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      Integrable (fun z : Phase => ‖z‖) (initialMeasure fin) →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
        Tendsto (fun N : ℕ => ∫⁻ Z₀, wasserstein1 (pathEmpirical T (Φ N) Z₀)
          (vlasovPathLaw T φ fin) ∂(initialLaw fin N)) atTop (𝓝 0) := by
  intro ω hωmem T hT β hβ c hc C₀ W n fin hdata hint f hf hf0 hdisp φ hφ Kε hKε Φ hΦ
  obtain ⟨Cl, Cw, Kd, hKd0, hpw⟩ :=
    remark9_pointwise ω hωmem T hT β hβ c hc C₀ W n fin hdata
  haveI : IsProbabilityMeasure (initialMeasure fin) :=
    isProbabilityMeasure_initialMeasure_of_isLongDatum hdata
  obtain ⟨Cg, hCg0, hEmp⟩ := exists_emp_truncated_bound (initialMeasure fin) hint
  have hper : ∀ N : ℕ, 2 ≤ N → ∀ R : ℝ, 0 < R →
      ∫⁻ Z₀, wasserstein1 (pathEmpirical T (Φ N) Z₀) (vlasovPathLaw T φ fin)
          ∂(initialLaw fin N) ≤
        ENNReal.ofReal ((|Cl| + Kd * |Cl| + (|Cw| + 1) * Cg * R) * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
          2 * ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂(initialMeasure fin) := by
    intro N hN R hR
    obtain ⟨B, hBm, hμB, D, hD0, hDK, hptN⟩ :=
      hpw f hf hf0 hdisp φ hφ N hN (Kε N) (hKε N hN) (Φ N) (hΦ N hN)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hN0 : (0 : ℝ) < N := by linarith
    haveI : IsProbabilityMeasure (initialLaw fin N) :=
      isProbabilityMeasure_initialLaw_of_isLongDatum hdata N
    have hWm : Measurable (fun Z₀ : Config N =>
        wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin)) :=
      measurable_wasserstein1_empirical _
    have hη : ENNReal.ofReal (|Cl| * etaScale β N) ≤
        ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
      ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (etaScale_le_rpow hβ (by omega)) (abs_nonneg _))
    have hDb : ENNReal.ofReal D * initialLaw fin N B ≤
        ENNReal.ofReal (Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
      calc ENNReal.ofReal D * initialLaw fin N B
          ≤ ENNReal.ofReal D * ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) := by gcongr
        _ = ENNReal.ofReal (D * (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))) :=
          (ENNReal.ofReal_mul hD0).symm
        _ ≤ ENNReal.ofReal (Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hc0 : 0 ≤ |Cl| * (N : ℝ) ^ (-(2 : ℝ)) :=
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hN0.le _)
          calc D * (|Cl| * (N : ℝ) ^ (-(2 : ℝ)))
              ≤ Kd * (N : ℝ) ^ (2 * β) * (|Cl| * (N : ℝ) ^ (-(2 : ℝ))) :=
                mul_le_mul_of_nonneg_right hDK hc0
            _ = Kd * |Cl| * ((N : ℝ) ^ (2 * β) * (N : ℝ) ^ (-(2 : ℝ))) := by ring
            _ ≤ Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
                mul_le_mul_of_nonneg_left (bad_term_le_rpow hβ (by omega))
                  (mul_nonneg hKd0 (abs_nonneg _))
    have hsplit : ∫⁻ Z₀, (ENNReal.ofReal (|Cw| + 1) *
          wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
          (ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal D) Z₀))
          ∂(initialLaw fin N) =
        ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) ∂(initialLaw fin N) +
          (ENNReal.ofReal (|Cl| * etaScale β N) + ENNReal.ofReal D * initialLaw fin N B) := by
      have hmK : Measurable (fun Z₀ : Config N =>
          ENNReal.ofReal (|Cw| + 1) * wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin)) :=
        measurable_const.mul hWm
      rw [lintegral_add_left hmK, lintegral_const_mul _ hWm,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_const hBm]
    have hE' : ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin)
          ∂(initialLaw fin N) ≤
        2 * ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂(initialMeasure fin) +
          ENNReal.ofReal (Cg * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
      hEmp R hR N (by omega)
    have hG : ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
        ENNReal.ofReal (Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
        ENNReal.ofReal (|Cw| + 1) * ENNReal.ofReal (Cg * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤
        ENNReal.ofReal ((|Cl| + Kd * |Cl| + (|Cw| + 1) * Cg * R) *
          (N : ℝ) ^ (-(1 / 6 : ℝ))) := by
      have hw : (0 : ℝ) ≤ |Cw| + 1 := by positivity
      have hp : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hN0.le _
      have hA : (0 : ℝ) ≤ |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) := mul_nonneg (abs_nonneg _) hp
      have hB : (0 : ℝ) ≤ Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
        mul_nonneg (mul_nonneg hKd0 (abs_nonneg _)) hp
      have hX : (0 : ℝ) ≤ Cg * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
        mul_nonneg (mul_nonneg hCg0 hR.le) hp
      rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_add hA hB,
        ← ENNReal.ofReal_add (add_nonneg hA hB) (mul_nonneg hw hX)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    calc ∫⁻ Z₀, wasserstein1 (pathEmpirical T (Φ N) Z₀) (vlasovPathLaw T φ fin)
          ∂(initialLaw fin N)
        ≤ ∫⁻ Z₀, (ENNReal.ofReal (|Cw| + 1) *
            wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) +
            (ENNReal.ofReal (|Cl| * etaScale β N) + B.indicator (fun _ => ENNReal.ofReal D) Z₀))
            ∂(initialLaw fin N) := lintegral_mono hptN
      _ = ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ Z₀, wasserstein1 (empiricalMeasure Z₀) (initialMeasure fin) ∂(initialLaw fin N) +
          (ENNReal.ofReal (|Cl| * etaScale β N) + ENNReal.ofReal D * initialLaw fin N B) :=
        hsplit
      _ ≤ ENNReal.ofReal (|Cw| + 1) * (2 * ∫⁻ z, ENNReal.ofReal (dist z (truncR R z))
              ∂(initialMeasure fin) + ENNReal.ofReal (Cg * R * (N : ℝ) ^ (-(1 / 6 : ℝ)))) +
          (ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
            ENNReal.ofReal (Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ)))) :=
        add_le_add (by gcongr) (add_le_add hη hDb)
      _ = (ENNReal.ofReal (|Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
            ENNReal.ofReal (Kd * |Cl| * (N : ℝ) ^ (-(1 / 6 : ℝ))) +
            ENNReal.ofReal (|Cw| + 1) * ENNReal.ofReal (Cg * R * (N : ℝ) ^ (-(1 / 6 : ℝ)))) +
          2 * ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂(initialMeasure fin) := by ring
      _ ≤ ENNReal.ofReal ((|Cl| + Kd * |Cl| + (|Cw| + 1) * Cg * R) *
            (N : ℝ) ^ (-(1 / 6 : ℝ))) +
          2 * ENNReal.ofReal (|Cw| + 1) *
            ∫⁻ z, ENNReal.ofReal (dist z (truncR R z)) ∂(initialMeasure fin) :=
        add_le_add hG le_rfl
  have hQ : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal (|Cw| + 1) *
      ∫⁻ z, ENNReal.ofReal (dist z (truncR (n : ℝ) z)) ∂(initialMeasure fin)) atTop (𝓝 0) := by
    have hne : (2 * ENNReal.ofReal (|Cw| + 1) : ENNReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have h := ENNReal.Tendsto.const_mul (tendsto_lintegral_dist_truncR (initialMeasure fin) hint)
      (Or.inr hne)
    rw [mul_zero] at h
    exact h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨n, hnQ, hn1⟩ := ((ENNReal.tendsto_nhds_zero.1 hQ) (ε / 2)
    (ENNReal.half_pos hε.ne')).and (eventually_ge_atTop 1) |>.exists
  have hRn : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hG : Tendsto (fun N : ℕ => ENNReal.ofReal ((|Cl| + Kd * |Cl| + (|Cw| + 1) * Cg * (n : ℝ)) *
      (N : ℝ) ^ (-(1 / 6 : ℝ)))) atTop (𝓝 0) := by
    have h0 := hp.const_mul (|Cl| + Kd * |Cl| + (|Cw| + 1) * Cg * (n : ℝ))
    rw [mul_zero] at h0
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa [Function.comp_def] using h
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hG) (ε / 2) (ENNReal.half_pos hε.ne'),
    eventually_ge_atTop 2] with N hNG hN2
  calc _ ≤ _ := hper N hN2 n hRn
    _ ≤ ε / 2 + ε / 2 := add_le_add hNG hnQ
    _ = ε := ENNReal.add_halves ε

end CoulombCutoff
