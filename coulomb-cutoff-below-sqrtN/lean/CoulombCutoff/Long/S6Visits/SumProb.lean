module

public import CoulombCutoff.Long.S6Visits.Cylinders
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S6Visits.FluxFree
public import CoulombCutoff.Long.S6Visits.RefBound
public import CoulombCutoff.Long.S6Visits.SumProbGeomAux

/-!
# The sum of the test probabilities (rev3 §6.1)

Realises the computation of the sum of the probabilities `m_j` of the cylinder tests under the
product law at their start (rev3 L2089-2111; node B.6.4, R3.6.4): `∑_j m_j = 2 ε² (𝒜(I) + O_D(d_*))`,
with the error terms printed there: the cost of changing the ends of the cylinder, the endpoint
tests (`O(ε³)` twice) and the slow tests (`O_D(ε³η³)` per interval).

Lean form: `pairProb μ P = (μ ⊗ μ){(z, z') | P z z'}` for the product law at the start, with
`μ_t = g_t dz` the reference measure (`vlasovMeasure g t`, `g = referenceDensity ϕ Cg W fin φ N`,
rev3 `eq:g`: the paper's "product law" is that of the reference density, which is transported to
`f` with the error `C(H + ε + N^{-1}) W W` of L2102-2104). `𝒜(I)` is `collisionRate f I`
(including the factor `π/2`).
* `sum_cylinder_prob`: for `σ = ±1`, `|∑_k m_k^σ - 2 ε² 𝒜(I)| ≤ C ε² d_*` (sum over the subintervals
  of `I = [a, b]`, `|I| ≤ 2 h₀`, `H`-partition as in B.6.3);
* `endpoint_prob_le`, `slow_prob_le`: `m ≤ C ε³` and `m ≤ C ε³ η³` for the extra tests.

Reading of the constants: `C` depends on `C₁, C₂, C₃, h₀` (the constants of B.6.3, fixed before),
the data and `ϕ, C_g, κ`, and is chosen before the solution, `N`, `I` (the paper's `O_D`); the
statements hold for all `N ≥ 2` (D6).

Proof status: `endpoint_prob_le`, `slow_prob_le` (and their row bounds `endpoint_row_le`,
`slow_row_le`) are proved from the bound `g_s ≤ K ⟨v⟩^{-n}` (`visitRef_bounds`, `RefBound.lean`);
`sum_cylinder_prob` is proved from `sum_cylinder_prob_geom` (geometry of the cylinders) and
`sum_cylinder_prob_transfer` (`g` to `f`, proved from `referenceDensity_bounds`, `weight_bound`
and `flux_free_lintegral_lt_top`), with `N⁻¹ ≤ d_*`. `sum_cylinder_prob_geom` is proved in
`SumProbGeomAux.lean` (`cylGeom_large` for `N ≥ N₀`, `cylGeom_small` for `N < N₀`) from the leaves
`cylCore_transport` (the untrimmed cylinder, transport to time `t + s`), `cylEnds_row_le` (the ends
of the cylinder) and `cylJ_slow` (slow velocities).

Main declarations: `pairProb`, `sum_cylinder_prob_geom`, `sum_cylinder_prob_transfer`,
`sum_cylinder_prob`, `endpoint_prob_le`, `slow_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `m = (μ ⊗ μ){(z, z') | P z z'}`: the probability of a two-point test under the product law
`μ ⊗ μ` (rev3 L2089-2090; B.6.4). -/
noncomputable def pairProb (μ : Measure Phase) (P : Phase → Phase → Prop) : ℝ :=
  (μ.prod μ).real {p : Phase × Phase | P p.1 p.2}

/-- The probability of a two-point test is at most a uniform bound on its rows (auxiliary). -/
theorem visitRef_pairProb_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → Prop} (hP : MeasurableSet {p : Phase × Phase | P p.1 p.2}) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hrow : ∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ) :
    pairProb μ P ≤ ρ := by
  unfold pairProb
  rw [Measure.real, Measure.prod_apply hP]
  refine ENNReal.toReal_le_of_le_ofReal hρ ?_
  calc ∫⁻ z, μ (Prod.mk z ⁻¹' {p : Phase × Phase | P p.1 p.2}) ∂μ
      ≤ ∫⁻ _z, ENNReal.ofReal ρ ∂μ := lintegral_mono fun z => hrow z
    _ = ENNReal.ofReal ρ := by simp

/-- **Part A of `sum_cylinder_prob`: the geometric computation** (rev3 L2089-2111, R3.6.4; B.6.4):
with `g = referenceDensity ϕ Cg W fin φ N` and `J_g(t) = ∫∫ |u| g_t(x,v) g_t(x,v')`,
`|∑_k m_k^σ - π ε² ∫_a^b J_g(t) dt| ≤ C ε² d_*`.

Informal proof (the paper's): at the start `t_k` of a subinterval of length `l_k`, for fixed
`(x, v, v')` the `x'`-section of the cylinder test (`y = x - x'`, `u = v - v'`) is the solid cylinder
`{|y_⊥| ≤ ε + σ C₂ H η, -σ b(u) ≤ s_* ≤ l + σ b(u)}` of volume
`π (ε + σ C₂ H η)² (l + 2σ b(u)) |u|` (empty if negative). Replace `g_{t_k}(x', v')` by
`g_{t_k}(x, v')` on this cylinder (diameter `≲ |u| (l + b) + ε`; Lipschitz `|∇_x g| ≤ C W`, with
`W(·, v')` Harnack-comparable on unit balls). After summing the `≲ h₀/H` intervals and integrating
in `(x, v, v')` against `|u| W W` (finite by `eq:flux`, `eq:weight`): `(ε + σC₂Hη)²/ε² - 1 =
O(Hη/ε) = O(d_*)`; the `b(u)` term gives `C₂ (Hη + εη/|u|)`, whose `u`-integral against the
density converges (`1/|u|` is locally integrable in `ℝ³`), totalling `O(η h₀ + η²/d_*) = O(d_*)`
(as `η ≤ d_*`, `εη/H = η²/d_*`); freezing the density costs `O(H)`; and
`∑_k l_k J_g(t_k) = ∫_a^b J_g + O(H)` by the time-Lipschitz bound `g_t ≍ g_{t_k}` with the
transported weights. Risk: H (many small estimates, no new idea).

Lean proof (`SumProbGeomAux.lean`, the paper's route of L2098-2104 rather than freezing at `t_k`):
`cylGeom_large` (for `N ≥ N₀`: one subinterval by `cylGeom_interval`, the transport of both
densities to time `t + s` giving `π r² ∫_t^{t+l} J` exactly up to `O(r²(l + r))·flux`, then summing
over the partition) and `cylGeom_small` (crude bound for `N < N₀`). -/
theorem sum_cylinder_prob_geom :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ h₀ : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
    ∀ σ ∈ ({1, -1} : Set ℝ),
      |(∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
              (partitionStart a (visitStep β κ N) k))
            (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
              (partitionLen a b (visitStep β κ N) k))) -
        Real.pi * cutoffScale β N ^ 2 * ∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
          ‖q.2.1 - q.2.2‖ * referenceDensity ϕ Cg W fin φ N t (q.1, q.2.1) *
            referenceDensity ϕ Cg W fin φ N t (q.1, q.2.2)| ≤
      C * cutoffScale β N ^ 2 * dStar β κ N := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨N₀, CL, hL⟩ := cylGeom_large ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨CS, hS⟩ := cylGeom_small ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hh₀ N₀
  refine ⟨max CL CS, fun f φ hsol N hN a b ha hab hb hlen σ hσ => ?_⟩
  have hεd : 0 ≤ cutoffScale β N ^ 2 * dStar β κ N := by
    obtain ⟨-, -, hd, -⟩ := cylKin_scales hD.beta_mem hD.kappa_mem (by omega : 1 ≤ N)
    positivity
  have hJ : (∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
      ‖q.2.1 - q.2.2‖ * referenceDensity ϕ Cg W fin φ N t (q.1, q.2.1) *
        referenceDensity ϕ Cg W fin φ N t (q.1, q.2.2)) =
      ∫ t in Set.Icc a b, cylJ (referenceDensity ϕ Cg W fin φ N) 0 t := by
    simp only [cylJ_zero]
  have hP : ∀ t (P : Phase → Phase → Prop),
      pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) P =
        cylPairProb (referenceDensity ϕ Cg W fin φ N) t P := fun _ _ => rfl
  simp only [hP]
  rw [hJ]
  rcases le_or_gt N₀ N with h | h
  · refine (hL f φ hsol N hN h a b ha hab hb hlen σ hσ).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hεd
  · refine (hS f φ hsol N hN h.le a b ha hab hb hlen σ hσ).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hεd

/-- **Leaf B of `sum_cylinder_prob`: from `g` to `f`** (rev3 L2102-2104, R3.6.4; B.6.4): with `h = 1/N`,
`|g_t - f_t| ≤ C h W_t` and `f_t ≤ C W_t`, so
`|∫_I ∫∫ |u| g_t g_t - ∫_I ∫∫ |u| f_t f_t| ≤ C N^{-1}` for `I = [a, b] ⊆ [0, T]`.

Informal proof: `|g g' - f f'| ≤ |g - f| g' + f |g' - f'| ≤ C h W_t (g' + f') ≲ h W_t W_t'` (using
`g, f ≤ C W_t`); integrate with `eq:flux` (`flux_finite`, finite on `[0, T]`), constant independent of
`N`. Risk: M (Bochner integral bookkeeping on `Icc a b × ℝ⁹`). -/
theorem sum_cylinder_prob_transfer :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      |(∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
          ‖q.2.1 - q.2.2‖ * referenceDensity ϕ Cg W fin φ N t (q.1, q.2.1) *
            referenceDensity ϕ Cg W fin φ N t (q.1, q.2.2)) -
        ∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
          ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)| ≤ C * (N : ℝ)⁻¹ := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cb, Cσ, Csα, hrb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨Cv, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  obtain ⟨Cw, hCw, hW⟩ := weight_bound ω hD.sign T hD.time_pos W n fin hD.datum
  have hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W t q) < ⊤ := flux_free_lintegral_lt_top hD.datum hD.time_pos
  have hWc : Continuous W := hD.datum.W_contDiff.continuous
  have hWp := hD.datum.W_pos
  have hΦint := visitFluxFree_integrable hWc hWp hfin
  set P0 : ℝ := ∫ p, visitFluxFree W p.1 p.2
    ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume : Measure (Pos × Pos × Pos))) with hP0
  have hP00 : 0 ≤ P0 := integral_nonneg fun p => visitFluxFree_nonneg hWp _ _
  set K : ℝ := |Cb| * (|Cb| + |Cv|) * Cw ^ 2 with hK
  set K2 : ℝ := (|Cb| + |Cv|) ^ 2 * Cw ^ 2 with hK2
  refine ⟨K * P0, fun f φ hsol N hN a b ha hab hb => ?_⟩
  have hf := hsol.solution
  have hf0 := hsol.initial
  have hφ := hsol.characteristic
  obtain ⟨hgc, -, hg3⟩ := hrb f hf hf0 φ hφ N hN
  have hVB := hV f hf hf0 φ hφ
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set G : ℝ → Pos × Pos × Pos → ℝ := fun t q =>
    ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) with hG
  set F : ℝ → Pos × Pos × Pos → ℝ := fun t q =>
    ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) with hF
  have hGc : Continuous (fun p : ℝ × (Pos × Pos × Pos) => G p.1 p.2) := by
    have hgc' := hgc.continuous
    simp only [hG]
    fun_prop
  have hFc : Continuous (fun p : ℝ × (Pos × Pos × Pos) => F p.1 p.2) := by
    have hfc := hf.contDiff.continuous
    simp only [hF]
    fun_prop
  -- pointwise bounds
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q : Pos × Pos × Pos,
      ‖G t q - F t q‖ ≤ (K * (N : ℝ)⁻¹) * visitFluxFree W t q ∧ ‖G t q‖ ≤ K2 * visitFluxFree W t q ∧
      ‖F t q‖ ≤ K2 * visitFluxFree W t q := by
    intro t ht q
    have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨-, hpos, -, -, -, hdiff, hbd, -⟩ := hg3 t ht'
    have hn := norm_nonneg (q.2.1 - q.2.2)
    have key : ∀ x v : Pos, (|g t (x, v) - f t (x, v)| ≤
          |Cb| * (N : ℝ)⁻¹ * (Cw * W (x - t • v, v))) ∧
        (0 ≤ f t (x, v)) ∧ (0 ≤ g t (x, v)) ∧
        (g t (x, v) ≤ |Cb| * (Cw * W (x - t • v, v))) ∧
        (f t (x, v) ≤ |Cv| * (Cw * W (x - t • v, v))) := by
      intro x v
      obtain ⟨-, w1, -⟩ := hW f hf hf0 φ hφ t ht' x v
      have hw := hD.datum.W_pos (x - t • v, v)
      have hwt := hD.datum.W_pos (φ 0 t (x, v))
      have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have d1 := hdiff (x, v)
      have b1 := hbd (x, v)
      have g0 := hpos (x, v)
      have f0 := hf.nonneg t (x, v)
      have vf := hVB.f_le t ht' (x, v)
      unfold transportedWeight at d1 b1
      have n1 := norm_nonneg (score g t (x, v))
      have n2 := norm_nonneg (fderiv ℝ (g t) (x, v))
      have n3 : 0 ≤ g t (x, v) * ‖score g t (x, v)‖ ^ 2 := by positivity
      refine ⟨?_, f0, g0.le, ?_, ?_⟩
      · refine d1.trans ?_
        calc Cb * (N : ℝ)⁻¹ * W (φ 0 t (x, v)) ≤ |Cb| * (N : ℝ)⁻¹ * W (φ 0 t (x, v)) := by
              gcongr; exact le_abs_self _
          _ ≤ |Cb| * (N : ℝ)⁻¹ * (Cw * W (x - t • v, v)) := by gcongr
      · calc g t (x, v) ≤ Cb * W (φ 0 t (x, v)) := by linarith
          _ ≤ |Cb| * W (φ 0 t (x, v)) := by gcongr; exact le_abs_self _
          _ ≤ |Cb| * (Cw * W (x - t • v, v)) := by gcongr
      · calc f t (x, v) ≤ Cv * W (φ 0 t (x, v)) := vf
          _ ≤ |Cv| * W (φ 0 t (x, v)) := by gcongr; exact le_abs_self _
          _ ≤ |Cv| * (Cw * W (x - t • v, v)) := by gcongr
    obtain ⟨d1, hf1, hg1, gb1, fb1⟩ := key q.1 q.2.1
    obtain ⟨d2, hf2, hg2, gb2, fb2⟩ := key q.1 q.2.2
    have hw1 := hD.datum.W_pos (q.1 - t • q.2.1, q.2.1)
    have hw2 := hD.datum.W_pos (q.1 - t • q.2.2, q.2.2)
    have hΦ : visitFluxFree W t q = ‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
        W (q.1 - t • q.2.2, q.2.2) := rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hΦ]
    have hCb0 := abs_nonneg Cb
    have hCv0 := abs_nonneg Cv
    have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hCw0 := hCw.le
    have hGt : G t q = ‖q.2.1 - q.2.2‖ * g t (q.1, q.2.1) * g t (q.1, q.2.2) := rfl
    have hFt : F t q = ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) := rfl
    set a := W (q.1 - t • q.2.1, q.2.1) with ha
    set b' := W (q.1 - t • q.2.2, q.2.2) with hb'
    set u := ‖q.2.1 - q.2.2‖ with hu
    set g1 := g t (q.1, q.2.1)
    set g2 := g t (q.1, q.2.2)
    set f1 := f t (q.1, q.2.1)
    set f2 := f t (q.1, q.2.2)
    refine ⟨?_, ?_, ?_⟩
    · have e : G t q - F t q = u * ((g1 - f1) * g2 + f1 * (g2 - f2)) := by
        rw [hGt, hFt]; ring
      rw [e, abs_mul, abs_of_nonneg hn]
      have h1 : |(g1 - f1) * g2 + f1 * (g2 - f2)| ≤
          |Cb| * (N : ℝ)⁻¹ * (Cw * a) * (|Cb| * (Cw * b')) +
            |Cv| * (Cw * a) * (|Cb| * (N : ℝ)⁻¹ * (Cw * b')) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg hg2]
          exact mul_le_mul d1 gb2 hg2 (by positivity)
        · rw [abs_mul, abs_of_nonneg hf1]
          exact mul_le_mul fb1 d2 (abs_nonneg _) (by positivity)
      calc u * |(g1 - f1) * g2 + f1 * (g2 - f2)|
          ≤ u * (|Cb| * (N : ℝ)⁻¹ * (Cw * a) * (|Cb| * (Cw * b')) +
            |Cv| * (Cw * a) * (|Cb| * (N : ℝ)⁻¹ * (Cw * b'))) := by gcongr
        _ = (K * (N : ℝ)⁻¹) * (u * a * b') := by rw [hK]; ring
    · rw [hGt, abs_of_nonneg (by positivity)]
      calc u * g1 * g2 ≤ u * (|Cb| * (Cw * a)) * (|Cb| * (Cw * b')) := by gcongr
        _ ≤ u * ((|Cb| + |Cv|) * (Cw * a)) * ((|Cb| + |Cv|) * (Cw * b')) := by gcongr <;> linarith
        _ = K2 * (u * a * b') := by rw [hK2]; ring
    · rw [hFt, abs_of_nonneg (by positivity)]
      calc u * f1 * f2 ≤ u * (|Cv| * (Cw * a)) * (|Cv| * (Cw * b')) := by gcongr
        _ ≤ u * ((|Cb| + |Cv|) * (Cw * a)) * ((|Cb| + |Cv|) * (Cw * b')) := by gcongr <;> linarith
        _ = K2 * (u * a * b') := by rw [hK2]; ring
  have hI : Set.Icc a b ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc ha hb
  have hμ : (volume.restrict (Set.Icc a b)).prod (volume : Measure (Pos × Pos × Pos)) ≤
      (volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume : Measure (Pos × Pos × Pos)) :=
    Measure.prod_mono (Measure.restrict_mono hI le_rfl) le_rfl
  have hGi := (visitFluxFree_integrable_of_le hWc hWp hfin hGc.aestronglyMeasurable
    (K := K2) (fun t ht q => (hpt t ht q).2.1)).mono_measure hμ
  have hFi := (visitFluxFree_integrable_of_le hWc hWp hfin hFc.aestronglyMeasurable
    (K := K2) (fun t ht q => (hpt t ht q).2.2)).mono_measure hμ
  have hΦi := hΦint.mono_measure hμ
  show |(∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos, G t q) -
      ∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos, F t q| ≤ _
  rw [← integral_prod (fun p : ℝ × (Pos × Pos × Pos) => G p.1 p.2) hGi,
    ← integral_prod (fun p : ℝ × (Pos × Pos × Pos) => F p.1 p.2) hFi,
    ← integral_sub hGi hFi, ← Real.norm_eq_abs]
  have hNi : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Icc a b)).prod
      (volume : Measure (Pos × Pos × Pos))), p.1 ∈ Set.Icc (0 : ℝ) T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
      fun p hp => hI hp
  refine (norm_integral_le_of_norm_le (hΦi.const_mul (K * (N : ℝ)⁻¹)) ?_).trans ?_
  · filter_upwards [hmem] with p hp
    exact (hpt p.1 hp p.2).1
  · rw [integral_const_mul]
    calc K * (N : ℝ)⁻¹ * ∫ p, visitFluxFree W p.1 p.2
          ∂((volume.restrict (Set.Icc a b)).prod (volume : Measure (Pos × Pos × Pos)))
        ≤ K * (N : ℝ)⁻¹ * P0 := by
          gcongr
          exact integral_mono_measure hμ (ae_of_all _ fun p => visitFluxFree_nonneg hWp _ _) hΦint
      _ = K * P0 * (N : ℝ)⁻¹ := by ring

/-- **Sum of the cylinder probabilities** (rev3 L2089-2111, R3.6.4; B.6.4):
`∑_j m_j = 2 ε² (𝒜(I) + O_D(d_*))` for both the upper and the lower tests. -/
theorem sum_cylinder_prob :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ h₀ : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
    ∀ σ ∈ ({1, -1} : Set ℝ),
      |(∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
              (partitionStart a (visitStep β κ N) k))
            (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
              (partitionLen a b (visitStep β κ N) k))) -
        2 * cutoffScale β N ^ 2 * collisionRate f (Set.Icc a b)| ≤
      C * cutoffScale β N ^ 2 * dStar β κ N := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨CA, hA⟩ := sum_cylinder_prob_geom ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨CB, hB⟩ := sum_cylinder_prob_transfer ω T β c κ W n fin ϕ Cg hD
  refine ⟨CA + Real.pi * |CB|, fun f φ hsol N hN a b ha hab hb hlen σ hσ => ?_⟩
  have hA' := hA f φ hsol N hN a b ha hab hb hlen σ hσ
  have hB' := hB f φ hsol N hN a b ha hab hb
  have hε2 : 0 ≤ cutoffScale β N ^ 2 := by positivity
  have hdinv := visitPar_inv_le_dStar hD.beta_mem hD.kappa_mem.1 (N := N) (by omega)
  unfold collisionRate
  set Jg := ∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
    ‖q.2.1 - q.2.2‖ * referenceDensity ϕ Cg W fin φ N t (q.1, q.2.1) *
      referenceDensity ϕ Cg W fin φ N t (q.1, q.2.2) with hJg
  set Jf := ∫ t in Set.Icc a b, ∫ q : Pos × Pos × Pos,
    ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) with hJf
  set S := ∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
    pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
      (partitionStart a (visitStep β κ N) k))
      (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
        (partitionLen a b (visitStep β κ N) k)) with hS
  have e : S - 2 * cutoffScale β N ^ 2 * (Real.pi / 2 * Jf) =
      (S - Real.pi * cutoffScale β N ^ 2 * Jg) +
        Real.pi * cutoffScale β N ^ 2 * (Jg - Jf) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |Real.pi * cutoffScale β N ^ 2 * (Jg - Jf)| ≤
      Real.pi * |CB| * cutoffScale β N ^ 2 * dStar β κ N := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * cutoffScale β N ^ 2)]
    have : |Jg - Jf| ≤ |CB| * dStar β κ N :=
      hB'.trans (by
        calc CB * (N : ℝ)⁻¹ ≤ |CB| * (N : ℝ)⁻¹ := by gcongr; exact le_abs_self _
          _ ≤ |CB| * dStar β κ N := by gcongr)
    calc Real.pi * cutoffScale β N ^ 2 * |Jg - Jf|
        ≤ Real.pi * cutoffScale β N ^ 2 * (|CB| * dStar β κ N) := by gcongr
      _ = _ := by ring
  calc _ ≤ CA * cutoffScale β N ^ 2 * dStar β κ N +
        Real.pi * |CB| * cutoffScale β N ^ 2 * dStar β κ N := add_le_add hA' h1
    _ = _ := by ring

/-- Row bound for the endpoint test (rev3 L2105-2106; auxiliary to B.6.4, B.6.5): for every
`z`, `μ_s{z' : |x - x'| ≤ ε} ≤ C ε³`. -/
theorem endpoint_row_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s
          {z' | endpointTest (cutoffScale β N) z z'} ≤
        ENNReal.ofReal (C * cutoffScale β N ^ 3) := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  have hint : Integrable (fun v : Pos => K * angleBr v ^ (-n)) :=
    (vpLong_integrable_angleBr_rpow_neg hD.datum.n_gt).const_mul K
  have hang : ∀ v : Pos, 0 ≤ angleBr v ^ (-n) := fun v => by unfold angleBr; positivity
  set I : ℝ := ∫ v : Pos, K * angleBr v ^ (-n) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => mul_nonneg hK.le (hang v)
  set Vb : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hVb
  refine ⟨Vb * I, by positivity, fun f φ hsol N hN s hs z => ?_⟩
  obtain ⟨hprob, hg⟩ := hb f φ hsol N hN s hs
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hlin : ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun v => mul_nonneg hK.le (hang v))).symm
  have hS : {z' : Phase | endpointTest (cutoffScale β N) z z'} =
      Metric.closedBall z.1 (cutoffScale β N) ×ˢ Set.univ := by
    ext z'
    simp only [endpointTest, Set.mem_ofPred_eq, Set.mem_prod, Metric.mem_closedBall,
      Set.mem_univ, and_true, dist_comm, dist_eq_norm]
  rw [hS]
  unfold vlasovMeasure
  refine (visitRef_box_le (fun z' => (hg z').2) Metric.isClosed_closedBall.measurableSet
    MeasurableSet.univ).trans ?_
  rw [visitRef_vol_closedBall _ hε, Measure.restrict_univ, hlin,
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-- Measurability of the endpoint test (auxiliary). -/
theorem endpointTest_measurableSet (ε : ℝ) :
    MeasurableSet {p : Phase × Phase | endpointTest ε p.1 p.2} := by
  unfold endpointTest
  exact measurableSet_le (by fun_prop) measurable_const

/-- **Endpoint tests** (rev3 L2105-2106, R3.6.4; B.6.4): the test `|y| ≤ ε` at a time `s ∈ [0, T]`
has probability `O(ε³)` under the product reference law. -/
theorem endpoint_prob_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          (endpointTest (cutoffScale β N)) ≤ C * cutoffScale β N ^ 3 := by
  intro ω T β c κ W n fin ϕ Cg hD
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨C, hC, hrow⟩ := endpoint_row_le ω T β c κ W n fin ϕ Cg hD
  refine ⟨C, fun f φ hsol N hN s hs => ?_⟩
  haveI := (hb f φ hsol N hN s hs).1
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  exact visitRef_pairProb_le (endpointTest_measurableSet _) (by positivity)
    (hrow f φ hsol N hN s hs)

/-- Row bound for the slow test (rev3 L2105-2107; auxiliary to B.6.4, B.6.5): for every `z`,
`μ_s{z' : |y| ≤ C₃ ε, |u| < C₁ η} ≤ C ε³ η³`. -/
theorem slow_row_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₃ : ℝ, 0 < C₁ → 0 < C₃ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s
          {z' | slowTest C₁ C₃ (etaScale β N) (cutoffScale β N) z z'} ≤
        ENNReal.ofReal (C * cutoffScale β N ^ 3 * etaScale β N ^ 3) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  set Vb : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hVb
  refine ⟨K * (Vb * Vb) * (C₃ ^ 3 * C₁ ^ 3), by positivity, fun f φ hsol N hN s hs z => ?_⟩
  obtain ⟨hprob, hg⟩ := hb f φ hsol N hN s hs
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hη : 0 ≤ etaScale β N := by unfold etaScale; positivity
  have hang1 : ∀ v : Pos, angleBr v ^ (-n) ≤ 1 := fun v => by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · unfold angleBr
      rw [Real.one_le_sqrt]; nlinarith [norm_nonneg v]
    · linarith [hD.datum.n_gt]
  have hS : {z' : Phase | slowTest C₁ C₃ (etaScale β N) (cutoffScale β N) z z'} =
      Metric.closedBall z.1 (C₃ * cutoffScale β N) ×ˢ Metric.ball z.2 (C₁ * etaScale β N) := by
    ext z'
    simp only [slowTest, Set.mem_ofPred_eq, Set.mem_prod, Metric.mem_closedBall,
      Metric.mem_ball, dist_comm, dist_eq_norm]
  rw [hS]
  unfold vlasovMeasure
  refine (visitRef_box_le (fun z' => (hg z').2) Metric.isClosed_closedBall.measurableSet
    Metric.isOpen_ball.measurableSet).trans ?_
  have h1 : ∫⁻ v in Metric.ball z.2 (C₁ * etaScale β N),
      ENNReal.ofReal (K * angleBr v ^ (-n)) ≤
      ∫⁻ v in Metric.ball z.2 (C₁ * etaScale β N), ENNReal.ofReal K := by
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    have := hang1 v
    nlinarith
  refine (mul_le_mul' le_rfl h1).trans ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    visitRef_vol_closedBall z.1 (r := C₃ * cutoffScale β N) (by positivity),
    visitRef_vol_ball z.2 (r := C₁ * etaScale β N) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1
  ring

/-- Measurability of the slow test (auxiliary). -/
theorem slowTest_measurableSet (C₁ C₃ η ε : ℝ) :
    MeasurableSet {p : Phase × Phase | slowTest C₁ C₃ η ε p.1 p.2} := by
  unfold slowTest
  have h1 : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ C₃ * ε} :=
    measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {p : Phase × Phase | ‖p.1.2 - p.2.2‖ < C₁ * η} :=
    measurableSet_lt (by fun_prop) measurable_const
  exact h1.inter h2

/-- **Slow tests** (rev3 L2105-2107, R3.6.4; B.6.4): the test `|y| ≤ C₃ ε`, `|u| < C₁ η` at a time
`s ∈ [0, T]` has probability `O(ε³ η³)` under the product reference law. -/
theorem slow_prob_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₃ : ℝ, 0 < C₁ → 0 < C₃ → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)) ≤
        C * cutoffScale β N ^ 3 * etaScale β N ^ 3 := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨C, hC, hrow⟩ := slow_row_le ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃
  refine ⟨C, fun f φ hsol N hN s hs => ?_⟩
  haveI := (hb f φ hsol N hN s hs).1
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hη : 0 ≤ etaScale β N := by unfold etaScale; positivity
  exact visitRef_pairProb_le (slowTest_measurableSet _ _ _ _) (by positivity)
    (hrow f φ hsol N hN s hs)

end CoulombCutoff
