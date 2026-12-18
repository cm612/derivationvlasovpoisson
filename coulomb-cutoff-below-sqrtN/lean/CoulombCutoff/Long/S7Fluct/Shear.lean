module

public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Infra.Fluct.GaussianProcess
public import CoulombCutoff.Long.S7Fluct.ShearAux
public import CoulombCutoff.Long.S7Fluct.RegularityAux
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The sheared linearised fluctuation `𝒴^♯_N` and undoing the shear (rev3 §7)

Realises the sheared coordinates of the proof of Theorem 4 (rev3 L2254-2259: "Let us work in the
coordinates `S_t(x,v) := (x - tv, v)` to avoid any moment assumption. By Fourier transformation and
density these shears act continuously on `H^{-r}` with uniformly bounded norms on `[0,T]`. Write
`Z^♯(t,ξ), Y^♯(t,ξ)` for the pairings with `φ_{t,ξ}(z) := e^{-iξ·S_t(z)}`") and the last step
("undoing the shear proves the convergence", L2314-2315); node B.7.7, G46.

Lean form. Since `ξ·S_t(z) = ⟨S_tᵀ ξ, z⟩` with `S_tᵀ ξ = (ξ_x, ξ_v - t ξ_x) = vShear (-t) id ξ`,
the pairing of `𝒴_N(t)` with `φ_{t,ξ}` is the Fourier transform of `𝒴_N(t)` at `S_tᵀ ξ`:
* `shearLinFluctFourier f b t Z₀ ξ = Y^♯(t, ξ) = linFluctFourier f b t Z₀ (vShear (-t) id ξ)`;
* `shearLinFluctElement r f b t Z₀ : HNeg r`, the sheared field `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)`
  (junk value `0` off `L²`), and `shearLinFluctPath`, its path in `C([0,T], H^{-r})` (junk value
  `0` if not continuous);
* `hNegVShear r h u`: `û ↦ û ∘ vShear h id` on `HNeg r` (junk value `0` off `L²`), i.e. the
  push-forward by `S_{-h}`; `hNegVShear r t` undoes the shear at time `t`;
* `unshearPath r T x = (t ↦ hNegVShear r t (x t))` on `C([0,T], H^{-r})` (junk value `0` if not
  continuous).
Claims:
* `hNegVShear_clm`: `hNegVShear r h` is a bounded operator of norm `≤ (1 + |h|)^r` (`r ≥ 0`;
  the operator of `shear_continuous_on_HNeg`, B.I7.1);
* `exists_unshear_clm`: `unshearPath r T` is a continuous linear map on `C([0,T], H^{-r})` (uniform
  bounds and strong continuity of `h ↦ hNegVShear r h` on the compact set `x([0,T])`);
* `linFluctElement_eq_hNegVShear`: `𝒴_N(t) = hNegVShear r t 𝒴^♯_N(t)` and
  `𝒴^♯_N(t) = hNegVShear r (-t) 𝒴_N(t)` (for `r > 3` both Fourier transforms are bounded, hence in
  `L²((1+|ξ|²)^{-r})`);
* (in `Convergence.lean`, where `linFluctPath` is defined) `linFluctPath_eq_unshearPath`;
* `measurable_linFluctElement`, `measurable_shearLinFluctPath`: the fields are measurable (indeed
  continuous) functions of the initial sample.

Differs from the paper: the paper's `Y^♯` is written through pairings; here it is an element of
`HNeg r` given by its Fourier transform, as `𝒴_N` in B.1.13. The `σ`-algebra of
`C([0,T], H^{-r})` is the Borel one (A.S5.11), registered here as a `BorelSpace`.

Continuity (B.7.7): `continuous_hNegVShear_apply` (strong continuity of the shear, by density of
continuous compactly supported functions), `continuous_shearLinFluctElement_joint` (`(Z₀, t) ↦
𝒴^♯_N(t)` jointly continuous: the Lipschitz estimate `adjoint_shear_lipschitz` of rev3 L2266-2268
for each frequency and dominated convergence on the Fourier side), whence
`continuous_shearLinFluctPath_config`.

Main declarations: `shearLinFluctFourier`, `shearLinFluctElement`, `shearLinFluctPath`,
`hNegVShear`, `unshearPath`, `hNegVShear_clm`, `exists_unshear_clm`,
`continuous_hNegVShear_apply`, `continuous_shearLinFluctElement_joint`,
`linFluctElement_eq_hNegVShear`, `measurable_linFluctElement`,
`measurable_shearLinFluctPath`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The Borel `σ`-algebra of `C([0,T], H^{-r})` (A.S5.11) is a `BorelSpace` (B.7.7). -/
instance hNegPathBorelSpace (r T : ℝ) : BorelSpace C(Set.Icc (0 : ℝ) T, HNeg r) := ⟨rfl⟩

/-- `Y^♯(t, ξ) = ⟨𝒴_N(t), e^{-iξ·S_t(·)}⟩ = 𝒴̂_N(t)(S_tᵀ ξ)`, `S_tᵀ ξ = (ξ_x, ξ_v - t ξ_x)`
(rev3 L2254-2259; B.7.7). -/
noncomputable def shearLinFluctFourier (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z₀ : Config N) (ξ : Phase) : ℂ :=
  linFluctFourier f b t Z₀ (vShear (-t) id ξ)

/-- The sheared field `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)` in `H^{-r}` (rev3 L2254-2259; B.7.7), junk value
`0` if its Fourier transform is not in `L²((1 + |ξ|²)^{-r} dξ)`. -/
noncomputable def shearLinFluctElement (r : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z₀ : Config N) : HNeg r :=
  open scoped Classical in
  if h : MemLp (shearLinFluctFourier f b t Z₀) 2 (hNegWeight r) then h.toLp _ else 0

/-- The path `t ↦ 𝒴^♯_N(t)` in `C([0,T], H^{-r})` (B.7.7; junk value `0` if not continuous). -/
noncomputable def shearLinFluctPath (r T : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) {N : ℕ} (Z₀ : Config N) :
    C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) then
    ⟨_, h⟩ else 0

/-- The shear on `H^{-r}` on the Fourier side, `û ↦ û ∘ vShear h id`,
`(ξ_x, ξ_v) ↦ (ξ_x, ξ_v + h ξ_x)`: the push-forward by `S_{-h}` (rev3 L2254-2257; B.7.7), junk
value `0` off `L²`. -/
noncomputable def hNegVShear (r h : ℝ) (u : HNeg r) : HNeg r :=
  open scoped Classical in
  if hu : MemLp (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) then hu.toLp _
  else 0

/-- Undoing the shear on paths, `x ↦ (t ↦ (S_t^{-1})_# x(t))` (rev3 L2314-2315; B.7.7), junk value
`0` if the result is not continuous. -/
noncomputable def unshearPath (r T : ℝ) (x : C(Set.Icc (0 : ℝ) T, HNeg r)) :
    C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => hNegVShear r (t : ℝ) (x t)) then ⟨_, h⟩ else 0

/-- For `r ≥ 0` the composite `u ∘ vShear h id` of `u ∈ HNeg r` is in `L²` of the weight. -/
theorem memLp_comp_vShear {r : ℝ} (hr : 0 ≤ r) (h : ℝ) (u : HNeg r) :
    MemLp (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) := by
  have h2 : eLpNorm (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) < ⊤ :=
    lt_of_le_of_lt (eLpNorm_comp_vShear_le hr h u)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 h2

/-- `hNegVShear` is a.e. the composition with the shear for `r ≥ 0`. -/
theorem hNegVShear_coeFn {r : ℝ} (hr : 0 ≤ r) (h : ℝ) (u : HNeg r) :
    (hNegVShear r h u : Phase → ℂ) =ᵐ[hNegWeight r] fun ξ => (u : Phase → ℂ) (vShear h id ξ) := by
  unfold hNegVShear
  rw [dif_pos (memLp_comp_vShear hr h u)]
  exact MemLp.coeFn_toLp _

/-- rev3 L2255-2257 (B.7.7, B.I7.1): the shear is a bounded operator on `H^{-r}`, `r ≥ 0`, of
norm at most `(1 + |h|)^r`. -/
theorem hNegVShear_clm {r : ℝ} (hr : 0 ≤ r) (h : ℝ) :
    ∃ V : HNeg r →L[ℂ] HNeg r, (∀ u : HNeg r, V u = hNegVShear r h u) ∧ ‖V‖ ≤ (1 + |h|) ^ r := by
  have hK : 0 ≤ (1 + |h|) ^ r := by positivity
  let L : HNeg r →ₗ[ℂ] HNeg r :=
    { toFun := hNegVShear r h
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [hNegVShear_coeFn hr h (u + v), hNegVShear_coeFn hr h u,
          hNegVShear_coeFn hr h v, Lp.coeFn_add (hNegVShear r h u) (hNegVShear r h v),
          (quasiMeasurePreserving_vShear hr h).ae (Lp.coeFn_add u v)]
          with ξ h1 h2 h3 h4 h5
        rw [h4, h1]; simp only [Pi.add_apply] at h2 h3 ⊢; rw [h2, h3]; simpa using h5
      map_smul' := fun c u => by
        refine Lp.ext ?_
        filter_upwards [hNegVShear_coeFn hr h (c • u), hNegVShear_coeFn hr h u,
          Lp.coeFn_smul c (hNegVShear r h u),
          (quasiMeasurePreserving_vShear hr h).ae (Lp.coeFn_smul c u)]
          with ξ h1 h2 h3 h5
        rw [RingHom.id_apply, h3, h1]; simp only [Pi.smul_apply] at h2 h3 ⊢; rw [h2]; simpa using h5 }
  have hbd : ∀ u : HNeg r, ‖L u‖ ≤ (1 + |h|) ^ r * ‖u‖ := by
    intro u
    show ‖hNegVShear r h u‖ ≤ _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hNegVShear_coeFn hr h u)]
    have hfin : eLpNorm (u : Phase → ℂ) 2 (hNegWeight r) ≠ ⊤ := (Lp.eLpNorm_lt_top u).ne
    calc (eLpNorm (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r)).toReal
        ≤ (ENNReal.ofReal ((1 + |h|) ^ r) * eLpNorm (u : Phase → ℂ) 2 (hNegWeight r)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
            (eLpNorm_comp_vShear_le hr h u)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]
  refine ⟨L.mkContinuous _ hbd, fun u => rfl, ?_⟩
  exact LinearMap.mkContinuous_norm_le _ hK hbd

/-- The weight `(1 + |ξ|²)^{-r} dξ` is locally finite (continuous density; B.7.7 helper). -/
theorem isLocallyFiniteMeasure_hNegWeight (r : ℝ) : IsLocallyFiniteMeasure (hNegWeight r) :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    ((by unfold phaseNormSq; fun_prop : Continuous fun ξ : Phase => 1 + phaseNormSq ξ).rpow_const
      fun ξ => Or.inl (by unfold phaseNormSq; positivity))

/-- `‖vShear h id η‖ ≤ (1 + |h|) ‖η‖` for the sup norm of `Phase` (B.7.7 helper). -/
theorem norm_vShear_le (h : ℝ) (η : Phase) : ‖vShear h (id : Pos → Pos) η‖ ≤ (1 + |h|) * ‖η‖ := by
  rw [Prod.norm_def]
  simp only [vShear, id]
  have h1 := norm_fst_le η
  have h2 := norm_snd_le η
  refine max_le ?_ ?_
  · nlinarith [abs_nonneg h, norm_nonneg η]
  · calc ‖η.2 + h • η.1‖ ≤ ‖η.2‖ + |h| * ‖η.1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 + |h|) * ‖η‖ := by nlinarith [abs_nonneg h]

/-- **Strong continuity of the shear on continuous compactly supported elements** (B.7.7 helper):
for `g` continuous with compact support, `h ↦ g ∘ vShear h id` is continuous into `H^{-r}`
(dominated convergence; for `|h - h₀| < 1` the supports stay in the ball of radius
`(2 + |h₀|) R`, `supp g ⊆ B̄(0, R)`, of finite weight). -/
theorem continuous_hNegVShear_toLp {r : ℝ} (hr : 0 ≤ r) {g : Phase → ℂ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) (hg : MemLp g 2 (hNegWeight r)) :
    Continuous (fun h : ℝ => hNegVShear r h (hg.toLp g)) := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have := isLocallyFiniteMeasure_hNegWeight r
  have hvs : ∀ h : ℝ, Continuous (vShear h (id : Pos → Pos) : Phase → Phase) := fun h => by
    unfold vShear; fun_prop
  have hae : ∀ h, (hNegVShear r h (hg.toLp g) : Phase → ℂ) =ᵐ[hNegWeight r]
      fun ξ => g (vShear h id ξ) := by
    intro h
    filter_upwards [hNegVShear_coeFn hr h (hg.toLp g),
      (quasiMeasurePreserving_vShear hr h).ae (MemLp.coeFn_toLp hg)] with ξ h1 h2
    rw [h1]; exact h2
  obtain ⟨R0, hR0⟩ := hgs.isCompact.isBounded.subset_closedBall 0
  set R := max R0 0 with hRdef
  have hR : ∀ η, g η ≠ 0 → ‖η‖ ≤ R := fun η hη => by
    have := hR0 (subset_tsupport g hη)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hgs
  rw [continuous_iff_continuousAt]
  intro h0
  unfold ContinuousAt
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hform : ∀ h, eLpNorm (⇑(hNegVShear r h (hg.toLp g)) - ⇑(hNegVShear r h0 (hg.toLp g))) 2
      (hNegWeight r) = (∫⁻ ξ, ‖g (vShear h id ξ) - g (vShear h0 id ξ)‖ₑ ^ (2 : ℝ)
        ∂(hNegWeight r)) ^ (1 / (2 : ℝ)) := by
    intro h
    have hm : AEStronglyMeasurable ((fun ξ => g (vShear h id ξ)) - fun ξ => g (vShear h0 id ξ))
        (hNegWeight r) := ((hgc.comp (hvs h)).sub (hgc.comp (hvs h0))).aestronglyMeasurable
    rw [eLpNorm_congr_ae ((hae h).sub (hae h0)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
  simp_rw [hform]
  have h0' : (0 : ENNReal) = (∫⁻ _ : Phase, (0 : ENNReal) ∂(hNegWeight r)) ^ (1 / (2 : ℝ)) := by
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [h0']
  refine ((ENNReal.continuous_rpow_const).tendsto _).comp ?_
  set R' : ℝ := (2 + |h0|) * R with hR'
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun ξ => (Metric.closedBall (0 : Phase) R').indicator
      (fun _ => ENNReal.ofReal (2 * B) ^ (2 : ℝ)) ξ) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun h =>
      (((hgc.comp (hvs h)).sub (hgc.comp (hvs h0))).aestronglyMeasurable).eNorm.pow_const _
  · have hball : ∀ᶠ h in 𝓝 h0, h ∈ Metric.ball h0 1 := Metric.ball_mem_nhds _ one_pos
    filter_upwards [hball] with h hh
    refine ae_of_all _ fun ξ => ?_
    have hsupp : ∀ k : ℝ, |k| ≤ |h0| + 1 → g (vShear k id ξ) ≠ 0 → ‖ξ‖ ≤ R' := by
      intro k hk hne
      have h1 := hR _ hne
      have h2 := norm_vShear_le (-k) (vShear k id ξ)
      rw [vShear_neg_vShear, abs_neg] at h2
      have hR0' : 0 ≤ R := le_max_right _ _
      calc ‖ξ‖ ≤ (1 + |k|) * ‖vShear k id ξ‖ := h2
        _ ≤ (1 + |k|) * R := by gcongr
        _ ≤ (2 + |h0|) * R := mul_le_mul_of_nonneg_right (by linarith) hR0'
    have hk : |h| ≤ |h0| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hh
      have := abs_sub_abs_le_abs_sub h h0
      linarith
    by_cases hξ : ξ ∈ Metric.closedBall (0 : Phase) R'
    · rw [Set.indicator_of_mem hξ]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖g (vShear h id ξ) - g (vShear h0 id ξ)‖
          ≤ ‖g (vShear h id ξ)‖ + ‖g (vShear h0 id ξ)‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hB _) (hB _)
        _ = 2 * B := by ring
    · rw [Set.indicator_of_notMem hξ]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
      have e1 : g (vShear h id ξ) = 0 := by
        by_contra hne; exact absurd (hsupp h hk hne) (not_le.2 hξ)
      have e2 : g (vShear h0 id ξ) = 0 := by
        by_contra hne; exact absurd (hsupp h0 (by linarith) hne) (not_le.2 hξ)
      rw [e1, e2, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  · rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (isCompact_closedBall (0 : Phase) R').measure_lt_top.ne
  · refine ae_of_all _ fun ξ => ?_
    have hcont : Continuous fun h : ℝ => vShear h (id : Pos → Pos) ξ := by
      unfold vShear; fun_prop
    have h1 : Tendsto (fun h => g (vShear h id ξ) - g (vShear h0 id ξ)) (𝓝 h0) (𝓝 0) := by
      have := ((hgc.comp hcont).tendsto h0).sub_const (g (vShear h0 id ξ))
      simpa using this
    have h2 : Tendsto (fun h => ‖g (vShear h id ξ) - g (vShear h0 id ξ)‖ₑ) (𝓝 h0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℂ)).comp h1
    have h3 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h2
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3

/-- **Strong continuity of the shear group on `H^{-r}`** (rev3 L2255-2257, B.7.7): `h ↦ û ∘ vShear h id`
is continuous into `H^{-r}` for each `u ∈ H^{-r}`, `r ≥ 0`. Route: for `u` continuous and compactly
supported the map is continuous by dominated convergence (weight is integrable on the support, the
integrand is bounded by `‖u‖_∞² (1+|h|)^{2r}`-controlled weights); such `u` are dense in the weighted
`L²` (finite-on-compacts Radon measure) and `‖hNegVShear r h‖ ≤ (1+|h|)^r` is locally uniform in
`h` (`hNegVShear_clm`), so an `ε/3` argument closes it (density:
`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, the weight being locally finite; continuity on the
dense class: `continuous_hNegVShear_toLp`). -/
theorem continuous_hNegVShear_apply {r : ℝ} (hr : 0 ≤ r) (u : HNeg r) :
    Continuous (fun h : ℝ => hNegVShear r h u) := by
  have := isLocallyFiniteMeasure_hNegWeight r
  choose V hV hVn using fun h : ℝ => hNegVShear_clm hr h
  rw [Metric.continuous_iff]
  intro h0 ε hε
  set K : ℝ := (1 + (|h0| + 1)) ^ r + 1 with hKdef
  have hK0 : 0 < K := by positivity
  have hεK : 0 < ε / (4 * K) := by positivity
  obtain ⟨g, hgs, hgε, hgc, hgm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ENNReal) ≠ ⊤) (ε := ENNReal.ofReal (ε / (4 * K)))
    (by simpa using hεK)
  set G : HNeg r := hgm.toLp g with hG
  have huG : ‖u - G‖ ≤ ε / (4 * K) := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal hεK.le ?_
    rw [eLpNorm_congr_ae ((Lp.coeFn_sub u G).trans
      (EventuallyEq.sub (EventuallyEq.refl _ _) (MemLp.coeFn_toLp hgm)))]
    exact hgε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 (continuous_hNegVShear_toLp hr hgc hgs hgm) h0
    (ε / 4) (by positivity)
  have hVK : ∀ h : ℝ, |h - h0| < 1 → ‖V h‖ ≤ K := by
    intro h hh
    refine (hVn h).trans ?_
    have habs : |h| ≤ |h0| + 1 := by
      have := abs_sub_abs_le_abs_sub h h0
      linarith
    have : (1 + |h|) ^ r ≤ (1 + (|h0| + 1)) ^ r :=
      Real.rpow_le_rpow (by positivity) (by linarith) hr
    linarith
  refine ⟨min δ 1, lt_min hδ one_pos, fun h hh => ?_⟩
  have hh1 : |h - h0| < 1 := by
    rw [← Real.dist_eq]; exact hh.trans_le (min_le_right _ _)
  have hhδ : dist h h0 < δ := hh.trans_le (min_le_left _ _)
  have a1 := hd h hhδ
  rw [dist_eq_norm] at a1 ⊢
  have heq : hNegVShear r h u - hNegVShear r h0 u =
      V h (u - G) + (hNegVShear r h G - hNegVShear r h0 G) + V h0 (G - u) := by
    rw [← hV h, ← hV h, ← hV h0, ← hV h0, map_sub, map_sub]; abel
  rw [heq]
  have hn1 : ‖V h (u - G)‖ ≤ K * (ε / (4 * K)) :=
    (V h).le_of_opNorm_le_of_le (hVK h hh1) huG
  have hn2 : ‖V h0 (G - u)‖ ≤ K * (ε / (4 * K)) :=
    (V h0).le_of_opNorm_le_of_le (hVK h0 (by simp)) (by rw [norm_sub_rev]; exact huG)
  have hKε : K * (ε / (4 * K)) = ε / 4 := by field_simp
  calc ‖V h (u - G) + (hNegVShear r h G - hNegVShear r h0 G) + V h0 (G - u)‖
      ≤ ‖V h (u - G)‖ + ‖hNegVShear r h G - hNegVShear r h0 G‖ + ‖V h0 (G - u)‖ :=
        norm_add₃_le
    _ < ε / 4 + ε / 4 + ε / 4 := by
        rw [hKε] at hn1 hn2
        linarith
    _ < ε := by linarith


/-- rev3 L2314-2315 ("undoing the shear"; B.7.7, G46): undoing the shear is a continuous linear
map on `C([0,T], H^{-r})`, `r ≥ 0`. -/
theorem exists_unshear_clm {r : ℝ} (hr : 0 ≤ r) (T : ℝ) :
    ∃ U : C(Set.Icc (0 : ℝ) T, HNeg r) →L[ℝ] C(Set.Icc (0 : ℝ) T, HNeg r),
      ∀ x, U x = unshearPath r T x := by
  choose V hV hVn using fun h : ℝ => hNegVShear_clm hr h
  have hcont : ∀ x : C(Set.Icc (0 : ℝ) T, HNeg r),
      Continuous (fun t : Set.Icc (0 : ℝ) T => hNegVShear r (t : ℝ) (x t)) := by
    intro x
    rw [Metric.continuous_iff]
    intro t ε hε
    have hKc : ∃ K : ℝ, 0 < K ∧ ∀ s : Set.Icc (0 : ℝ) T, ‖V s‖ ≤ K := by
      refine ⟨(1 + |T|) ^ r + 1, by positivity, fun s => ?_⟩
      refine (hVn s).trans ?_
      have : (1 + |(s : ℝ)|) ^ r ≤ (1 + |T|) ^ r := by
        refine Real.rpow_le_rpow (by positivity) ?_ hr
        have := s.2.2
        have h0 := s.2.1
        rw [abs_of_nonneg h0]; have : |T| ≥ T := le_abs_self T
        linarith
      linarith
    obtain ⟨K, hK0, hK⟩ := hKc
    -- continuity of `s ↦ V t (x s)` and of `s ↦ V s (x t)` at `t`
    have h1 : Continuous fun s : Set.Icc (0 : ℝ) T => hNegVShear r (s : ℝ) (x t) :=
      (continuous_hNegVShear_apply hr (x t)).comp continuous_subtypeVal
    obtain ⟨δ1, hδ1, hd1⟩ := Metric.continuous_iff.1 h1 t (ε / 2) (by positivity)
    obtain ⟨δ2, hδ2, hd2⟩ := Metric.continuous_iff.1 x.continuous t (ε / (2 * K)) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s hs => ?_⟩
    have a1 := hd1 s (lt_of_lt_of_le hs (min_le_left _ _))
    have a2 := hd2 s (lt_of_lt_of_le hs (min_le_right _ _))
    rw [dist_eq_norm] at a1 a2 ⊢
    have : hNegVShear r (s : ℝ) (x s) - hNegVShear r (t : ℝ) (x t) =
        V s (x s - x t) + (hNegVShear r (s : ℝ) (x t) - hNegVShear r (t : ℝ) (x t)) := by
      rw [← hV s, ← hV s, map_sub]; abel
    rw [this]
    calc ‖V s (x s - x t) + (hNegVShear r (s : ℝ) (x t) - hNegVShear r (t : ℝ) (x t))‖
        ≤ ‖V s (x s - x t)‖ + ‖hNegVShear r (s : ℝ) (x t) - hNegVShear r (t : ℝ) (x t)‖ :=
          norm_add_le _ _
      _ ≤ K * ‖x s - x t‖ + ε / 2 := by
          gcongr
          exact (V s).le_of_opNorm_le (hK s) _
      _ < K * (ε / (2 * K)) + ε / 2 := by gcongr
      _ = ε := by field_simp; ring
  have hpt : ∀ (x : C(Set.Icc (0 : ℝ) T, HNeg r)) (t : Set.Icc (0 : ℝ) T),
      unshearPath r T x t = hNegVShear r (t : ℝ) (x t) := by
    intro x t
    unfold unshearPath
    rw [dif_pos (hcont x)]; rfl
  have hadd : ∀ (h : ℝ) (u v : HNeg r), hNegVShear r h (u + v) =
      hNegVShear r h u + hNegVShear r h v := by
    intro h u v; rw [← hV h, ← hV h, ← hV h, map_add]
  have hsmul : ∀ (h : ℝ) (c : ℝ) (u : HNeg r), hNegVShear r h (c • u) = c • hNegVShear r h u := by
    intro h c u; rw [← hV h, ← hV h, (V h).map_smul_of_tower]
  let L : C(Set.Icc (0 : ℝ) T, HNeg r) →ₗ[ℝ] C(Set.Icc (0 : ℝ) T, HNeg r) :=
    { toFun := unshearPath r T
      map_add' := fun x y => by
        refine ContinuousMap.ext fun t => ?_
        rw [hpt, ContinuousMap.add_apply, ContinuousMap.add_apply, hpt, hpt]
        exact hadd _ _ _
      map_smul' := fun c x => by
        refine ContinuousMap.ext fun t => ?_
        rw [RingHom.id_apply, hpt, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
          hpt]
        exact hsmul _ _ _ }
  have hbd : ∀ x, ‖L x‖ ≤ (1 + |T|) ^ r * ‖x‖ := by
    intro x
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    show ‖unshearPath r T x t‖ ≤ _
    rw [hpt, ← hV t]
    refine (V t).le_opNorm _ |>.trans ?_
    have : (1 + |(t : ℝ)|) ^ r ≤ (1 + |T|) ^ r := by
      refine Real.rpow_le_rpow (by positivity) ?_ hr
      have := t.2.2
      have h0 := t.2.1
      rw [abs_of_nonneg h0]; have : |T| ≥ T := le_abs_self T
      linarith
    exact mul_le_mul ((hVn t).trans this) (x.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
  exact ⟨L.mkContinuous _ hbd, fun x => rfl⟩

/-- rev3 L2254-2259 (B.7.7, G46): `𝒴_N(t) = (S_t^{-1})_# 𝒴^♯_N(t)` and `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)`
in `H^{-r}`, `r > 3`. -/
theorem linFluctElement_eq_hNegVShear {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ}
    (Z₀ : Config N) :
    linFluctElement r f b t Z₀ = hNegVShear r t (shearLinFluctElement r f b t Z₀) ∧
      shearLinFluctElement r f b t Z₀ = hNegVShear r (-t) (linFluctElement r f b t Z₀) := by
  have hr0 : 0 ≤ r := by linarith
  set g := linFluctFourier f b t Z₀ with hgdef
  have hg : MemLp g 2 (hNegWeight r) := memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀
  set u : HNeg r := linFluctElement r f b t Z₀ with hu
  have hu_ae : (u : Phase → ℂ) =ᵐ[hNegWeight r] g := by
    rw [hu]; unfold linFluctElement; rw [dif_pos hg]; exact MemLp.coeFn_toLp _
  have hsg_eq : (fun ξ => g (vShear (-t) id ξ)) = shearLinFluctFourier f b t Z₀ := rfl
  have hsg : MemLp (shearLinFluctFourier f b t Z₀) 2 (hNegWeight r) := by
    rw [← hsg_eq]
    refine (memLp_comp_vShear hr0 (-t) u).ae_eq ?_
    exact (quasiMeasurePreserving_vShear hr0 (-t)).ae hu_ae
  set w : HNeg r := shearLinFluctElement r f b t Z₀ with hw
  have hw_ae : (w : Phase → ℂ) =ᵐ[hNegWeight r] shearLinFluctFourier f b t Z₀ := by
    rw [hw]; unfold shearLinFluctElement; rw [dif_pos hsg]; exact MemLp.coeFn_toLp _
  have h2 : w = hNegVShear r (-t) u := by
    refine Lp.ext ?_
    filter_upwards [hw_ae, hNegVShear_coeFn hr0 (-t) u,
      (quasiMeasurePreserving_vShear hr0 (-t)).ae hu_ae] with ξ h1 h2 h3
    rw [h1, h2, h3]; rfl
  refine ⟨?_, h2⟩
  refine Lp.ext ?_
  filter_upwards [hu_ae, hNegVShear_coeFn hr0 t w,
    (quasiMeasurePreserving_vShear hr0 t).ae hw_ae] with ξ h1 h2 h3
  rw [h2, h3, h1]
  show g ξ = g (vShear (-t) id (vShear t id ξ))
  rw [vShear_neg_vShear]

/-- **Continuity of `Z₀ ↦ 𝒴_N(t)`** (B.7.7: "it is continuous, the adjoint solutions being bounded
uniformly in the frequency"): for fixed `ξ`, `Z₀ ↦ 𝒴̂_N(t)(ξ) = N^{-1/2} ∑_i (b_0^{t,cos⟨ξ,·⟩}(Z_i) - …)`
is continuous (`b_0^{t,φ}` is `C²_b`, `AdjointC2b`), and `‖𝒴̂_N(t)(ξ)‖ ≤ B_N` uniformly in `Z₀, ξ`
(`linFluctFourier_bounded` with a bound independent of `Z₀`); the weight is finite for `r > 3`, so
dominated convergence gives continuity into `L²(hNegWeight r)`. Risk: medium (the uniform-in-`Z₀`
bound needs `adjoint_bounds`, and continuity of the `Lp`-valued map needs a dominated convergence
lemma for `MemLp.toLp`). -/
theorem continuous_linFluctElement_config {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    Continuous (fun Z₀ : Config N => linFluctElement r f b t Z₀) :=
  continuous_linFluctElement_config_of_family hr hω hT hfin hf hf0 hb ht N

/-- `cos(ξ·S_t z) = cos⟨S_tᵀ ξ, z⟩`, `S_tᵀ ξ = vShear (-t) id ξ` (rev3 L2254-2257; B.7.7). -/
theorem shearCos_eq_cosTest (t : ℝ) (ξ : Phase) : shearCos t ξ = cosTest (vShear (-t) id ξ) := by
  funext z
  simp only [shearCos, cosTest, xShear, vShear, id, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, real_inner_comm z.2 ξ.1, RCLike.conj_to_real]
  ring_nf

/-- `sin(ξ·S_t z) = sin⟨S_tᵀ ξ, z⟩` (rev3 L2254-2257; B.7.7). -/
theorem shearSin_eq_sinTest (t : ℝ) (ξ : Phase) : shearSin t ξ = sinTest (vShear (-t) id ξ) := by
  funext z
  simp only [shearSin, sinTest, xShear, vShear, id, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, real_inner_comm z.2 ξ.1, RCLike.conj_to_real]
  ring_nf

/-- A function Lipschitz in the first variable uniformly in the second, and continuous in the
second, is jointly continuous (B.7.7 helper). -/
theorem continuous_uncurry_of_lipschitz_left {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {F : X → Y → ℝ} {C : ℝ}
    (hL : ∀ t s : X, ∀ y, |F t y - F s y| ≤ C * dist t s) (hc : ∀ t, Continuous (F t)) :
    Continuous (fun p : X × Y => F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t0, y0⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  have h1 : ∀ᶠ p : X × Y in 𝓝 (t0, y0), dist p.1 t0 < ε / (2 * (|C| + 1)) :=
    (continuous_fst.tendsto (t0, y0)).eventually (Metric.ball_mem_nhds _ (by positivity))
  have h2 : ∀ᶠ p : X × Y in 𝓝 (t0, y0), dist (F t0 p.2) (F t0 y0) < ε / 2 :=
    (continuous_snd.tendsto (t0, y0)).eventually
      (((hc t0).tendsto y0).eventually (Metric.ball_mem_nhds _ (by positivity)))
  filter_upwards [h1, h2] with p hp1 hp2
  calc dist (F p.1 p.2) (F t0 y0) ≤ dist (F p.1 p.2) (F t0 p.2) + dist (F t0 p.2) (F t0 y0) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hp2
        rw [Real.dist_eq]
        refine (hL p.1 t0 p.2).trans ?_
        have : C * dist p.1 t0 ≤ (|C| + 1) * dist p.1 t0 :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) dist_nonneg
        refine this.trans ?_
        rw [lt_div_iff₀ (by positivity)] at hp1
        nlinarith
    _ = ε := by ring

/-- **Joint continuity of `(Z₀, t) ↦ ⟨𝒵_N(0), b_0^{t,g_t}⟩`** (B.7.7 helper) for a family of
`C²_b` tests `g_t` bounded by `1` with `t ↦ b_0^{t,g_t}` Lipschitz uniformly in `z`: the adjoint
solution is jointly continuous in `(t, z)` (`continuous_uncurry_of_lipschitz_left`), and the mean
`∫ b_0^{t,g_t} f_0 dz` is continuous in `t` by dominated convergence (`IsAdjointFamily.abs_le`). -/
theorem continuous_linFluctPairing_joint {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {g : Set.Icc (0 : ℝ) T → Phase → ℝ} (hg : ∀ t, ∃ Λ : ℝ, IsC2Bounded Λ (g t))
    (hgb : ∀ t z, |g t z| ≤ 1) {C : ℝ}
    (hL : ∀ t s : Set.Icc (0 : ℝ) T, ∀ z, |b t (g t) 0 z - b s (g s) 0 z| ≤ C * dist t s)
    (N : ℕ) :
    Continuous (fun p : Config N × Set.Icc (0 : ℝ) T => linFluctPairing f b p.2 (g p.2) p.1) := by
  obtain ⟨C0, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have : IsFiniteMeasure (vlasovMeasure f 0) := isFiniteMeasure_vlasovMeasure (hf.integrable 0)
  have hJ : Continuous (fun q : Set.Icc (0 : ℝ) T × Phase => b q.1 (g q.1) 0 q.2) :=
    continuous_uncurry_of_lipschitz_left
      (F := fun (t : Set.Icc (0 : ℝ) T) (z : Phase) => b t (g t) 0 z) hL
      (fun t => hb.continuous_zero t.2 (hg t))
  have hint : Continuous fun t : Set.Icc (0 : ℝ) T => ∫ z, b t (g t) 0 z ∂vlasovMeasure f 0 :=
    continuous_of_dominated (F := fun (t : Set.Icc (0 : ℝ) T) (z : Phase) => b t (g t) 0 z)
      (bound := fun _ => C0 * 1)
      (fun t => (hb.continuous_zero t.2 (hg t)).aestronglyMeasurable)
      (fun t => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hbd t t.2 _ (hg t) 1 (hgb t) z)
      (integrable_const _)
      (ae_of_all _ fun z => hJ.comp (continuous_id.prodMk continuous_const))
  show Continuous fun p : Config N × Set.Icc (0 : ℝ) T => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
    ∑ i, (b p.2 (g p.2) 0 (p.1 i) - ∫ z, b p.2 (g p.2) 0 z ∂vlasovMeasure f 0)
  have hi : ∀ i : Fin N, Continuous fun p : Config N × Set.Icc (0 : ℝ) T =>
      b p.2 (g p.2) 0 (p.1 i) - ∫ z, b p.2 (g p.2) 0 z ∂vlasovMeasure f 0 := fun i =>
    (hJ.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))).sub
    (hint.comp continuous_snd)
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => hi i)

/-- `Y^♯(t, ξ) = ⟨𝒴_N(t), cos(ξ·S_t ·)⟩ - i ⟨𝒴_N(t), sin(ξ·S_t ·)⟩` (B.7.7; the tests of
`adjoint_shear_lipschitz`). -/
theorem shearLinFluctFourier_eq (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ)
    (t : ℝ) {N : ℕ} (Z₀ : Config N) (ξ : Phase) :
    shearLinFluctFourier f b t Z₀ ξ = (linFluctPairing f b t (shearCos t ξ) Z₀ : ℂ) -
      Complex.I * (linFluctPairing f b t (shearSin t ξ) Z₀ : ℂ) := by
  rw [shearCos_eq_cosTest, shearSin_eq_sinTest]; rfl

/-- **Joint continuity of `(Z₀, t) ↦ Y^♯(t, ξ)`** for fixed `ξ` (rev3 L2265-2268; B.7.7): the
Lipschitz estimate `adjoint_shear_lipschitz` (`‖b_0^{t,φ_{t,ξ}} - b_0^{s,φ_{s,ξ}}‖_∞ ≲ |t-s|⟨ξ⟩`)
and `continuous_linFluctPairing_joint`. -/
theorem continuous_shearLinFluctFourier_joint {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ) (ξ : Phase) :
    Continuous (fun p : Config N × Set.Icc (0 : ℝ) T => shearLinFluctFourier f b p.2 p.1 ξ) := by
  obtain ⟨C, -, hC⟩ := adjoint_shear_lipschitz ω hω T hT W n fin hfin
  have hL := hC f hf hf0 b hb
  have hcos := continuous_linFluctPairing_joint hω hT hfin hf hf0 hb
    (g := fun t : Set.Icc (0 : ℝ) T => shearCos t ξ)
    (fun t => by rw [shearCos_eq_cosTest]; exact isC2Bounded_cosTest _)
    (fun t z => by rw [shearCos_eq_cosTest]; exact abs_cosTest_le_one _ _)
    (C := C * phaseBr ξ) (fun t s z => by
      rw [Subtype.dist_eq, Real.dist_eq]
      have := (hL t t.2 s s.2 ξ z).1
      linarith) N
  have hsin := continuous_linFluctPairing_joint hω hT hfin hf hf0 hb
    (g := fun t : Set.Icc (0 : ℝ) T => shearSin t ξ)
    (fun t => by rw [shearSin_eq_sinTest]; exact isC2Bounded_sinTest _)
    (fun t z => by rw [shearSin_eq_sinTest]; exact abs_sinTest_le_one _ _)
    (C := C * phaseBr ξ) (fun t s z => by
      rw [Subtype.dist_eq, Real.dist_eq]
      have := (hL t t.2 s s.2 ξ z).2
      linarith) N
  simp_rw [shearLinFluctFourier_eq]
  exact (Complex.continuous_ofReal.comp hcos).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hsin))

/-- **Joint continuity of `(Z₀, t) ↦ 𝒴^♯_N(t)` into `H^{-r}`** (B.7.7), `r > 3`: dominated
convergence on the Fourier side (`continuous_Lp_two_of_dominated`) with the bound of
`linFluctFourier_bounded_uniform` (uniform in `t, Z₀, ξ`) and the pointwise joint continuity
`continuous_shearLinFluctFourier_joint`. -/
theorem continuous_shearLinFluctElement_joint {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Continuous (fun p : Config N × Set.Icc (0 : ℝ) T => shearLinFluctElement r f b p.2 p.1) := by
  obtain ⟨B, hB⟩ := linFluctFourier_bounded_uniform hω hT hfin hf hf0 hb N
  have := isFiniteMeasure_hNegWeight hr
  have hvs : ∀ t : ℝ, Continuous (vShear (-t) (id : Pos → Pos) : Phase → Phase) := fun t => by
    unfold vShear; fun_prop
  have hmeas : ∀ p : Config N × Set.Icc (0 : ℝ) T,
      AEStronglyMeasurable (shearLinFluctFourier f b p.2 p.1) (hNegWeight r) := fun p =>
    ((continuous_linFluctFourier_freq hω hT hfin hf hf0 hb p.2.2 p.1).comp
      (hvs p.2)).aestronglyMeasurable
  have hbd : ∀ (p : Config N × Set.Icc (0 : ℝ) T) ξ, ‖shearLinFluctFourier f b p.2 p.1 ξ‖ ≤ B :=
    fun p ξ => hB p.2 p.2.2 p.1 _
  refine continuous_Lp_two_of_dominated
    (G := fun p : Config N × Set.Icc (0 : ℝ) T => shearLinFluctFourier f b p.2 p.1)
    (fun p => ?_) hmeas hbd (continuous_shearLinFluctFourier_joint hω hT hfin hf hf0 hb N)
  have hm : MemLp (shearLinFluctFourier f b p.2 p.1) 2 (hNegWeight r) :=
    memLp_hNegWeight_of_bounded hr
      (((continuous_linFluctFourier_freq hω hT hfin hf hf0 hb p.2.2 p.1).comp
        (hvs p.2)).aestronglyMeasurable) B (hbd p)
  unfold shearLinFluctElement
  rw [dite_eq_left hm]
  exact MemLp.coeFn_toLp _

/-- **Continuity of `Z₀ ↦ 𝒴^♯_N(·)` into `C([0,T], H^{-r})`** (B.7.7, G46): `t ↦ 𝒴^♯_N(t)` is
continuous (strong continuity of `hNegVShear`, `continuous_hNegVShear_apply`, and continuity of
`t ↦ 𝒴_N(t)`, i.e. of `t ↦ b_0^{t,φ}(z)` by the Duhamel formula) so that the junk value of
`shearLinFluctPath` is never taken, and `(t, Z₀) ↦ 𝒴^♯_N(t)` is jointly continuous by dominated
convergence on the Fourier side with the bound of `linFluctFourier_bounded` (uniform in `Z₀`, `t`),
whence `Z₀ ↦ 𝒴^♯_N` is continuous for the sup norm on the compact `[0,T]`. Lean route: the joint
continuity `continuous_shearLinFluctElement_joint` (continuity in the final time from the Lipschitz
estimate `adjoint_shear_lipschitz`, rev3 L2266-2268) and `ContinuousMap.curry`. -/
theorem continuous_shearLinFluctPath_config {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Continuous (fun Z₀ : Config N => shearLinFluctPath r T f b Z₀) := by
  have hJ := continuous_shearLinFluctElement_joint hr hω hT hfin hf hf0 hb N
  let F : C(Config N × Set.Icc (0 : ℝ) T, HNeg r) := ⟨_, hJ⟩
  have e : ∀ Z₀ : Config N, F.curry Z₀ = shearLinFluctPath r T f b Z₀ := by
    intro Z₀
    have hc : Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) := by
      have h' := hJ.comp ((continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) T => Z₀).prodMk
        continuous_id)
      exact h'
    unfold shearLinFluctPath
    split
    · rfl
    · exact absurd hc ‹_›
  have h' := F.curry.continuous
  exact h'.congr e


/-- The field `𝒴_N(t)` is a measurable function of the initial sample (B.7.7; it is continuous,
the adjoint solutions being bounded uniformly in the frequency), `r > 3`. -/
theorem measurable_linFluctElement {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    Measurable (fun Z₀ : Config N => linFluctElement r f b t Z₀) :=
  (continuous_linFluctElement_config hr hω hT hfin hf hf0 hb ht N).measurable

/-- The sheared path `t ↦ 𝒴^♯_N(t)` is a measurable function of the initial sample with values in
`C([0,T], H^{-r})` (Borel), `r > 3` (B.7.7). -/
theorem measurable_shearLinFluctPath {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Measurable (fun Z₀ : Config N => shearLinFluctPath r T f b Z₀) :=
  (continuous_shearLinFluctPath_config hr hω hT hfin hf hf0 hb N).measurable

end CoulombCutoff
