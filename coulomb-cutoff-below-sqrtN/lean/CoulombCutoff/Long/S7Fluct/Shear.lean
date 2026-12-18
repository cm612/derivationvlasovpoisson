module

public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Infra.Fluct.GaussianProcess
public import CoulombCutoff.Long.S7Fluct.ShearAux
public import CoulombCutoff.Long.S7Fluct.RegularityAux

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

Main declarations: `shearLinFluctFourier`, `shearLinFluctElement`, `shearLinFluctPath`,
`hNegVShear`, `unshearPath`, `hNegVShear_clm`, `exists_unshear_clm`,
`linFluctElement_eq_hNegVShear`, `measurable_linFluctElement`,
`measurable_shearLinFluctPath`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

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

/-- **Strong continuity of the shear group on `H^{-r}`** (rev3 L2255-2257, B.7.7): `h ↦ û ∘ vShear h id`
is continuous into `H^{-r}` for each `u ∈ H^{-r}`, `r ≥ 0`. Route: for `u` continuous and compactly
supported the map is continuous by dominated convergence (weight is integrable on the support, the
integrand is bounded by `‖u‖_∞² (1+|h|)^{2r}`-controlled weights); such `u` are dense in the weighted
`L²` (finite-on-compacts Radon measure) and `‖hNegVShear r h‖ ≤ (1+|h|)^r` is locally uniform in
`h` (`hNegVShear_clm`), so an `ε/3` argument closes it. Risk: medium. -/
theorem continuous_hNegVShear_apply {r : ℝ} (hr : 0 ≤ r) (u : HNeg r) :
    Continuous (fun h : ℝ => hNegVShear r h u) := by
  sorry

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

/-- **Continuity of `Z₀ ↦ 𝒴^♯_N(·)` into `C([0,T], H^{-r})`** (B.7.7, G46): `t ↦ 𝒴^♯_N(t)` is
continuous (strong continuity of `hNegVShear`, `continuous_hNegVShear_apply`, and continuity of
`t ↦ 𝒴_N(t)`, i.e. of `t ↦ b_0^{t,φ}(z)` by the Duhamel formula) so that the junk value of
`shearLinFluctPath` is never taken, and `(t, Z₀) ↦ 𝒴^♯_N(t)` is jointly continuous by dominated
convergence on the Fourier side with the bound of `linFluctFourier_bounded` (uniform in `Z₀`, `t`),
whence `Z₀ ↦ 𝒴^♯_N` is continuous for the sup norm on the compact `[0,T]`. Risk: medium-high
(continuity of the adjoint solution operator in the final time `t`, uniformly in `ξ`-bounded
tests). -/
theorem continuous_shearLinFluctPath_config {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Continuous (fun Z₀ : Config N => shearLinFluctPath r T f b Z₀) := by
  sorry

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
