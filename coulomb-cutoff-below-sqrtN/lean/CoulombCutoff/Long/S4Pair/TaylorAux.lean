module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Long.S7Fluct.RepeatInputs
public import CoulombCutoff.Infra.Flow.JointC1
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools

/-!
# rev3 §4.4: auxiliary lemmas for `taylor_identity` (node B.4.11)

Auxiliary to `taylor_identity` (`Taylor.lean`; rev3 L1286-1292); no numbered statement is realised
here.  With `ℓ = log g_t`, `ψ = ∇_v ℓ` (`score`), `D_0 = ∂_t + v·∇_x + E·∇_v`:
* `taylor_transport_log`: `D_0 ℓ = 0` (from `g_s(φ_{s,t} z) = g_t(z)`);
* `taylor_slice_v`, `taylor_slice_x`: partial derivatives are the full derivative applied to a
  partial direction;
* `taylor_dzero_score`: `D_0 ψ = -∇_x ℓ` at points of differentiability of `ψ` (the variation
  equation, via the window localisation `exists_cutoffFlow_eventuallyEq_window`).

Main declarations: `taylor_transport_log`, `taylor_dzero_score`.
-/

@[expose] public section

namespace CoulombCutoff

/-- First component of a differentiable phase-space path. -/
theorem taylor_hasDerivAt_fst {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Second component of a differentiable phase-space path. -/
theorem taylor_hasDerivAt_snd {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Partial derivative in the velocity variable of a function of `(t, (x, v))`. -/
theorem taylor_slice_v {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase → β) (t : ℝ) (x v : Pos) (hF : DifferentiableAt ℝ F (t, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (x, u))) v w = fderiv ℝ F (t, (x, v)) (0, (0, w)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (x, u)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, (x, u))) = F ∘ (fun u : Pos => (t, (x, u))) from rfl, this]
  simp

/-- Partial derivative in the position variable of a function of `(t, (x, v))`. -/
theorem taylor_slice_x {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase → β) (t : ℝ) (x v : Pos) (hF : DifferentiableAt ℝ F (t, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (u, v))) x w = fderiv ℝ F (t, (x, v)) (0, (w, 0)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (u, v)))
      ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, (u, v))) = F ∘ (fun u : Pos => (t, (u, v))) from rfl, this]
  simp

/-- `log g` is jointly differentiable when `g` is `C¹` and positive. -/
theorem taylor_log_differentiable (g : ℝ → Phase → ℝ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)) (hpos : ∀ t z, 0 < g t z)
    (p : ℝ × Phase) :
    DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (g p.1 p.2)) p :=
  ((hg.differentiable one_ne_zero) p).log (hpos p.1 p.2).ne'

/-- The score tested against `w` is the velocity derivative of `log g`. -/
theorem taylor_inner_score (g : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    inner ℝ (score g t z) w = fderiv ℝ (fun u : Pos => Real.log (g t (z.1, u))) z.2 w := by
  rw [score, gradient, InnerProductSpace.toDual_symm_apply]

/-- **`D_0 log g = 0`** (rev3 L1286-1288; B.4.11): from `g_s(φ_{s,t} z) = g_t(z)` and the
characteristic ODE, `ℓ = log g` has `∂_t ℓ + v·∇_x ℓ + E·∇_v ℓ = 0` at every `(t, z)`. -/
theorem taylor_transport_log (e : PairEnv) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z) (t : ℝ) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z)
      (1, (z.2, selfField e.ω e.f t z.1)) = 0 := by
  have h0 : HasDerivAt (fun r => e.φ r t z) (z.2, selfField e.ω e.f t z.1) t := by
    simpa [hchar.self] using hchar.deriv t z t
  have hP : HasDerivAt (fun s : ℝ => (s, e.φ s t z)) (1, (z.2, selfField e.ω e.f t z.1)) t :=
    (hasDerivAt_id t).prodMk h0
  have hℓ : HasFDerivAt (fun p : ℝ × Phase => Real.log (e.g p.1 p.2))
      (fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z)) (t, e.φ t t z) := by
    rw [hchar.self]
    exact (taylor_log_differentiable e.g hg hpos _).hasFDerivAt
  have h1 := hℓ.comp_hasDerivAt t hP
  have h2 : HasDerivAt (fun s : ℝ => Real.log (e.g s (e.φ s t z))) 0 t := by
    have : (fun s : ℝ => Real.log (e.g s (e.φ s t z))) = fun _ => Real.log (e.g t z) := by
      funext s; rw [htr]
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

/-- **`D_0 ψ = -∇_x ℓ`** (rev3 L1286-1292; B.4.11): at a point where `ψ = ∇_v log g` is
differentiable, `(∂_t + v·∇_x + E·∇_v) ψ = -∇_x log g`, tested against any `w ∈ ℝ³`.
Informal proof: differentiate `ℓ(s, φ_{s,t} z) = ℓ(t, z)` in the velocity of `z` in the
direction `w`, using that `z ↦ φ_{s,t} z` is `C¹` with `D_vφ_{t,t} = (0, 1)` and (variation
equation) `∂_s D_vφ_{s,t}|_{s=t} w = (w, 0)`; this gives
`ψ(s, φ_s z)·V(s) + ∇_xℓ(s, φ_s z)·X(s) = ψ(t, z)·w` with `V(t) = w, V'(t) = 0, X(t) = 0, X'(t) = w`;
differentiate at `s = t`: only `ψ` along the path needs to be differentiable (hypothesis), and
`∇_xℓ` is continuous with `X(t) = 0`.  Lean: the variation equation is taken from the flow `ψ` of the cut-off field
that agrees with `φ` near `(t, z)` on a time window
(`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq_window`, which, like the other `_aux`
variants in `Infra/Flow/JointC1.lean`, does not need `ω = ±1`; `flow_hasFDerivAt_variation_of_continuous`). -/
theorem taylor_dzero_score (e : PairEnv) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z) (t : ℝ) (z : Phase)
    (hψ : DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)) (w : Pos) :
    inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)
        (1, (z.2, selfField e.ω e.f t z.1))) w =
      -fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z) (0, (w, 0)) := by
  classical
  set ℓ : ℝ × Phase → ℝ := fun p => Real.log (e.g p.1 p.2) with hℓdef
  have hℓC : ContDiff ℝ 1 ℓ := hg.log fun p => (hpos p.1 p.2).ne'
  have hℓd : ∀ p, DifferentiableAt ℝ ℓ p := fun p => taylor_log_differentiable e.g hg hpos p
  -- the cut-off flow near `(t, z)` on a time window
  obtain ⟨G, K, hGc, hGd, hDG, hK, ψ, hψf, heq⟩ :=
    hchar.exists_cutoffFlow_eventuallyEq_window hsol t z
  obtain ⟨hFc, hFd, hDF, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + K := ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hKb' : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := fun τ z => by
    rw [hK']; exact hKb τ z
  obtain ⟨D, hD0, hD, hDf⟩ := flow_hasFDerivAt_variation_of_continuous (K := K') hFc hFd hDF hKb'
    hψf t z
  have hslice : Filter.Tendsto (fun y : Phase => (t, y)) (nhds z) (nhds (t, z)) := by
    have := (continuous_const.prodMk continuous_id : Continuous fun y : Phase => (t, y)).tendsto z
    simpa using this
  have hev : ∀ᶠ y in nhds z, ∀ r ∈ Set.Ioo (t - 1) (t + 1), e.φ r t y = ψ r t y :=
    hslice.eventually heq
  have hφd : ∀ r ∈ Set.Ioo (t - 1) (t + 1), HasFDerivAt (e.φ r t) (D r) z := by
    intro r hr
    refine (hDf r).congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy using hy r hr
  have h0 : HasDerivAt (fun r => e.φ r t z) (z.2, selfField e.ω e.f t z.1) t := by
    simpa [hchar.self] using hchar.deriv t z t
  -- the identity `ℓ(r, φ_{r,t} y) = ℓ(t, y)` differentiated at `z` in the direction `u = (0, w)`
  set u : Phase := (0, w) with hu
  have hid : ∀ r ∈ Set.Ioo (t - 1) (t + 1),
      fderiv ℝ ℓ (r, e.φ r t z) (0, D r u) = fderiv ℝ ℓ (t, z) (0, u) := by
    intro r hr
    have h1 : HasFDerivAt (fun y : Phase => (r, e.φ r t y))
        ((0 : Phase →L[ℝ] ℝ).prod (D r)) z :=
      (hasFDerivAt_const r z).prodMk (hφd r hr)
    have h2 : HasFDerivAt (fun y : Phase => ℓ (r, e.φ r t y))
        ((fderiv ℝ ℓ (r, e.φ r t z)).comp ((0 : Phase →L[ℝ] ℝ).prod (D r))) z :=
      HasFDerivAt.comp (g := ℓ) z (hℓd (r, e.φ r t z)).hasFDerivAt h1
    have h3 : HasFDerivAt (fun y : Phase => ℓ (t, y))
        ((fderiv ℝ ℓ (t, z)).comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))) z :=
      HasFDerivAt.comp (g := ℓ) z (hℓd (t, z)).hasFDerivAt
        ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    have hfun : (fun y : Phase => ℓ (r, e.φ r t y)) = fun y : Phase => ℓ (t, y) := by
      funext y
      simp only [hℓdef]
      rw [htr]
    rw [hfun] at h2
    have := congrArg (fun L => L u) (h2.unique h3)
    simpa using this
  -- the slice identity
  have hslv : ∀ (r : ℝ) (y : Phase) (w' : Pos),
      fderiv ℝ ℓ (r, y) (0, (0, w')) = inner ℝ (score e.g r y) w' := by
    intro r y w'
    rw [taylor_inner_score e.g r y w']
    exact (taylor_slice_v ℓ r y.1 y.2 (hℓd (r, y)) w').symm
  set c1 : ℝ → Pos := fun r => (D r u).1 with hc1
  set c2 : ℝ → Pos := fun r => (D r u).2 with hc2
  -- the constant `j`
  set j : ℝ → ℝ := fun r => fderiv ℝ ℓ (r, e.φ r t z) (0, (c1 r, 0)) +
    inner ℝ (score e.g r (e.φ r t z)) (c2 r) with hj
  have hjc : ∀ r ∈ Set.Ioo (t - 1) (t + 1), j r = fderiv ℝ ℓ (t, z) (0, u) := by
    intro r hr
    rw [← hid r hr]
    simp only [hj, ← hslv]
    rw [← map_add]
    congr 1
    ext <;> simp [hc1, hc2]
  have hj0 : HasDerivAt j 0 t := by
    refine (hasDerivAt_const t (fderiv ℝ ℓ (t, z) (0, u))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)] with r hr
    exact hjc r hr
  -- derivative of `D` at `t`
  have hDt : HasDerivAt D ((fderiv ℝ (vlasovField G t) z).comp (ContinuousLinearMap.id ℝ Phase)) t := by
    have := hD t
    rwa [hψf.self, hD0] at this
  have hDu : HasDerivAt (fun r => D r u)
      ((fderiv ℝ (vlasovField G t) z) u) t := by
    have := (ContinuousLinearMap.apply ℝ Phase u).hasFDerivAt.comp_hasDerivAt t hDt
    exact this
  have hvu : (fderiv ℝ (vlasovField G t) z) u = (w, 0) := by
    rw [fderiv_vlasovField_eq (hGd t)]
    simp [hu, vlasovLinConst_apply, vlasovLinPart_apply]
  rw [hvu] at hDu
  have hDtu : D t u = u := by rw [hD0]; rfl
  have hc1d : HasDerivAt c1 w t :=
    (taylor_hasDerivAt_fst hDu)
  have hc2d : HasDerivAt c2 0 t :=
    (taylor_hasDerivAt_snd hDu)
  have hc1t : c1 t = 0 := by simp [hc1, hD0, hu]
  have hc2t : c2 t = w := by simp [hc2, hD0, hu]
  -- the second term of `j`
  have hP : HasDerivAt (fun s : ℝ => (s, e.φ s t z)) (1, (z.2, selfField e.ω e.f t z.1)) t :=
    (hasDerivAt_id t).prodMk h0
  have hψ' : HasFDerivAt (fun p : ℝ × Phase => score e.g p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)) (t, e.φ t t z) := by
    rw [hchar.self]; exact hψ.hasFDerivAt
  have hsc := hψ'.comp_hasDerivAt t hP
  have hT2 : HasDerivAt (fun r => inner ℝ (score e.g r (e.φ r t z)) (c2 r))
      (inner ℝ (score e.g t (e.φ t t z)) (0 : Pos) +
        inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)
          (1, (z.2, selfField e.ω e.f t z.1))) (c2 t)) t :=
    HasDerivAt.inner ℝ hsc hc2d
  rw [hc2t, inner_zero_right, zero_add] at hT2
  -- the first term of `j`
  have hBc : ContinuousAt (fun r => fderiv ℝ ℓ (r, e.φ r t z)) t := by
    have h1 : Continuous (fderiv ℝ ℓ) := hℓC.continuous_fderiv one_ne_zero
    exact h1.continuousAt.comp (f := fun r => (r, e.φ r t z))
      (continuousAt_id.prodMk h0.continuousAt)
  set ι : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hι
  have hι_apply : ∀ x : Pos, ι x = (0, (x, 0)) := fun x => rfl
  have hcd : HasDerivAt (fun r => ι (c1 r)) (ι w) t := ι.hasFDerivAt.comp_hasDerivAt t hc1d
  have hT1 : HasDerivAt (fun r => fderiv ℝ ℓ (r, e.φ r t z) (ι (c1 r)))
      (fderiv ℝ ℓ (t, e.φ t t z) (ι w)) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hs := (hasDerivAt_iff_tendsto_slope.1 hcd)
    have hB : Filter.Tendsto (fun r => fderiv ℝ ℓ (r, e.φ r t z)) (nhdsWithin t {t}ᶜ)
        (nhds (fderiv ℝ ℓ (t, e.φ t t z))) :=
      (hBc.tendsto).mono_left nhdsWithin_le_nhds
    have hcont : Continuous fun p : ((ℝ × Phase) →L[ℝ] ℝ) × (ℝ × Phase) => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    have := (hcont.tendsto (fderiv ℝ ℓ (t, e.φ t t z), ι w)).comp (hB.prodMk_nhds hs)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp, slope, vsub_eq_sub, Algebra.smul_def]
    have : ι (c1 t) = 0 := by rw [hc1t, map_zero]
    simp [this, map_smul]
  have hjd : HasDerivAt j (fderiv ℝ ℓ (t, e.φ t t z) (ι w) +
      inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)
        (1, (z.2, selfField e.ω e.f t z.1))) w) t := hT1.add hT2
  have hz := hjd.unique hj0
  rw [hchar.self, hι_apply] at hz
  linarith

/-! ### The calculus of the observable -/

/-- What `eq:taylor` uses of the observable `(ℓ, ψ)` on the window `(-1, T + 1)`: `ℓ` is jointly
`C¹`, `ψ = ∇_v ℓ` is jointly differentiable, `𝔇_0 ℓ = a(t) - src_t(x)` and `𝔇_0 ψ = -∇_x ℓ`
(rev3 L1286-1288 for the score, L2231-2234 for an adjoint solution). -/
structure PairEnv.ObsCalc (e : PairEnv) (T : ℝ) : Prop where
  /-- `ℓ ∈ C¹` jointly on the window. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => e.ℓ p.1 p.2)
    (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase))
  /-- `ψ = ∇_v ℓ`. -/
  inner_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ (z : Phase) (w : Pos),
    inner ℝ (e.ψ t z) w = fderiv ℝ (fun p : ℝ × Phase => e.ℓ p.1 p.2) (t, z) (0, (0, w))
  /-- `𝔇_0 ℓ = a(t) - src_t(x)`. -/
  transport : ∃ a : ℝ → ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => e.ℓ p.1 p.2) (t, z) (1, (z.2, selfField e.ω e.f t z.1)) =
      a t - e.src t z.1
  /-- `ψ` is jointly differentiable. -/
  psi_diff : ∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
    DifferentiableAt ℝ (fun p : ℝ × Phase => e.ψ p.1 p.2) (t, z)
  /-- `𝔇_0 ψ = -∇_x ℓ`. -/
  dzero : ∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ (z : Phase) (w : Pos),
    inner ℝ (fderiv ℝ (fun p : ℝ × Phase => e.ψ p.1 p.2) (t, z)
        (1, (z.2, selfField e.ω e.f t z.1))) w =
      -fderiv ℝ (fun p : ℝ × Phase => e.ℓ p.1 p.2) (t, z) (0, (w, 0))

/-- `ℓ` is jointly differentiable on the window. -/
theorem PairEnv.ObsCalc.diff {e : PairEnv} {T : ℝ} (h : e.ObsCalc T) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    DifferentiableAt ℝ (fun p : ℝ × Phase => e.ℓ p.1 p.2) (t, z) :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)

/-- The calculus of the observable holds for both observables (B.4.11, B.7.3). -/
theorem PairEnv.obsCalc_of {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) :
    e.ObsCalc T := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨_, Cσ, _, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨hg, hψ, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  cases ob with
  | score =>
    set g := referenceDensity ϕ Cg W fin φ N with hgd
    have htr : ∀ s t z, g s (φ s t z) = g t z := fun s t z => by
      show initialReference ϕ Cg W fin N (φ 0 s (φ s t z)) = initialReference ϕ Cg W fin N (φ 0 t z)
      rw [IsVlasovCharacteristic.comp hω hS.sol hS.char 0 s t z]
    have hpos : ∀ t z, 0 < g t z := fun t z => by
      rw [← htr 0 t z]
      exact (hbt 0 ⟨by norm_num, by linarith [hD.T_pos]⟩).2.1 _
    subst he
    refine ⟨?_, fun t ht z w => ?_, ⟨fun _ => 0, fun t _ z => ?_⟩, fun t ht z => hψ t ht z,
      fun t ht z w => ?_⟩
    · exact (hg.log fun p => (hpos p.1 p.2).ne').contDiffOn
    · exact (taylor_inner_score g t z w).trans
        (taylor_slice_v (fun p : ℝ × Phase => Real.log (g p.1 p.2)) t z.1 z.2
          (taylor_log_differentiable g hg hpos _) w)
    · refine (taylor_transport_log _ hS.char hg hpos htr t z).trans ?_
      show (0 : ℝ) = 0 - 0
      rw [sub_zero]
    · exact taylor_dzero_score
        ⟨ω, β, κ, χ, f, g, φ, Kε, .score⟩ hS.sol hS.char hg hpos htr t z (hψ t ht z) w
  | adj b =>
    obtain ⟨hb, hbC⟩ := hS.adm
    subst he
    refine ⟨hb.contDiffOn, fun t ht z w => inner_vGrad_eq_fderiv hb ht z w,
      ⟨fun t => -∫ z, adjointSource ω f b t z.1 * f t z, fun t ht z => ?_⟩,
      fun t ht z => vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC
        ht z, fun t ht z w => ?_⟩
    · refine (hb.equation t ht z.1 z.2).trans ?_
      show -adjointSource ω f b t z.1 = -(∫ z, adjointSource ω f b t z.1 * f t z) -
        (adjointSource ω f b t z.1 - ∫ z, adjointSource ω f b t z.1 * f t z)
      ring
    · have hΨ := (vGrad_differentiableAt_window hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hb hbC
        ht z).hasFDerivAt
      have hc : HasDerivAt (fun r => φ r t z) (z.2, selfField ω f t z.1) t := by
        have := hS.char.deriv t z t
        rwa [hS.char.self] at this
      have h1 := hΨ.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk hc)
        (by simp [hS.char.self])
      have h2 := vGrad_hasDerivAt_along hD.ω_mem hD.T_pos hD.datum hS.sol hS.init hS.char hb hbC
        ht z
      have h3 := h1.unique h2
      show inner ℝ (fderiv ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (t, z)
        (1, (z.2, selfField ω f t z.1))) w = _
      rw [h3, inner_neg_left, inner_xGrad_eq_fderiv hb ht z w]
      rfl

end CoulombCutoff
