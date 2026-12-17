module

public import CoulombCutoff.Infra.Flow.JointC1
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Joint differentiability of `∇φ_{s,t}(z)` in the initial time and the point

Auxiliary to node B.2.8 (`characteristic_fderiv_differentiableAt_long`,
`Long/S2Law/RefDensityFlow.lean`, rev3 L519-540); no numbered statement of the paper is realised
here. For a classical solution `f` of `eq:vp` with characteristics `φ`, the map
`(t, z) ↦ ∇φ_{s,t}(z)` is differentiable at `(t₀, z₀)` as soon as `φ_{t₀,s}` is twice
differentiable at `φ_{s,t₀}(z₀)` (the paper uses this without comment, rev3 L530-533).

Route (differs from the sketch of the B.2.8 docstring: no joint continuity of `∇²ₓE`, no second
variation). Write `∇φ_{s,t}(z) = (J(t, φ_{s,t} z))⁻¹` with `J(t, y) = ∇φ_{t,s}(y)` (final time
varying). `J` has the partial derivative `∂ₜJ = ∇F(t, φ_{t,s} y) ∘ J(t, y)` everywhere, jointly
continuous (`flow_fderiv_hasDerivAt_of_continuous`, `continuous_fderiv_timedepFlow_final`), and
`J(t₀, ·)` is differentiable at `y₀` by hypothesis; one continuous partial plus the other at the
point give differentiability (`hasFDerivAt_uncurry_of_hasDerivAt_fst`, mean value inequality in
`t`). Ring inversion is differentiable at units (`DifferentiableAt.inverse`) and
`(t, z) ↦ (t, φ_{s,t} z)` is `C¹` (`hasFDerivAt_timedepFlow_initial`). For characteristics of a
classical solution, localise to the flow `ψ` of a cut-off field
(`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq`); `ψ_{t₀,s} = φ_{t₀,s}` near
`φ_{s,t₀}(z₀)` by the group laws, which transfers the hypothesis.

Main declarations: `hasFDerivAt_uncurry_of_hasDerivAt_fst`,
`differentiableAt_fderiv_timedepFlow_initial`,
`IsVlasovCharacteristic.differentiableAt_fderiv_initial`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Filter Topology Asymptotics

section Partial

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Differentiability from partial derivatives, one of them only at the point.** If
`∂ₜ g(t, y) = g₁(t, y)` exists near `(t₀, y₀)` and `g₁` is continuous at `(t₀, y₀)`, and `g t₀` has
derivative `L` at `y₀`, then `(t, y) ↦ g t y` has derivative `(h, k) ↦ h g₁(t₀, y₀) + L k` at
`(t₀, y₀)` (mean value inequality in `t` on `[t₀, t] × {y}`). -/
theorem hasFDerivAt_uncurry_of_hasDerivAt_fst {g g₁ : ℝ → E → V} {L : E →L[ℝ] V} {t₀ : ℝ}
    {y₀ : E} (h1 : ∀ᶠ p in 𝓝 (t₀, y₀), HasDerivAt (g · p.2) (g₁ p.1 p.2) p.1)
    (hc : ContinuousAt (fun p : ℝ × E => g₁ p.1 p.2) (t₀, y₀)) (h2 : HasFDerivAt (g t₀) L y₀) :
    HasFDerivAt (fun p : ℝ × E => g p.1 p.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g₁ t₀ y₀)).coprod L) (t₀, y₀) := by
  rw [hasFDerivAt_iff_isLittleO]
  have hB : (fun p : ℝ × E => g t₀ p.2 - g t₀ y₀ - L (p.2 - y₀)) =o[𝓝 (t₀, y₀)]
      fun p => p - (t₀, y₀) := by
    have := h2.isLittleO.comp_tendsto (continuous_snd.tendsto (t₀, y₀))
    refine this.trans_isBigO (isBigO_of_le _ fun p => ?_)
    simp only [Function.comp_apply]
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hA : (fun p : ℝ × E => g p.1 p.2 - g t₀ p.2 - (p.1 - t₀) • g₁ t₀ y₀) =o[𝓝 (t₀, y₀)]
      fun p => p - (t₀, y₀) := by
    rw [isLittleO_iff]
    intro c hc0
    obtain ⟨δ₁, hδ₁, hδ₁h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨δ₂, hδ₂, hδ₂h⟩ := Metric.continuousAt_iff.1 hc c hc0
    filter_upwards [Metric.ball_mem_nhds (t₀, y₀) (lt_min hδ₁ hδ₂)] with p hp
    rw [Metric.mem_ball] at hp
    have hsub : ∀ σ ∈ uIcc t₀ p.1, dist (σ, p.2) (t₀, y₀) < min δ₁ δ₂ := by
      intro σ hσ
      refine lt_of_le_of_lt ?_ hp
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le_max ?_ le_rfl
      show |σ - t₀| ≤ |p.1 - t₀|
      exact abs_sub_left_of_mem_uIcc hσ
    have hd : ∀ σ ∈ uIcc t₀ p.1, HasDerivWithinAt (fun σ => g σ p.2 - σ • g₁ t₀ y₀)
        (g₁ σ p.2 - g₁ t₀ y₀) (uIcc t₀ p.1) σ := by
      intro σ hσ
      have hm := hδ₁h (σ, p.2) (lt_of_lt_of_le (hsub σ hσ) (min_le_left _ _))
      have := hm.sub ((hasDerivAt_id σ).smul_const (g₁ t₀ y₀))
      simp only [id, one_smul] at this
      exact this.hasDerivWithinAt
    have hb : ∀ σ ∈ uIcc t₀ p.1, ‖g₁ σ p.2 - g₁ t₀ y₀‖ ≤ c := by
      intro σ hσ
      have := hδ₂h (lt_of_lt_of_le (hsub σ hσ) (min_le_right _ _))
      rw [dist_eq_norm] at this
      exact this.le
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc t₀ p.1)
      left_mem_uIcc right_mem_uIcc
    have e : g p.1 p.2 - g t₀ p.2 - (p.1 - t₀) • g₁ t₀ y₀ =
        (g p.1 p.2 - p.1 • g₁ t₀ y₀) - (g t₀ p.2 - t₀ • g₁ t₀ y₀) := by
      rw [sub_smul]; abel
    rw [e]
    refine key.trans (mul_le_mul_of_nonneg_left ?_ hc0.le)
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [norm_sub_rev]
    exact le_max_left _ _
  have e : (fun p : ℝ × E => g p.1 p.2 - g t₀ y₀ -
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g₁ t₀ y₀)).coprod L) (p - (t₀, y₀))) =
      fun p => (g p.1 p.2 - g t₀ p.2 - (p.1 - t₀) • g₁ t₀ y₀) +
        (g t₀ p.2 - g t₀ y₀ - L (p.2 - y₀)) := by
    funext p
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Prod.fst_sub, Prod.snd_sub]
    abel
  rw [e]
  exact hA.add hB
end Partial

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Differentiability of `(t, x) ↦ ∇φ_{s,t}(x)`** for the flow of a field `F` jointly continuous,
`C¹` in `x` with `∇ₓF` jointly continuous and bounded, at a point `(t₀, z₀)` such that
`∇φ_{t₀,s}` is differentiable at `φ_{s,t₀}(z₀)`. Route: `∇φ_{s,t}(x) = (∇φ_{t,s}(φ_{s,t} x))⁻¹`,
the forward derivative `(t, y) ↦ ∇φ_{t,s}(y)` has the continuous partial
`∂ₜ = ∇F(t, φ_{t,s} y) ∘ ∇φ_{t,s}(y)` (`hasFDerivAt_uncurry_of_hasDerivAt_fst`). -/
theorem differentiableAt_fderiv_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s t₀ : ℝ) (z₀ : E) (h2 : DifferentiableAt ℝ (fderiv ℝ (φ t₀ s)) (φ s t₀ z₀)) :
    DifferentiableAt ℝ (fun q : ℝ × E => fderiv ℝ (φ s q.1) q.2) (t₀, z₀) := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hcomp := timedepFlow_comp hFc hLip hφ
  have hdiff : ∀ r t, Differentiable ℝ (φ r t) := fun r t =>
    (flow_fderiv_continuous_bound hFc hFd hDF hK hφ r t).1
  have hjc := hφ.continuous_joint hLip
  -- the forward derivative `J(t, y) = ∇φ_{t,s}(y)` is differentiable at `(t₀, φ s t₀ z₀)`
  have hJ : DifferentiableAt ℝ (fun p : ℝ × E => fderiv ℝ (φ p.1 s) p.2) (t₀, φ s t₀ z₀) := by
    have hc : Continuous fun p : ℝ × E =>
        (fderiv ℝ (F p.1) (φ p.1 s p.2)).comp (fderiv ℝ (φ p.1 s) p.2) := by
      have h1 : Continuous fun p : ℝ × E => φ p.1 s p.2 :=
        hjc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      exact (hDF.comp (continuous_fst.prodMk h1)).clm_comp
        (continuous_fderiv_timedepFlow_final hFc hFd hDF hK hφ s)
    exact (hasFDerivAt_uncurry_of_hasDerivAt_fst (g := fun t y => fderiv ℝ (φ t s) y)
      (g₁ := fun t y => (fderiv ℝ (F t) (φ t s y)).comp (fderiv ℝ (φ t s) y))
      (Eventually.of_forall fun p =>
        flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s p.2 p.1)
      hc.continuousAt h2.hasFDerivAt).differentiableAt
  -- `∇φ_{s,t}(x) = (∇φ_{t,s}(φ s t x))⁻¹`
  have hinv : ∀ (t : ℝ) (x : E), IsUnit (fderiv ℝ (φ t s) (φ s t x)) ∧
      fderiv ℝ (φ s t) x = Ring.inverse (fderiv ℝ (φ t s) (φ s t x)) := by
    intro t x
    have h1 : ∀ y, φ t s (φ s t y) = y := fun y => by rw [← hcomp t s t y, hφ.self]
    have h2 : ∀ y, φ s t (φ t s y) = y := fun y => by rw [← hcomp s t s y, hφ.self]
    have hAB : (fderiv ℝ (φ t s) (φ s t x)).comp (fderiv ℝ (φ s t) x) =
        ContinuousLinearMap.id ℝ E := by
      have := (hdiff t s (φ s t x)).hasFDerivAt.comp x (hdiff s t x).hasFDerivAt
      have e : (φ t s ∘ φ s t) = id := funext h1
      rw [e] at this
      exact this.unique (hasFDerivAt_id x)
    have hBA : (fderiv ℝ (φ s t) x).comp (fderiv ℝ (φ t s) (φ s t x)) =
        ContinuousLinearMap.id ℝ E := by
      have := (hdiff s t (φ t s (φ s t x))).hasFDerivAt.comp (φ s t x)
        (hdiff t s (φ s t x)).hasFDerivAt
      rw [h1 x] at this
      have e : (φ s t ∘ φ t s) = id := funext h2
      rw [e] at this
      exact this.unique (hasFDerivAt_id _)
    let u : (E →L[ℝ] E)ˣ := ⟨_, _, hAB, hBA⟩
    refine ⟨⟨u, rfl⟩, ?_⟩
    have : Ring.inverse (u : E →L[ℝ] E) = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) := Ring.inverse_unit u
    exact this.symm
  have e : (fun q : ℝ × E => fderiv ℝ (φ s q.1) q.2) = fun q =>
      Ring.inverse ((fun p : ℝ × E => fderiv ℝ (φ p.1 s) p.2)
        ((fun q : ℝ × E => (q.1, φ s q.1 q.2)) q)) := by
    funext q
    exact (hinv q.1 q.2).2
  rw [e]
  have hin : DifferentiableAt ℝ (fun q : ℝ × E => (q.1, φ s q.1 q.2)) (t₀, z₀) :=
    differentiableAt_fst.prodMk
      (((hasFDerivAt_timedepFlow_initial hFc hFd hDF hK hφ s).1.differentiable one_ne_zero) _)
  have hcomp' : DifferentiableAt ℝ (fun q : ℝ × E => fderiv ℝ (φ q.1 s) (φ s q.1 q.2)) (t₀, z₀) :=
    hJ.comp (t₀, z₀) hin (g := fun p : ℝ × E => fderiv ℝ (φ p.1 s) p.2)
  exact hcomp'.inverse (hinv t₀ z₀).1

end General

section Char

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- **Differentiability of `(t, z) ↦ ∇φ_{s,t}(z)` for the characteristics** of a classical
solution, at `(t₀, z₀)` such that `∇φ_{t₀,s}` is differentiable at `φ_{s,t₀}(z₀)`: localisation
(`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq`) to the flow `ψ` of a cut-off field, with
`ψ_{t₀,s} = φ_{t₀,s}` near `φ_{s,t₀}(z₀)` (group laws), and
`differentiableAt_fderiv_timedepFlow_initial`. -/
theorem IsVlasovCharacteristic.differentiableAt_fderiv_initial (hω : ω = 1 ∨ ω = -1)
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s t₀ : ℝ) (z₀ : Phase)
    (h2 : DifferentiableAt ℝ (fderiv ℝ (φ t₀ s)) (φ s t₀ z₀)) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => fderiv ℝ (φ s q.1) q.2) (t₀, z₀) := by
  obtain ⟨G, K, hGc, hGd, hDG, hK, ψ, hψ, heq⟩ :=
    hφ.exists_cutoffFlow_eventuallyEq hω hf s t₀ z₀
  obtain ⟨hFc, hFd, hDF, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + K := ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hKb' : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := fun τ z => by
    rw [hK']; exact hKb τ z
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb'
  have hψcomp := timedepFlow_comp hFc hLip hψ
  -- the slices of a neighbourhood of `q`
  have hslice : ∀ q : ℝ × Phase, Tendsto (fun z : Phase => (q.1, z)) (𝓝 q.2) (𝓝 q) := by
    intro q
    have := (continuous_const.prodMk continuous_id : Continuous fun z : Phase => (q.1, z)).tendsto
      q.2
    rwa [Prod.mk.eta] at this
  -- the derivatives in the point agree near `(t₀, z₀)`
  have hfd : (fun q : ℝ × Phase => fderiv ℝ (φ s q.1) q.2) =ᶠ[𝓝 (t₀, z₀)]
      fun q => fderiv ℝ (ψ s q.1) q.2 := by
    filter_upwards [heq.eventually_nhds] with q hq
    have : φ s q.1 =ᶠ[𝓝 q.2] ψ s q.1 := (hslice q).eventually hq
    exact this.fderiv_eq
  -- `ψ t₀ s = φ t₀ s` near `φ s t₀ z₀`
  have hU : ∀ᶠ z in 𝓝 z₀, φ s t₀ z = ψ s t₀ z := (hslice (t₀, z₀)).eventually heq
  have hy : φ s t₀ z₀ = ψ s t₀ z₀ := hU.self_of_nhds
  have hφc : Continuous (φ t₀ s) :=
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hback : φ t₀ s (φ s t₀ z₀) = z₀ := by rw [hφ.comp hω hf, hφ.self]
  have hV : ∀ᶠ y in 𝓝 (φ s t₀ z₀), φ s t₀ (φ t₀ s y) = ψ s t₀ (φ t₀ s y) := by
    have := hφc.continuousAt (x := φ s t₀ z₀) |>.tendsto
    rw [hback] at this
    exact this.eventually hU
  have hagree : ψ t₀ s =ᶠ[𝓝 (φ s t₀ z₀)] φ t₀ s := by
    filter_upwards [hV] with y hy'
    have h1 : φ s t₀ (φ t₀ s y) = y := by rw [hφ.comp hω hf, hφ.self]
    rw [h1] at hy'
    have h3 := hψcomp t₀ s t₀ (φ t₀ s y)
    rw [hψ.self, ← hy'] at h3
    exact h3.symm
  have h2' : DifferentiableAt ℝ (fderiv ℝ (ψ t₀ s)) (ψ s t₀ z₀) := by
    rw [← hy]
    exact h2.congr_of_eventuallyEq hagree.fderiv
  exact (differentiableAt_fderiv_timedepFlow_initial hFc hFd hDF hKb' hψ s t₀ z₀ h2')
    |>.congr_of_eventuallyEq hfd

/- Variant of `differentiableAt_fderiv_initial` without the hypothesis `ω = ±1`. -/

/-- **Differentiability of `(t, z) ↦ ∇φ_{s,t}(z)` for the characteristics** of a classical
solution, at `(t₀, z₀)` such that `∇φ_{t₀,s}` is differentiable at `φ_{s,t₀}(z₀)`: localisation
(`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq`) to the flow `ψ` of a cut-off field, with
`ψ_{t₀,s} = φ_{t₀,s}` near `φ_{s,t₀}(z₀)` (group laws), and
`differentiableAt_fderiv_timedepFlow_initial`. -/
theorem IsVlasovCharacteristic.differentiableAt_fderiv_initial_aux (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s t₀ : ℝ) (z₀ : Phase)
    (h2 : DifferentiableAt ℝ (fderiv ℝ (φ t₀ s)) (φ s t₀ z₀)) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => fderiv ℝ (φ s q.1) q.2) (t₀, z₀) := by
  obtain ⟨G, K, hGc, hGd, hDG, hK, ψ, hψ, heq⟩ :=
    hφ.exists_cutoffFlow_eventuallyEq_aux hf s t₀ z₀
  obtain ⟨hFc, hFd, hDF, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + K := ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hKb' : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := fun τ z => by
    rw [hK']; exact hKb τ z
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb'
  have hψcomp := timedepFlow_comp hFc hLip hψ
  -- the slices of a neighbourhood of `q`
  have hslice : ∀ q : ℝ × Phase, Tendsto (fun z : Phase => (q.1, z)) (𝓝 q.2) (𝓝 q) := by
    intro q
    have := (continuous_const.prodMk continuous_id : Continuous fun z : Phase => (q.1, z)).tendsto
      q.2
    rwa [Prod.mk.eta] at this
  -- the derivatives in the point agree near `(t₀, z₀)`
  have hfd : (fun q : ℝ × Phase => fderiv ℝ (φ s q.1) q.2) =ᶠ[𝓝 (t₀, z₀)]
      fun q => fderiv ℝ (ψ s q.1) q.2 := by
    filter_upwards [heq.eventually_nhds] with q hq
    have : φ s q.1 =ᶠ[𝓝 q.2] ψ s q.1 := (hslice q).eventually hq
    exact this.fderiv_eq
  -- `ψ t₀ s = φ t₀ s` near `φ s t₀ z₀`
  have hU : ∀ᶠ z in 𝓝 z₀, φ s t₀ z = ψ s t₀ z := (hslice (t₀, z₀)).eventually heq
  have hy : φ s t₀ z₀ = ψ s t₀ z₀ := hU.self_of_nhds
  have hφc : Continuous (φ t₀ s) :=
    (IsVlasovCharacteristic.continuous_aux hf hφ).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hback : φ t₀ s (φ s t₀ z₀) = z₀ := by rw [hφ.comp_aux hf, hφ.self]
  have hV : ∀ᶠ y in 𝓝 (φ s t₀ z₀), φ s t₀ (φ t₀ s y) = ψ s t₀ (φ t₀ s y) := by
    have := hφc.continuousAt (x := φ s t₀ z₀) |>.tendsto
    rw [hback] at this
    exact this.eventually hU
  have hagree : ψ t₀ s =ᶠ[𝓝 (φ s t₀ z₀)] φ t₀ s := by
    filter_upwards [hV] with y hy'
    have h1 : φ s t₀ (φ t₀ s y) = y := by rw [hφ.comp_aux hf, hφ.self]
    rw [h1] at hy'
    have h3 := hψcomp t₀ s t₀ (φ t₀ s y)
    rw [hψ.self, ← hy'] at h3
    exact h3.symm
  have h2' : DifferentiableAt ℝ (fderiv ℝ (ψ t₀ s)) (ψ s t₀ z₀) := by
    rw [← hy]
    exact h2.congr_of_eventuallyEq hagree.fderiv
  exact (differentiableAt_fderiv_timedepFlow_initial hFc hFd hDF hKb' hψ s t₀ z₀ h2')
    |>.congr_of_eventuallyEq hfd

end Char

end CoulombCutoff
