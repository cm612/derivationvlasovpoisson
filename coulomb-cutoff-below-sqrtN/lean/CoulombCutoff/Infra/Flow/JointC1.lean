module

public import CoulombCutoff.Infra.VP.LocalFlow
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import CoulombCutoff.Infra.VP.Characteristics
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Joint `C¹` regularity of the characteristics in the initial time and the point

Auxiliary to node B.2.8 (`characteristic_contDiff_one_joint`, `Long/S2Law/RefDensityFlow.lean`,
rev3 L519-540); no numbered statement of the paper is realised here. For a classical solution `f`
of `eq:vp` with characteristics `φ`, the map `(t, z) ↦ φ_{s,t}(z)` is `C¹` on `ℝ × ℝ⁶`, for every
`s` (the paper uses this without comment).

Route. The flow tools (`hasFDerivAt_timedepFlow_initial`, `Infra/VP/LocalFlow.lean`) give the
result for the flow of a field `(v, G(τ, x))` with `G` jointly continuous, `C¹` in `x` and `∇ₓG`
jointly continuous and *bounded* (`contDiff_vlasovFlow_initial_of_fderiv_bound`). A classical
solution only has `∇ₓE` locally bounded, so we localise: near `(t₀, z₀)`, the arcs
`r ↦ φ_{r,t}(z)` with `r, t` in a window `[a, b]` and `z` near `z₀` stay in a compact set (joint
continuity of `φ`), and the field `G(τ, x) = β(x) E(clamp_{[a,b]} τ, x)` (`β` a smooth bump equal
to `1` on a ball containing these arcs) agrees with `E` along them; so `φ_{s,t}(z)` agrees with
the flow of `(v, G)` near `(t₀, z₀)` by uniqueness (`dist_le_of_solutions_Icc`)
(`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq`). `C¹` being local, this concludes.

Main declarations: `vlasovField_flowHyp_of_fderiv_bound`,
`contDiff_vlasovFlow_initial_of_fderiv_bound`,
`IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq`,
`IsVlasovCharacteristic.contDiff_one_initial`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Filter Topology

section Generic

variable {G : ℝ → Pos → Pos}

/-- Hypotheses of the flow tools for the Vlasov field `(v, G)` of a field `G` jointly continuous,
differentiable in `x`, with `∇ₓG` jointly continuous and bounded by `K`. -/
theorem vlasovField_flowHyp_of_fderiv_bound (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2)
    (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) :
    Continuous (Function.uncurry (vlasovField G)) ∧ (∀ τ, Differentiable ℝ (vlasovField G τ)) ∧
      (Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2) ∧
      ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ 1 + K := by
  refine ⟨?_, fun τ z => (hasFDerivAt_vlasovField ((hGd τ z.1).hasFDerivAt)).differentiableAt,
    ?_, fun τ z => (norm_fderiv_vlasovField_le (hGd τ) z).trans (by linarith [hK τ z.1])⟩
  · have : Continuous fun p : ℝ × Phase => G p.1 p.2.1 :=
      hGc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  · have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2) =
        fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (G p.1) p.2.1) := by
      funext p; rw [fderiv_vlasovField_eq (hGd p.1)]
    rw [e]
    exact continuous_const.add (vlasovLinPart.continuous.comp
      (hDG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

/-- For such a field, the flow `ψ` of `(v, G)` is jointly `C¹` in the initial time and the point:
`(t, z) ↦ ψ_{s,t}(z)` is `C¹` (`hasFDerivAt_timedepFlow_initial`). -/
theorem contDiff_vlasovFlow_initial_of_fderiv_bound
    (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2) (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ) (s : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => ψ s q.1 q.2) := by
  obtain ⟨hFc, hFd, hDF, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + K := ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hKb' : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := fun τ z => by rw [hK']; exact hKb τ z
  exact (hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb' hψ s).1

end Generic

section Char

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- **Localisation of the characteristics.** Near any `(t₀, z₀)`, `(t, z) ↦ φ_{s,t}(z)` agrees
with the flow of a Vlasov field `(v, G)`, `G` jointly continuous, differentiable in `x`, with
`∇ₓG` jointly continuous and bounded: `G(τ, x) = β(x) E(clamp τ, x)`, with the time clamped to a
window `[a, b] ∋ s, t₀ ± 1` and `β` a smooth bump equal to `1` on a ball containing the arcs
`φ_{r,t}(z)`, `r, t ∈ [a, b]`, `|z - z₀| ≤ 1` (compact by joint continuity of `φ`); agreement by
uniqueness (`dist_le_of_solutions_Icc`). -/
theorem IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq (hω : ω = 1 ∨ ω = -1)
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s t₀ : ℝ) (z₀ : Phase) :
    ∃ (G : ℝ → Pos → Pos) (K : ℝ), (Continuous fun p : ℝ × Pos => G p.1 p.2) ∧
      (∀ τ, Differentiable ℝ (G τ)) ∧ (Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) ∧
      (∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) ∧ ∃ ψ : ℝ → ℝ → Phase → Phase,
        IsTimeDepFlow (vlasovField G) ψ ∧
          ∀ᶠ q in 𝓝 (t₀, z₀), φ s q.1 q.2 = ψ s q.1 q.2 := by
  -- the time window
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |s| + |t₀| + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -b := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hab : a ≤ b := by rw [ha]; linarith
  have hsab : s ∈ Icc a b := by
    rw [ha, hb]; constructor
    · have := neg_abs_le s; have := abs_nonneg t₀; linarith
    · have := le_abs_self s; have := abs_nonneg t₀; linarith
  have htab : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), t ∈ Icc a b := fun t ht => by
    rw [ha, hb]; constructor
    · have := neg_abs_le t₀; have := abs_nonneg s; linarith [ht.1]
    · have := le_abs_self t₀; have := abs_nonneg s; linarith [ht.2]
  -- the arcs stay in a ball
  have hφc := IsVlasovCharacteristic.continuous hω hf hφ
  have hS : IsCompact (Icc a b ×ˢ (Icc a b ×ˢ Metric.closedBall z₀ 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall z₀ 1))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max C 0 + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; have := le_max_right C 0; linarith
  have harc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z ∈ Metric.closedBall z₀ 1, ‖φ r t z‖ ≤ R :=
    fun r hr t ht z hz => by
      have := hC (r, t, z) ⟨hr, ht, hz⟩
      rw [hR]; have := le_max_left C 0; linarith
  -- the cut-off field
  obtain ⟨β, hβR⟩ : ∃ β : ContDiffBump (0 : Pos), β.rIn = R ∧ β.rOut = R + 1 :=
    ⟨⟨R, R + 1, hR0, by linarith⟩, rfl, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos → Pos,
      G = fun τ x => β x • clampedSelfField ω f a b τ x := ⟨_, rfl⟩
  have hβc : ContDiff ℝ 1 β := β.contDiff
  have hβd : Differentiable ℝ β := hβc.differentiable one_ne_zero
  have hGc : Continuous fun p : ℝ × Pos => G p.1 p.2 := by
    rw [hG]; exact (hβc.continuous.comp continuous_snd).smul hf.continuous_clampedSelfField
  have hGd : ∀ τ, Differentiable ℝ (G τ) := fun τ => by
    rw [hG]; exact hβd.smul (hf.differentiable_clampedSelfField τ)
  have hDform : ∀ τ x, fderiv ℝ (G τ) x = β x • fderiv ℝ (clampedSelfField ω f a b τ) x +
      (fderiv ℝ β x).smulRight (clampedSelfField ω f a b τ x) := fun τ x => by
    rw [hG]; exact fderiv_smul (hβd x) (hf.differentiable_clampedSelfField τ x)
  have hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have e : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) = fun p =>
        β p.2 • fderiv ℝ (clampedSelfField ω f a b p.1) p.2 +
          (fderiv ℝ β p.2).smulRight (clampedSelfField ω f a b p.1 p.2) :=
      funext fun p => hDform p.1 p.2
    rw [e]
    have h1 := hf.continuous_fderiv_clampedSelfField (a := a) (b := b)
    have h2 := hf.continuous_clampedSelfField (a := a) (b := b)
    have h3 : Continuous (fderiv ℝ β) := hβc.continuous_fderiv one_ne_zero
    have h4 : Continuous β := hβc.continuous
    fun_prop
  -- the bound on `∇ₓG`
  obtain ⟨CE, hCE⟩ := hf.clampedSelfField_bounded hab
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Pos) (R + 1)) |>.exists_bound_of_continuousOn
    hf.field_fderiv_continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (hβc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ max K₁ 0 + max K₂ 0 * max CE 0 := by
    intro τ x
    rw [hDform]
    have hcl := clamp_mem_Icc hab τ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      by_cases hx : ‖x‖ ≤ R + 1
      · have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ K₁ :=
          hK₁ (max a (min b τ), x) ⟨hcl, by simpa using hx⟩
        have h2 : ‖β x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]; exact β.le_one
        calc ‖β x‖ * ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ 1 * K₁ :=
              mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · have h0 : β x = 0 := β.zero_of_le_dist (by rw [hβR.2, dist_zero_right]; linarith)
        rw [h0, norm_zero, zero_mul]; exact le_max_right _ _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hK₂ x).trans (le_max_left _ _)) ((hCE τ x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
  -- the flow of the cut-off field
  obtain ⟨hFc, hFd, -, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ max K₁ 0 + max K₂ 0 * max CE 0 := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + (max K₁ 0 + max K₂ 0 * max CE 0) :=
    ⟨⟨_, by linarith⟩, rfl⟩
  have hL : ∀ τ, LipschitzWith K' (vlasovField G τ) :=
    lipschitzWith_of_fderiv_bound_of_differentiable hFd (fun τ z => by rw [hK']; exact hKb τ z)
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hL
  refine ⟨G, _, hGc, hGd, hDG, hK, ψ, hψ, ?_⟩
  -- agreement with `φ` near `(t₀, z₀)`
  have hagree : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ z ∈ Metric.ball z₀ 1, φ s t z = ψ s t z := by
    intro t ht z hz
    have htab' := htab t ht
    have h1 : ∀ u ∈ Icc a b, HasDerivAt (fun u => φ u t z) (vlasovField G u (φ u t z)) u := by
      intro u hu
      have e : vlasovField G u (φ u t z) = vlasovField (selfField ω f) u (φ u t z) := by
        have hx : (φ u t z).1 ∈ Metric.closedBall (0 : Pos) β.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, hβR.1]
          exact (norm_fst_le (φ u t z)).trans
            (harc u hu t htab' z (Metric.ball_subset_closedBall hz))
        simp only [vlasovField, hG, β.one_of_mem_closedBall hx, one_smul,
          clampedSelfField_eq hu]
      rw [e]; exact hφ.deriv t z u
    have key := dist_le_of_solutions_Icc (F := vlasovField G) (S := univ) (K := K') (c := a)
      (d := b) (fun u _ => (hL u).lipschitzOnWith) h1 (fun _ _ => mem_univ _)
      (fun u _ => hψ.deriv t z u) (fun _ _ => mem_univ _) htab' hsab
    rw [hφ.self, hψ.self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ×ˢ Metric.ball z₀ 1 ∈ 𝓝 (t₀, z₀) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self one_pos⟩
  exact Filter.eventually_of_mem hmem fun q hq => hagree q.1 hq.1 q.2 hq.2

/-- **Joint `C¹` regularity of the characteristics in the initial time and the point.** For a
classical solution and its characteristics, `(t, z) ↦ φ_{s,t}(z)` is `C¹` on `ℝ × ℝ⁶`, for
every `s` (localisation `exists_cutoffFlow_eventuallyEq` and
`contDiff_vlasovFlow_initial_of_fderiv_bound`). -/
theorem IsVlasovCharacteristic.contDiff_one_initial (hω : ω = 1 ∨ ω = -1)
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => φ s q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨G, K, hGc, hGd, hDG, hK, ψ, hψ, heq⟩ :=
    hφ.exists_cutoffFlow_eventuallyEq hω hf s t₀ z₀
  exact (contDiff_vlasovFlow_initial_of_fderiv_bound hGc hGd hDG hK hψ s).contDiffAt
    |>.congr_of_eventuallyEq heq

/- Variants of the preceding lemmas without the hypothesis `ω = ±1` (which they used only to
call `IsVlasovCharacteristic.continuous` and `.comp`, i.e. `continuous_aux`, `comp_aux`). -/

/-- **Localisation of the characteristics.** Near any `(t₀, z₀)`, `(t, z) ↦ φ_{s,t}(z)` agrees
with the flow of a Vlasov field `(v, G)`, `G` jointly continuous, differentiable in `x`, with
`∇ₓG` jointly continuous and bounded: `G(τ, x) = β(x) E(clamp τ, x)`, with the time clamped to a
window `[a, b] ∋ s, t₀ ± 1` and `β` a smooth bump equal to `1` on a ball containing the arcs
`φ_{r,t}(z)`, `r, t ∈ [a, b]`, `|z - z₀| ≤ 1` (compact by joint continuity of `φ`); agreement by
uniqueness (`dist_le_of_solutions_Icc`). -/
theorem IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq_aux (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s t₀ : ℝ) (z₀ : Phase) :
    ∃ (G : ℝ → Pos → Pos) (K : ℝ), (Continuous fun p : ℝ × Pos => G p.1 p.2) ∧
      (∀ τ, Differentiable ℝ (G τ)) ∧ (Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) ∧
      (∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) ∧ ∃ ψ : ℝ → ℝ → Phase → Phase,
        IsTimeDepFlow (vlasovField G) ψ ∧
          ∀ᶠ q in 𝓝 (t₀, z₀), φ s q.1 q.2 = ψ s q.1 q.2 := by
  -- the time window
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |s| + |t₀| + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -b := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hab : a ≤ b := by rw [ha]; linarith
  have hsab : s ∈ Icc a b := by
    rw [ha, hb]; constructor
    · have := neg_abs_le s; have := abs_nonneg t₀; linarith
    · have := le_abs_self s; have := abs_nonneg t₀; linarith
  have htab : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), t ∈ Icc a b := fun t ht => by
    rw [ha, hb]; constructor
    · have := neg_abs_le t₀; have := abs_nonneg s; linarith [ht.1]
    · have := le_abs_self t₀; have := abs_nonneg s; linarith [ht.2]
  -- the arcs stay in a ball
  have hφc := IsVlasovCharacteristic.continuous_aux hf hφ
  have hS : IsCompact (Icc a b ×ˢ (Icc a b ×ˢ Metric.closedBall z₀ 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall z₀ 1))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max C 0 + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; have := le_max_right C 0; linarith
  have harc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z ∈ Metric.closedBall z₀ 1, ‖φ r t z‖ ≤ R :=
    fun r hr t ht z hz => by
      have := hC (r, t, z) ⟨hr, ht, hz⟩
      rw [hR]; have := le_max_left C 0; linarith
  -- the cut-off field
  obtain ⟨β, hβR⟩ : ∃ β : ContDiffBump (0 : Pos), β.rIn = R ∧ β.rOut = R + 1 :=
    ⟨⟨R, R + 1, hR0, by linarith⟩, rfl, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos → Pos,
      G = fun τ x => β x • clampedSelfField ω f a b τ x := ⟨_, rfl⟩
  have hβc : ContDiff ℝ 1 β := β.contDiff
  have hβd : Differentiable ℝ β := hβc.differentiable one_ne_zero
  have hGc : Continuous fun p : ℝ × Pos => G p.1 p.2 := by
    rw [hG]; exact (hβc.continuous.comp continuous_snd).smul hf.continuous_clampedSelfField
  have hGd : ∀ τ, Differentiable ℝ (G τ) := fun τ => by
    rw [hG]; exact hβd.smul (hf.differentiable_clampedSelfField τ)
  have hDform : ∀ τ x, fderiv ℝ (G τ) x = β x • fderiv ℝ (clampedSelfField ω f a b τ) x +
      (fderiv ℝ β x).smulRight (clampedSelfField ω f a b τ x) := fun τ x => by
    rw [hG]; exact fderiv_smul (hβd x) (hf.differentiable_clampedSelfField τ x)
  have hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have e : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) = fun p =>
        β p.2 • fderiv ℝ (clampedSelfField ω f a b p.1) p.2 +
          (fderiv ℝ β p.2).smulRight (clampedSelfField ω f a b p.1 p.2) :=
      funext fun p => hDform p.1 p.2
    rw [e]
    have h1 := hf.continuous_fderiv_clampedSelfField (a := a) (b := b)
    have h2 := hf.continuous_clampedSelfField (a := a) (b := b)
    have h3 : Continuous (fderiv ℝ β) := hβc.continuous_fderiv one_ne_zero
    have h4 : Continuous β := hβc.continuous
    fun_prop
  -- the bound on `∇ₓG`
  obtain ⟨CE, hCE⟩ := hf.clampedSelfField_bounded hab
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Pos) (R + 1)) |>.exists_bound_of_continuousOn
    hf.field_fderiv_continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (hβc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ max K₁ 0 + max K₂ 0 * max CE 0 := by
    intro τ x
    rw [hDform]
    have hcl := clamp_mem_Icc hab τ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      by_cases hx : ‖x‖ ≤ R + 1
      · have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ K₁ :=
          hK₁ (max a (min b τ), x) ⟨hcl, by simpa using hx⟩
        have h2 : ‖β x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]; exact β.le_one
        calc ‖β x‖ * ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ 1 * K₁ :=
              mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · have h0 : β x = 0 := β.zero_of_le_dist (by rw [hβR.2, dist_zero_right]; linarith)
        rw [h0, norm_zero, zero_mul]; exact le_max_right _ _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hK₂ x).trans (le_max_left _ _)) ((hCE τ x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
  -- the flow of the cut-off field
  obtain ⟨hFc, hFd, -, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ max K₁ 0 + max K₂ 0 * max CE 0 := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + (max K₁ 0 + max K₂ 0 * max CE 0) :=
    ⟨⟨_, by linarith⟩, rfl⟩
  have hL : ∀ τ, LipschitzWith K' (vlasovField G τ) :=
    lipschitzWith_of_fderiv_bound_of_differentiable hFd (fun τ z => by rw [hK']; exact hKb τ z)
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hL
  refine ⟨G, _, hGc, hGd, hDG, hK, ψ, hψ, ?_⟩
  -- agreement with `φ` near `(t₀, z₀)`
  have hagree : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ z ∈ Metric.ball z₀ 1, φ s t z = ψ s t z := by
    intro t ht z hz
    have htab' := htab t ht
    have h1 : ∀ u ∈ Icc a b, HasDerivAt (fun u => φ u t z) (vlasovField G u (φ u t z)) u := by
      intro u hu
      have e : vlasovField G u (φ u t z) = vlasovField (selfField ω f) u (φ u t z) := by
        have hx : (φ u t z).1 ∈ Metric.closedBall (0 : Pos) β.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, hβR.1]
          exact (norm_fst_le (φ u t z)).trans
            (harc u hu t htab' z (Metric.ball_subset_closedBall hz))
        simp only [vlasovField, hG, β.one_of_mem_closedBall hx, one_smul,
          clampedSelfField_eq hu]
      rw [e]; exact hφ.deriv t z u
    have key := dist_le_of_solutions_Icc (F := vlasovField G) (S := univ) (K := K') (c := a)
      (d := b) (fun u _ => (hL u).lipschitzOnWith) h1 (fun _ _ => mem_univ _)
      (fun u _ => hψ.deriv t z u) (fun _ _ => mem_univ _) htab' hsab
    rw [hφ.self, hψ.self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ×ˢ Metric.ball z₀ 1 ∈ 𝓝 (t₀, z₀) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self one_pos⟩
  exact Filter.eventually_of_mem hmem fun q hq => hagree q.1 hq.1 q.2 hq.2

/- Window variant of `exists_cutoffFlow_eventuallyEq`: the agreement `φ_{r,t} z = ψ_{r,t} z` holds for
all `r` in a time window and `(t, z)` near `(t₀, z₀)`; no hypothesis `ω = ±1`. -/

/-- **Localisation of the characteristics.** Near any `(t₀, z₀)`, `(t, z) ↦ φ_{s,t}(z)` agrees
with the flow of a Vlasov field `(v, G)`, `G` jointly continuous, differentiable in `x`, with
`∇ₓG` jointly continuous and bounded: `G(τ, x) = β(x) E(clamp τ, x)`, with the time clamped to a
window `[a, b] ∋ s, t₀ ± 1` and `β` a smooth bump equal to `1` on a ball containing the arcs
`φ_{r,t}(z)`, `r, t ∈ [a, b]`, `|z - z₀| ≤ 1` (compact by joint continuity of `φ`); agreement by
uniqueness (`dist_le_of_solutions_Icc`). -/
theorem IsVlasovCharacteristic.exists_cutoffFlow_eventuallyEq_window (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (t₀ : ℝ) (z₀ : Phase) :
    ∃ (G : ℝ → Pos → Pos) (K : ℝ), (Continuous fun p : ℝ × Pos => G p.1 p.2) ∧
      (∀ τ, Differentiable ℝ (G τ)) ∧ (Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) ∧
      (∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) ∧ ∃ ψ : ℝ → ℝ → Phase → Phase,
        IsTimeDepFlow (vlasovField G) ψ ∧
          ∀ᶠ q in 𝓝 (t₀, z₀), ∀ r ∈ Ioo (t₀ - 1) (t₀ + 1), φ r q.1 q.2 = ψ r q.1 q.2 := by
  -- the time window
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |t₀| + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -b := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hab : a ≤ b := by rw [ha]; linarith
  have htab : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), t ∈ Icc a b := fun t ht => by
    rw [ha, hb]; constructor
    · have := neg_abs_le t₀; linarith [ht.1]
    · have := le_abs_self t₀; linarith [ht.2]
  -- the arcs stay in a ball
  have hφc := IsVlasovCharacteristic.continuous_aux hf hφ
  have hS : IsCompact (Icc a b ×ˢ (Icc a b ×ˢ Metric.closedBall z₀ 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall z₀ 1))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max C 0 + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; have := le_max_right C 0; linarith
  have harc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z ∈ Metric.closedBall z₀ 1, ‖φ r t z‖ ≤ R :=
    fun r hr t ht z hz => by
      have := hC (r, t, z) ⟨hr, ht, hz⟩
      rw [hR]; have := le_max_left C 0; linarith
  -- the cut-off field
  obtain ⟨β, hβR⟩ : ∃ β : ContDiffBump (0 : Pos), β.rIn = R ∧ β.rOut = R + 1 :=
    ⟨⟨R, R + 1, hR0, by linarith⟩, rfl, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos → Pos,
      G = fun τ x => β x • clampedSelfField ω f a b τ x := ⟨_, rfl⟩
  have hβc : ContDiff ℝ 1 β := β.contDiff
  have hβd : Differentiable ℝ β := hβc.differentiable one_ne_zero
  have hGc : Continuous fun p : ℝ × Pos => G p.1 p.2 := by
    rw [hG]; exact (hβc.continuous.comp continuous_snd).smul hf.continuous_clampedSelfField
  have hGd : ∀ τ, Differentiable ℝ (G τ) := fun τ => by
    rw [hG]; exact hβd.smul (hf.differentiable_clampedSelfField τ)
  have hDform : ∀ τ x, fderiv ℝ (G τ) x = β x • fderiv ℝ (clampedSelfField ω f a b τ) x +
      (fderiv ℝ β x).smulRight (clampedSelfField ω f a b τ x) := fun τ x => by
    rw [hG]; exact fderiv_smul (hβd x) (hf.differentiable_clampedSelfField τ x)
  have hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have e : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) = fun p =>
        β p.2 • fderiv ℝ (clampedSelfField ω f a b p.1) p.2 +
          (fderiv ℝ β p.2).smulRight (clampedSelfField ω f a b p.1 p.2) :=
      funext fun p => hDform p.1 p.2
    rw [e]
    have h1 := hf.continuous_fderiv_clampedSelfField (a := a) (b := b)
    have h2 := hf.continuous_clampedSelfField (a := a) (b := b)
    have h3 : Continuous (fderiv ℝ β) := hβc.continuous_fderiv one_ne_zero
    have h4 : Continuous β := hβc.continuous
    fun_prop
  -- the bound on `∇ₓG`
  obtain ⟨CE, hCE⟩ := hf.clampedSelfField_bounded hab
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Pos) (R + 1)) |>.exists_bound_of_continuousOn
    hf.field_fderiv_continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (hβc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ max K₁ 0 + max K₂ 0 * max CE 0 := by
    intro τ x
    rw [hDform]
    have hcl := clamp_mem_Icc hab τ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      by_cases hx : ‖x‖ ≤ R + 1
      · have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ K₁ :=
          hK₁ (max a (min b τ), x) ⟨hcl, by simpa using hx⟩
        have h2 : ‖β x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]; exact β.le_one
        calc ‖β x‖ * ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ 1 * K₁ :=
              mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · have h0 : β x = 0 := β.zero_of_le_dist (by rw [hβR.2, dist_zero_right]; linarith)
        rw [h0, norm_zero, zero_mul]; exact le_max_right _ _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hK₂ x).trans (le_max_left _ _)) ((hCE τ x).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
  -- the flow of the cut-off field
  obtain ⟨hFc, hFd, -, hKb⟩ := vlasovField_flowHyp_of_fderiv_bound hGc hGd hDG hK
  have hK0 : 0 ≤ max K₁ 0 + max K₂ 0 * max CE 0 := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + (max K₁ 0 + max K₂ 0 * max CE 0) :=
    ⟨⟨_, by linarith⟩, rfl⟩
  have hL : ∀ τ, LipschitzWith K' (vlasovField G τ) :=
    lipschitzWith_of_fderiv_bound_of_differentiable hFd (fun τ z => by rw [hK']; exact hKb τ z)
  obtain ⟨ψ, hψ⟩ := exists_flow_of_lipschitz_timedep hFc hL
  refine ⟨G, _, hGc, hGd, hDG, hK, ψ, hψ, ?_⟩
  -- agreement with `φ` near `(t₀, z₀)`
  have hagree : ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ z ∈ Metric.ball z₀ 1, ∀ r ∈ Ioo (t₀ - 1) (t₀ + 1),
      φ r t z = ψ r t z := by
    intro t ht z hz r hr
    have htab' := htab t ht
    have h1 : ∀ u ∈ Icc a b, HasDerivAt (fun u => φ u t z) (vlasovField G u (φ u t z)) u := by
      intro u hu
      have e : vlasovField G u (φ u t z) = vlasovField (selfField ω f) u (φ u t z) := by
        have hx : (φ u t z).1 ∈ Metric.closedBall (0 : Pos) β.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, hβR.1]
          exact (norm_fst_le (φ u t z)).trans
            (harc u hu t htab' z (Metric.ball_subset_closedBall hz))
        simp only [vlasovField, hG, β.one_of_mem_closedBall hx, one_smul,
          clampedSelfField_eq hu]
      rw [e]; exact hφ.deriv t z u
    have key := dist_le_of_solutions_Icc (F := vlasovField G) (S := univ) (K := K') (c := a)
      (d := b) (fun u _ => (hL u).lipschitzOnWith) h1 (fun _ _ => mem_univ _)
      (fun u _ => hψ.deriv t z u) (fun _ _ => mem_univ _) htab' (htab r hr)
    rw [hφ.self, hψ.self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  have hmem : Ioo (t₀ - 1) (t₀ + 1) ×ˢ Metric.ball z₀ 1 ∈ 𝓝 (t₀, z₀) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨by linarith, by linarith⟩, Metric.mem_ball_self one_pos⟩
  exact Filter.eventually_of_mem hmem fun q hq r hr => hagree q.1 hq.1 q.2 hq.2 r hr

/-- **Joint `C¹` regularity of the characteristics in the initial time and the point.** For a
classical solution and its characteristics, `(t, z) ↦ φ_{s,t}(z)` is `C¹` on `ℝ × ℝ⁶`, for
every `s` (localisation `exists_cutoffFlow_eventuallyEq` and
`contDiff_vlasovFlow_initial_of_fderiv_bound`). -/
theorem IsVlasovCharacteristic.contDiff_one_initial_aux (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (s : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => φ s q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨G, K, hGc, hGd, hDG, hK, ψ, hψ, heq⟩ :=
    hφ.exists_cutoffFlow_eventuallyEq_aux hf s t₀ z₀
  exact (contDiff_vlasovFlow_initial_of_fderiv_bound hGc hGd hDG hK hψ s).contDiffAt
    |>.congr_of_eventuallyEq heq

end Char

end CoulombCutoff
