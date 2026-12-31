module

public import ChaosF.Level1.Proofs.ConvexityDefect
public import ChaosF.Level1.Proofs.ShellSum
public import ChaosF.Level1.Proofs.TreeMean
public import ChaosF.Level1.Proofs.BoundaryVolume
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.5-1.6: local action lemma, sub-claims of `new:prop`

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  6 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-! ## 1.5  F23: local action lemma `ad:lemma`, `ad:sum`, `ad:iter` (L846-1100) -/

/-- **1.5a `convexity_defect_hessian`** (L1, L860-900): `φ` convex, `C²`, `1`-Lipschitz on `ℝ²`; `Zi, Zj` two `C²` curves (`Z_i = (τ, P(X_i - tb))`), `Zθ = (1-θ)Zj + θ Zi`,
`z = (1-θ)φ(Zj) + θ φ(Zi) - φ(Zθ)`, `K_X = D²φ(X)[X', X']`.  Then for all `τ`, `θ ∈ [0,1]`: `0 ≤ z ≤ 2θ(1-θ)‖Zi - Zj‖`, `|z'| ≤ 2 max(‖Zi'‖,‖Zj'‖)`, and
`K_θ ≤ (1-θ)K_j + θ K_i - z'' + 2(‖Zi''‖ + ‖Zj''‖)`.
Route: `‖∇φ‖ ≤ 1` (Lipschitz and `C¹`), `z ≥ 0` is convexity (`ConvexOn.map_add_le`-type, here Jensen for two points), `z ≤ 2θ(1-θ)r` by `z = (1-θ)(φ Zj - φ Zθ) + θ(φ Zi - φ Zθ)` and `‖Zθ - Zj‖ = θ‖Zi-Zj‖`;
`z' = (1-θ)G_j·Zj' + θ G_i·Zi' - G_θ·Zθ'` and `z'' = (1-θ)(K_j + G_j·Zj'') + θ(K_i + G_i·Zi'') - (K_θ + G_θ·Zθ'')` (chain rule twice for `C²` `φ`), `|E| ≤ 2((1-θ)‖Zj''‖ + θ‖Zi''‖)`.  About 80 lines.
Edges: `θ = 0, 1` (then `z = 0`); `Zi = Zj` (`z = 0`); `K_i` may be negative only if `φ` is not convex, here `K ≥ 0`; `‖·‖` the Euclidean norm of `ℝ²`; the first component of `Z'` is `1` in the paper (not used).
`C²` of `φ` is the only smoothness used (the paper smooths by mollification, Part D `Infra/Convex/Mollifier.lean`).  Compare the paper: `h_i = Z_i'`, `|h_i'| = |P v_i'|`. [R] -/
theorem convexity_defect_hessian (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hconv : ConvexOn ℝ univ φ) (hlip : LipschitzWith 1 φ)
    (Zi Zj : ℝ → EuclideanSpace ℝ (Fin 2)) (hZi : ContDiff ℝ 2 Zi) (hZj : ContDiff ℝ 2 Zj)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    have Zθ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => (1 - θ) • Zj τ + θ • Zi τ
    have z : ℝ → ℝ := fun τ => (1 - θ) * φ (Zj τ) + θ * φ (Zi τ) - φ (Zθ τ)
    have K : (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ := fun Z τ =>
      iteratedFDeriv ℝ 2 φ (Z τ) ![deriv Z τ, deriv Z τ]
    0 ≤ z τ ∧ z τ ≤ 2 * θ * (1 - θ) * ‖Zi τ - Zj τ‖ ∧
      |deriv z τ| ≤ 2 * max ‖deriv Zi τ‖ ‖deriv Zj τ‖ ∧
      K Zθ τ ≤ (1 - θ) * K Zj τ + θ * K Zi τ - deriv (deriv z) τ +
        2 * (‖deriv (deriv Zi) τ‖ + ‖deriv (deriv Zj) τ‖) :=
  ChaosF.Proofs.convexity_defect_hessian_proof φ hφ hconv hlip Zi Zj hZi hZj hθ τ

/-- **1.5b `shell_sum_geometric`** (L5, "sum over dyadic shells", L1010-1040): the shell sums `Σ_R √(R F_R)` are geometric: with `x_k = a 2^k`, `Σ_{k ∈ K} min(√x_k, 1/√x_k) ≤ 7`, uniformly in the finite set
`K ⊆ ℤ` and in `a > 0`.  Used with `R F(R) ≤ s² min(R/ε, ε/R)` to get `Σ_R √(R F_R) ≤ 7 s`.
Route: split at the crossing index; each side is dominated by `Σ_{j≥0} 2^{-j/2} = 1/(1-2^{-1/2}) < 3.42`.  About 40 lines.
Edges: `K = ∅` (`0`); `a` arbitrary positive; `zpow` for negative `k`.  The constant `7` is `2 · 3.42` rounded up.  [no risk] -/
theorem shell_sum_geometric (a : ℝ) (ha : 0 < a) (K : Finset ℤ) :
    ∑ k ∈ K, min (Real.sqrt (a * 2 ^ k)) (1 / Real.sqrt (a * 2 ^ k)) ≤ 7 :=
  ChaosF.Proofs.shell_sum_geometric_proof a ha K

/-! ## 1.6  F102 / F101: the sub-claims of `new:prop` (L7425-8080) -/

/-- **1.6a `grid_tuple_count`** (the engine of (A), (F), (L) and of 1.7-1.12, 1.14: T1 on a polynomial grid).  `Γ` is a finite family of "tests" (polynomial grid of paths/windows/classes, prescribed before the marks);
for each `γ` a finite family of tuples `a ∈ ι γ`, `|support γ a| ≤ d`, nonnegative integrable `T γ a` depending on the marks of `support γ a` only (hypothesis (H) of T1).  There is a measurable event `G` of
probability `≥ 1 - |Γ| e^{-n}` on which, simultaneously for all `γ`, all weights `w ∈ [0,1]` and all `J ≥ 0` bounding the weighted incidence `max_i Σ_{a ∋ i} w_a T_a`:
`Σ_a w_a T_{γ a} ≤ 2e m_γ + 2 n d J`, `m_γ = Σ_a ∫ T γ a`.
Route: Part D `disjoint_tuple_test` for each `γ`, intersection of the events (`measure_iUnion_fintype_le`).  **proved**.
Edges: `d, n ≥ 1` (as in Part D); `Γ = ∅` (`G = univ`); `m_γ` may be `∞`?  No: `hTi` integrable makes it finite.  The tuple `a` with `support = ∅` is allowed
(`T` constant). -/
theorem grid_tuple_count {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) {Γ : Type v} [Fintype Γ] {ι : Γ → Type} [∀ γ, Fintype (ι γ)]
    (support : ∀ γ, ι γ → Finset (Fin N)) (hcard : ∀ γ a, (support γ a).card ≤ d)
    (T : ∀ γ, ι γ → (Fin N → α) → ℝ) (hT : ∀ γ a, Measurable (T γ a)) (hT0 : ∀ γ a Z, 0 ≤ T γ a Z)
    (hTi : ∀ γ a, Integrable (T γ a) (Measure.pi fun _ : Fin N => μ))
    (hdep : ∀ γ a (Z Z' : Fin N → α), (∀ i ∈ support γ a, Z i = Z' i) → T γ a Z = T γ a Z') :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal ((Fintype.card Γ : ℝ) * Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ γ (w : ι γ → ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) → ∀ J : ℝ, 0 ≤ J →
        (∀ i : Fin N, ∑ a with i ∈ support γ a, w a * T γ a Z ≤ J) →
          ∑ a, w a * T γ a Z ≤
            2 * Real.exp 1 * (∑ a, ∫ Z', T γ a Z' ∂(Measure.pi fun _ : Fin N => μ)) + 2 * n * d * J := by
  classical
  have key := fun γ => RepulsiveChaos.disjoint_tuple_test μ (N := N) (d := d) (n := n) hd hn (support γ)
    (hcard γ) (T γ) (hT γ) (hT0 γ) (hTi γ) (hdep γ)
  choose G hGm hGc hG using key
  refine ⟨⋂ γ, G γ, MeasurableSet.iInter hGm, ?_, ?_⟩
  · rw [Set.compl_iInter]
    calc (Measure.pi fun _ : Fin N => μ) (⋃ γ, (G γ)ᶜ) ≤ ∑ γ, (Measure.pi fun _ : Fin N => μ) (G γ)ᶜ :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ γ : Γ, ENNReal.ofReal (Real.exp (-(n : ℝ))) := Finset.sum_le_sum (fun γ _ => hGc γ)
      _ = ENNReal.ofReal ((Fintype.card Γ : ℝ) * Real.exp (-(n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          simp
  · intro Z hZ γ w hw J hJ hinc
    exact hG γ Z (Set.mem_iInter.1 hZ γ) w hw J hJ hinc

/-- **1.6b `tree_mean_bound`** (peeling of leaves: the mean of the tree-shaped products of (A), (F), and of the four rows of 1.8, 1.12, the six-label tree of 1.10 (M2)).  Vertices `Fin (m+1)`, root `0`, non-root vertex `u.succ` has a parent
`p u` of smaller index; `θ_u z z'` the weight of the edge `(parent, u.succ)` (`z` the mark of the parent); if every edge weight has one-edge mean `∫ θ_u z z' dμ(z') ≤ ϑ_u` for **every** mark `z` of the parent, then
`∫ ∏_u θ_u(ζ_{p u}, ζ_{u.succ}) ≤ ∏_u ϑ_u` for i.i.d. marks `ζ ∼ μ`.
Route: induction on `m`, integrating out the last vertex (a leaf, its parent has smaller index) with `lintegral_prod`/`Measure.pi` for `Fin (m+1)` (`MeasureTheory.Measure.pi_succ`-type
splitting, `lintegral_mono`, `lintegral_const_mul`).  About 70 lines.  The sum over `N^{m+1}` distinct labels then gives the mean `N^{m+1} ∏ ϑ_u`.
Edges: `m = 0` (empty product, both sides `1`); `ϑ_u = ∞`; `θ` measurable jointly (`hθ`); `μ` probability (the root integrates to `1`); the parent index must be `<` the child (a tree, not a cycle): for a triangle `H_ik H_jk H_ij` the statement is false in general
(item 12's remark on coincidences).  Non-vacuous: `m = 1`. [R] -/
theorem tree_mean_bound {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ≥0∞) (hθ : ∀ u, Measurable (Function.uncurry (θ u))) (ϑ : Fin m → ℝ≥0∞)
    (hmean : ∀ u z, ∫⁻ z', θ u z z' ∂μ ≤ ϑ u) :
    ∫⁻ ζ : Fin (m + 1) → α, ∏ u : Fin m, θ u (ζ (parent u)) (ζ u.succ) ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      ∏ u, ϑ u :=
  ChaosF.Proofs.tree_mean_bound_proof μ parent hparent θ hθ ϑ hmean

/-- **1.6c `boundary_volume_bound`** ((B) boundary estimate, L7440-7470, "phase volume `v³w³` times solid angle").  In relative coordinates `(x₀, w) ∈ ℝ³ × ℝ³` at the common time `a`
(`x₀` relative position, `w` relative velocity, straight free flight after `a`): the set of past-encounter marks (`‖x₀‖ ≤ v`, `W ≤ ‖w‖ ≤ 2W`) from which the relative path hits `B(0,z)` in the future (`∃ s ≥ 0, ‖x₀ + s w‖ ≤ z`)
has volume `≤ C v W³ min(v², z²)` (`= C v³W³ min(1, z²/v²)`), `C` absolute.  Route: for fixed `w` the set of `x₀ ∈ B_v` is contained in the cylinder of radius `z` and length `2v`... (`‖x₀ + s w‖ ≤ z` with `s ≥ 0` gives `x₀` within `z` of the ray; intersected with `B_v`: volume `≤ π z² · 2v`), and in `B_v`;
integrate over `w` (volume `C W³`).  About 80 lines.
Edges: `v = 0` (volume `0`); `z = 0` (null set: the ray hits `0` only on a line: measure `0`, bound `0`: true); `W = 0` (empty); `z ≥ v` (bound is the volume of `B_v × shell`).  The `min` must be `min(v², z²)` times `v` (for `z < v` the cylinder bound `z² v`; for `z ≥ v` the ball bound `v³`); `v³ min(1, z²/v²)` equals `v min(v², z²)` for `v > 0`.
**ABSTRACTED**: the relative path is the straight line (the paper's encounter is at scale `v` with force negligible between the two times).  **Algebraic form already in Level 0**: `boundary_probability_le`. [R] -/
theorem boundary_volume_bound : ∃ C : ℝ, 0 < C ∧ ∀ v W z : ℝ, 0 ≤ v → 0 ≤ W → 0 ≤ z →
    volume {p : Pos × Pos | ‖p.1‖ ≤ v ∧ W ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * W ∧ ∃ s : ℝ, 0 ≤ s ∧ ‖p.1 + s • p.2‖ ≤ z} ≤
      ENNReal.ofReal (C * v * W ^ 3 * min (v ^ 2) (z ^ 2)) :=
  ChaosF.Proofs.boundary_volume_bound_proof

/-- **1.6d `column_calculation`** ((C) column calculation, L7690-7740, algebra).  If `Θ_ik ≤ C₁ q τ/(y² u)`, the number of encountering `i` is `≤ C₂(1+Λ)` and `Λ ≥ L₀ ≥ 1` then, with the fine-partner weight sum `(q/z²)(1 + Λ f_z)` and the identities
`(q/z²) f_z = τ`, `q/z² ≤ M`: `(τ²u³/Λ)·(q/z²)(1+Λ f_z) ≤ M τ²/L₀ + τ³` (here `τ² u³ ≤ τ²`).  In the form used: for reals `θsum ≤ τ² Λ⁻¹`, `W ≤ (q/z²)(1 + Λ f)`:
`θsum · W ≤ M τ²/L₀ + τ³`.  Route: expand, `Λ ≥ L₀`, `(q/z²) f = τ`.  10 lines.
Edges: `Λ ≥ L₀ > 0` is needed (for `Λ < L₀` the claim is replaced by the `F_z'` branch of the paper); `u ≤ 1` absorbed. **proved** -/
theorem column_calculation {τ q z2 f M Λ L₀ θsum W : ℝ} (hτ : 0 < τ) (hq : 0 ≤ q) (hz : 0 < z2) (hf : 0 ≤ f)
    (hid : q / z2 * f = τ) (hM : q / z2 ≤ M) (hL₀ : 0 < L₀) (hΛ : L₀ ≤ Λ) (hθ0 : 0 ≤ θsum)
    (hθ : θsum ≤ τ ^ 2 / Λ) (hW : W ≤ q / z2 * (1 + Λ * f)) :
    θsum * W ≤ M * τ ^ 2 / L₀ + τ ^ 3 := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hL₀ hΛ
  have hqz : 0 ≤ q / z2 := div_nonneg hq hz.le
  have hM0 : 0 ≤ M := le_trans hqz hM
  have h1 : θsum * W ≤ τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) := by
    calc θsum * W ≤ θsum * (q / z2 * (1 + Λ * f)) := mul_le_mul_of_nonneg_left hW hθ0
      _ ≤ τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) :=
        mul_le_mul_of_nonneg_right hθ (by positivity)
  have h2 : τ ^ 2 / Λ * (q / z2 * (1 + Λ * f)) = q / z2 * τ ^ 2 / Λ + τ ^ 2 * (q / z2 * f) := by
    field_simp
  have h3 : q / z2 * τ ^ 2 / Λ ≤ M * τ ^ 2 / L₀ := by
    calc q / z2 * τ ^ 2 / Λ ≤ M * τ ^ 2 / Λ := by gcongr
      _ ≤ M * τ ^ 2 / L₀ := by gcongr
  rw [h2, hid] at h1
  nlinarith [h1, h3]

end PartF.Level1
