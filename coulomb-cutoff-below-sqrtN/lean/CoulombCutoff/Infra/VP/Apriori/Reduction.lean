module

public import CoulombCutoff.Infra.VP.Apriori.Frame

/-!
# A priori bound (A.I5.1): from classical solutions to the Lagrangian frame

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Step 5: from classical solutions to the Lagrangian frame -/

/-- Global flow of a bounded, continuous field, locally Lipschitz in `x` uniformly in time, with
Liouville (M-H). Hint: existence/uniqueness/group law/continuity as in `Characteristics.lean`
(`exists_truncated_solution`, `exists_vlasov_solution`, `vlasov_solutions_eq_Icc`, with
`selfField ω f` replaced by `G`); Liouville by truncation: `G_n(s,x) = G(s, radialRetraction R_n x)`
is globally Lipschitz, `vlasovFlow_measurePreserving` gives a measure-preserving flow `ψ_n`, and
`φ s t = ψ_n s t` on `φ_{s,t}⁻¹(closedBall 0 n)` for `|s|, |t| ≤ n` (`norm_le_vlasovRadius`,
uniqueness); so `vol(φ⁻¹(A ∩ B_n)) = vol(A ∩ B_n)`, then `n → ∞` (`measure_iUnion_eq_iSup`). -/
theorem exists_flow_of_bounded_lipschitzOnBall {G : ℝ → Pos → Pos}
    (hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hGb : ∃ C : ℝ, ∀ s x, ‖G s x‖ ≤ C)
    (hGL : ∀ R : ℝ, ∃ L : NNReal, ∀ s, LipschitzOnWith L (G s) (Metric.closedBall 0 R)) :
    ∃ φ : ℝ → ℝ → Phase → Phase, (∀ t z, φ t t z = z) ∧
      (∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s) ∧
      (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
  sorry

/-- The frozen field of a solution on `J ⊇ [0, T₀]` is continuous, bounded and locally
Lipschitz uniformly in time (L-M). Hint: `[0, T₀] ⊆ J` (`ordConnected`); `field_continuous`
composed with the clamp; `field_bounded` with `a = 0`, `b = T₀`; Lipschitz on balls from the
bound of `field_fderiv_continuous` on the compact `[0, T₀] × closedBall 0 R` as in
`IsClassicalVPSolution.exists_lipschitzOn`. -/
theorem IsClassicalVPSolutionOn.frozenField_props {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    {T₀ : ℝ} (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J)
    (hT₀0 : 0 ≤ T₀) :
    Continuous (fun p : ℝ × Pos => frozenField ω f T₀ p.1 p.2) ∧
      (∃ C : ℝ, ∀ s x, ‖frozenField ω f T₀ s x‖ ≤ C) ∧
      ∀ R : ℝ, ∃ L : NNReal, ∀ s,
        LipschitzOnWith L (frozenField ω f T₀ s) (Metric.closedBall 0 R) := by
  have hIJ : Icc 0 T₀ ⊆ J := hf.ordConnected.out h0 hT₀
  have hclamp : ∀ s, max 0 (min T₀ s) ∈ Icc 0 T₀ := fun s =>
    ⟨le_max_left _ _, max_le hT₀0 (min_le_left _ _)⟩
  have hcc : Continuous (fun s : ℝ => max 0 (min T₀ s)) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have := hf.field_continuous.comp_continuous (f := fun p : ℝ × Pos => (max 0 (min T₀ p.1), p.2))
      (by fun_prop) (fun p => ⟨hIJ (hclamp p.1), mem_univ _⟩)
    exact this
  · obtain ⟨C, hC⟩ := hf.field_bounded 0 h0 T₀ hT₀
    exact ⟨C, fun s x => hC _ (hclamp s) x⟩
  · intro R
    have hK : IsCompact (Icc 0 T₀ ×ˢ Metric.closedBall (0 : Pos) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hco : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2)
        (Icc 0 T₀ ×ˢ Metric.closedBall (0 : Pos) R) :=
      hf.field_fderiv_continuous.mono (fun p hp => ⟨hIJ hp.1, mem_univ _⟩)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hco
    refine ⟨C.toNNReal, fun s => ?_⟩
    have hs := hclamp s
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hf.field_differentiable _ (hIJ hs) x) (fun x hx => ?_) (convex_closedBall _ _)
    have := hC (max 0 (min T₀ s), x) ⟨hs, hx⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact this.trans (Real.le_coe_toNNReal C)

/-- Transport on `[0, T₀]` for a solution on `J` (M): `f_s (φ s t z) = f_t z` for
`s, t ∈ [0, T₀]`. Hint: as `vpSolution_comp_characteristic`, but on the interval: for
`r ∈ [0, T₀] ⊆ J` (open), `f` is differentiable at `(r, φ r t z)` (`contDiffOn`,
`IsOpen.mem_nhds`), and the chain rule with `equation` gives derivative `0`;
`constant_of_has_deriv_right_zero` (Mathlib `MeanValue`) on `[0, T₀]`. -/
theorem IsClassicalVPSolutionOn.comp_flow_eq {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ} {T₀ : ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J)
    {G : ℝ → Pos → Pos} {φ : ℝ → ℝ → Phase → Phase}
    (hderiv : ∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s)
    (hG : ∀ s ∈ Icc 0 T₀, G s = selfField ω f s) (hself : ∀ t z, φ t t z = z) :
    ∀ s ∈ Icc 0 T₀, ∀ t ∈ Icc 0 T₀, ∀ z, f s (φ s t z) = f t z := by
  intro s hs t ht z
  have hIJ : Icc 0 T₀ ⊆ J := hf.ordConnected.out h0 hT₀
  have hd : ∀ r ∈ Icc 0 T₀, HasDerivAt (fun r => f r (φ r t z)) 0 r := fun r hr => by
    have hrJ : r ∈ J := hIJ hr
    have hcurve : HasDerivAt (fun r => (r, φ r t z))
        (1, ((φ r t z).2, selfField ω f r (φ r t z).1)) r := by
      have := (hasDerivAt_id r).prodMk (hderiv t z r)
      rwa [hG r hr] at this
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, φ r t z) :=
      (hf.contDiffOn.differentiableOn one_ne_zero _ ⟨hrJ, mem_univ _⟩).differentiableAt
        ((hf.isOpen.prod isOpen_univ).mem_nhds ⟨hrJ, mem_univ _⟩)
    have := hdiff.hasFDerivAt.comp_hasDerivAt r hcurve
    have e := hf.equation r hrJ (φ r t z).1 (φ r t z).2
    exact this.congr_deriv (by simpa using e)
  have hconst := constant_of_has_deriv_right_zero (f := fun r => f r (φ r t z)) (a := 0) (b := T₀)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
  have h1 := hconst s hs
  have h2 := hconst t ht
  simp only [hself] at h2
  rw [h1, ← h2]

/-- A classical solution on `J ∋ 0, T₀` with `f 0 = f_in` has a Lagrangian frame on `[0, T₀]`. -/
theorem exists_vpFlowOn {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {T₀ : ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (h0 : (0 : ℝ) ∈ J) (hT₀ : T₀ ∈ J) (hT₀0 : 0 ≤ T₀)
    (hf0 : f 0 = fin) : ∃ G φ, IsVPFlowOn ω f fin T₀ G φ := by
  obtain ⟨hGc, hGb, hGL⟩ := hf.frozenField_props h0 hT₀ hT₀0
  obtain ⟨φ, hself, hderiv, hcomp, hcont, hmp⟩ := exists_flow_of_bounded_lipschitzOnBall hGc hGb hGL
  have hGeq : ∀ s ∈ Icc 0 T₀, frozenField ω f T₀ s = selfField ω f s := by
    intro s hs
    funext x
    rw [frozenField, min_eq_right hs.2, max_eq_right hs.1]
  have htr := hf.comp_flow_eq h0 hT₀ hderiv hGeq hself
  refine ⟨frozenField ω f T₀, φ, hT₀0, hGeq, hGc, hGb, hself, hderiv, hcomp, hcont, hmp, ?_⟩
  intro t ht z
  rw [← hf0, htr 0 ⟨le_rfl, hT₀0⟩ t ht z]

/-- The self field of the time-reversed solution: `E[g](t) = E[f](-t)` for
`g(t, x, v) = f(-t, x, -v)` (`v ↦ -v` preserves Lebesgue measure). -/
theorem selfField_timeReverse (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω (CoulombCutoff.timeReverse f) t = selfField ω f (-t) := by
  set e := LinearIsometryEquiv.neg ℝ (E := Pos)
  have h : ∀ y, spatialDensity (CoulombCutoff.timeReverse f) t y = spatialDensity f (-t) y :=
    fun y => e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun v => f (-t) (y, v))
  funext x
  simp only [selfField, h]

end CoulombCutoff
