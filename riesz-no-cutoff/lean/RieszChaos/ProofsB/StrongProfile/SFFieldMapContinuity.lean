module

public import RieszChaos.ProofsB.StrongProfile.SFFieldMapBounds

/-!
# Continuity of the Riesz field map

We prove that `T(E)` is jointly continuous in `(t, x)` for every bounded
Lipschitz field `E`, using dominated convergence in time and the uniform
spatial Lipschitz bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

lemma sp_density_continuous_t {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) (y : Pos) :
    ContinuousOn (fun s : ℝ => spatialDensity (spTransDens E) s y) (Set.Icc 0 τ) := by
  have hcon := sp_transport_density_continuousOn (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ0 hτ1 hMτ
  have hp : ContinuousOn (fun s : ℝ => (s, y)) (Set.Icc 0 τ) :=
    continuousOn_id.prodMk continuousOn_const
  have hcomp := hcon.comp hp (fun s hs => ⟨hs, mem_univ _⟩)
  simpa [Function.comp_def] using hcomp

lemma sp_fieldMap_continuous_t {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) (x : Pos) :
    Continuous (fun t : ℝ => spFieldMap α τ E t x) := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spKernelC_spec α hα hα2
  let bound : Pos → ℝ := fun y =>
    spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))
  have hbound_int : Integrable bound volume := (hKint x).const_mul spDensConst
  let F : ℝ → Pos → Pos := fun s y =>
    spatialDensity (spTransDens E) s y • rieszKernel α (x - y)
  have hcontOn : ContinuousOn (fun s : ℝ => ∫ y : Pos, F s y) (Set.Icc 0 τ) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ) (α := Pos) (G := Pos) (s := Set.Icc 0 τ)
      (F := F) (bound := bound) ?_ ?_ hbound_int ?_
    · intro s hs
      have hρcont := sp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ hs.1 hs.2
      have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
        (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
      exact (hρcont.measurable.smul hKmeas).aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun y => ?_
      have hρ := sp_density_bound_y (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ hs.1 hs.2 y
      change ‖spatialDensity (spTransDens E) s y • rieszKernel α (x - y)‖ ≤ bound y
      rw [norm_smul, Real.norm_eq_abs]
      simp only [bound]
      calc ‖spatialDensity (spTransDens E) s y‖ * ‖rieszKernel α (x - y)‖
          ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
        _ = spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by ring
    · apply Filter.Eventually.of_forall
      intro y
      have hρt := sp_density_continuous_t (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ0 hτ1 hMτ y
      have hKcont : ContinuousOn (fun s : ℝ => rieszKernel α (x - y)) (Set.Icc 0 τ) :=
        continuousOn_const
      exact hρt.smul hKcont
  have hriesz : (fun s : ℝ => ∫ y : Pos, F s y) =
      (fun s : ℝ => rieszField α (spTransDens E) s x) := by
    funext s
    rfl
  rw [hriesz] at hcontOn
  have hclamp : Continuous (fun t : ℝ =>
      rieszField α (spTransDens E) (spClamp τ t) x) :=
    hcontOn.comp_continuous (continuous_spClamp τ) (fun t => spClamp_mem hτ0 t)
  simpa [spFieldMap] using hclamp

lemma sp_fieldMap_continuous {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    Continuous (fun p : ℝ × Pos => spFieldMap α τ E p.1 p.2) := by
  let L' : ℝ := spDensConst * (2 * α + 6) * (2 * spPowC α hα hα2)
  have hL'0 : 0 ≤ L' := by
    have hCα : 0 ≤ 2 * α + 6 := by linarith
    have hCp0 : 0 ≤ spPowC α hα hα2 := (spPowC_spec α hα hα2).1
    simp only [L']
    exact mul_nonneg (mul_nonneg spDensConst_pos.le hCα) (by positivity)
  have hlip : ∀ (t : ℝ) (x x' : Pos),
      ‖spFieldMap α τ E t x - spFieldMap α τ E t x'‖ ≤ L' * ‖x - x'‖ :=
    sp_fieldMap_lipschitz (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM
  rw [continuous_iff_continuousAt]
  intro p0
  obtain ⟨t0, x0⟩ := p0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hct : ContinuousAt (fun t : ℝ => spFieldMap α τ E t x0) t0 :=
    (sp_fieldMap_continuous_t (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM x0).continuousAt
  obtain ⟨δt, hδt, hδ⟩ := Metric.continuousAt_iff.mp hct (ε / 2) (by positivity)
  let δx : ℝ := ε / (2 * (L' + 1))
  have hδx : 0 < δx := by positivity
  refine ⟨min δt δx, lt_min hδt hδx, fun p hp => ?_⟩
  obtain ⟨t, x⟩ := p
  have hp' : max (dist t t0) (dist x x0) < min δt δx := by
    simpa [Prod.dist_eq] using hp
  have htdist : dist t t0 < δt :=
    (le_max_left (dist t t0) (dist x x0)).trans_lt (hp'.trans_le (min_le_left _ _))
  have hxdist : dist x x0 < δx :=
    (le_max_right (dist t t0) (dist x x0)).trans_lt (hp'.trans_le (min_le_right _ _))
  have h1 : ‖spFieldMap α τ E t x - spFieldMap α τ E t x0‖ ≤
      L' * ‖x - x0‖ := by
    simpa [dist_eq_norm] using hlip t x x0
  have h2 : ‖spFieldMap α τ E t x0 - spFieldMap α τ E t0 x0‖ < ε / 2 := by
    have := hδ htdist
    simpa [dist_eq_norm] using this
  have hxnorm : ‖x - x0‖ < δx := by simpa [dist_eq_norm] using hxdist
  have h3 : L' * ‖x - x0‖ < ε / 2 := by
    have hL'le : L' ≤ L' + 1 := by linarith
    calc L' * ‖x - x0‖ ≤ (L' + 1) * ‖x - x0‖ := by gcongr
      _ < (L' + 1) * δx := by gcongr
      _ = ε / 2 := by
          simp only [δx]
          have hpos : 0 < L' + 1 := by linarith
          field_simp
  have htri : ‖spFieldMap α τ E t x - spFieldMap α τ E t0 x0‖ ≤
      ‖spFieldMap α τ E t x - spFieldMap α τ E t x0‖ +
        ‖spFieldMap α τ E t x0 - spFieldMap α τ E t0 x0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [dist_eq_norm]
  linarith

end RieszChaos.I1
