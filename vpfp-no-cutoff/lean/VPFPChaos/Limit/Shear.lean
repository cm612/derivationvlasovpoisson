module

public import VPFPChaos.Limit.Gauss

/-!
# Group G, part 2: the shear operators (blueprint `LIMIT.md`, G3 and the definitions of G4-G7)

The shear map `shearPt τ q z' = (x' - a - τ(v' - b), v' - b)` for `q = (a, b)` has determinant one,
so it preserves Lebesgue measure on `Phase` (`shearPt_measurePreserving`). On the torus the shear
commutes with the lattice translations of `x`, which gives `lintegral_shear_domain` (proof by
Tonelli in `v` and the periodic shift lemma `lintegral_cell_shift` in `x`).

The free kinetic semigroup `Sfree`, the operator `SdivV` (`S_τ ∇_v ·`) and the dual semigroup `Pfree`
are the explicit integral operators of the blueprint.

Main declarations: `shearPt`, `shearOp`, `shearOpD`, `Sfree`, `SdivV`, `Pfree`,
`shearPt_measurePreserving`, `lintegral_cell_shift`, `lintegral_shear_domain`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The point `z` with `(x' - x - τ v, v' - v) = (a, b)` for the end point `z' = (x', v')`:
`z = (x' - a - τ (v' - b), v' - b)`. -/
def shearPt (τ : ℝ) (q : Pos × Pos) (z' : Phase) : Phase :=
  (z'.1 - q.1 - τ • (z'.2 - q.2), z'.2 - q.2)

/-- `(T_κ^τ h)(z') = ∫ κ(a,b) h(shearPt τ (a,b) z') d(a,b)`; `S_τ = T_Γ` for `τ > 0` (and `S_0 = id`). -/
noncomputable def shearOp (τ : ℝ) (κ : Pos × Pos → ℝ) (h : Phase → ℝ) (z' : Phase) : ℝ :=
  ∫ q, κ q * h (shearPt τ q z')

/-- Vector version: `∫ ⟨κ(a,b), g(shearPt …)⟩`. With `κ = gamD`, this is `S_τ(∇_v · g)`. -/
noncomputable def shearOpD (τ : ℝ) (κ : Pos × Pos → Pos) (g : Phase → Pos) (z' : Phase) : ℝ :=
  ∫ q, inner ℝ (κ q) (g (shearPt τ q z'))

/-- The free kinetic semigroup `S_t` (`S_t = id` for `t ≤ 0`). -/
noncomputable def Sfree (σ τ : ℝ) (h : Phase → ℝ) : Phase → ℝ :=
  if 0 < τ then shearOp τ (gam σ τ) h else h

/-- `S_τ ∇_v · g` for a vector field `g`. -/
noncomputable def SdivV (σ τ : ℝ) (g : Phase → Pos) : Phase → ℝ := shearOpD τ (gamD σ τ) g

/-- The dual (backward) free semigroup on test functions:
`P_τ φ (z) = ∫ Γ_τ(a,b) φ(x + τ v + a, v + b) d(a,b)`. -/
noncomputable def Pfree (σ τ : ℝ) (φ : Phase → ℝ) (z : Phase) : ℝ :=
  if 0 < τ then ∫ q, gam σ τ q * φ (z.1 + τ • z.2 + q.1, z.2 + q.2) else φ z

/-! ## The shear map preserves Lebesgue measure -/

/-- Lebesgue measure on `Phase` is translation invariant (instance search needs the product form). -/
instance instIsAddRightInvariantPhase : (volume : Measure Phase).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- The elementary shear `(x, v) ↦ (x - τ v, v)` preserves Lebesgue measure on `Phase`. -/
theorem measurePreserving_shear_elem (τ : ℝ) :
    MeasurePreserving (fun z : Phase => (z.1 - τ • z.2, z.2)) volume volume := by
  have h1 : MeasurePreserving (fun p : Pos × Pos => (p.1, p.2 - τ • p.1))
      (volume.prod volume) (volume.prod volume) := by
    have hs := MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure Pos))
      (g := fun (v x : Pos) => x - τ • v) (μc := volume) (μd := volume)
      (by fun_prop) (Filter.Eventually.of_forall fun v =>
        (measurePreserving_sub_right (volume : Measure Pos) (τ • v)).map_eq)
    exact hs
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure Pos))
    (ν := (volume : Measure Pos))).comp (h1.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))))
  convert h2 using 1
  funext z
  simp

/-- The shear `z' ↦ shearPt τ q z'` preserves Lebesgue measure on `Phase` (G3). -/
theorem shearPt_measurePreserving (τ : ℝ) (q : Pos × Pos) :
    MeasurePreserving (shearPt τ q) volume volume := by
  have h := (measurePreserving_shear_elem τ).comp (measurePreserving_sub_right (volume : Measure Phase) q)
  convert h using 1
  funext z
  simp [shearPt]

/-! ## Periodic shifts and the torus domain -/

/-- Shift invariance of the cell integral of a lattice-periodic function (torus, `F` on `ℝ³`). -/
theorem lintegral_cell_shift (F : Pos → ℝ≥0∞) (hper : ∀ y ∈ Geometry.lattice, ∀ x, F (x + y) = F x)
    (s : Pos) :
    ∫⁻ x in Geometry.cell Geometry.torus, F (x - s) = ∫⁻ x in Geometry.cell Geometry.torus, F x := by
  have hcellE : Geometry.cell Geometry.torus = {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} := by
    ext z
    simp [Geometry.cell, Set.mem_Ico]
  have hA := box_isAddFundamentalDomain (fun _ => Set.Ico (0 : ℝ) 1) (fun _ => measurableSet_Ico)
    (fun i t => exists_unique_shift_Ico 0 1 t (by norm_num))
  have hB := box_isAddFundamentalDomain (fun i => Set.Ico (-s i) (-s i + 1))
    (fun _ => measurableSet_Ico) (fun i t => exists_unique_shift_Ico (-s i) (-s i + 1) t (by ring))
  have hinv : ∀ (g : latticeSub) (x : Pos), F (g +ᵥ x) = F x := by
    intro g x
    show F ((g : Pos) + x) = F x
    rw [add_comm]
    exact hper g g.2 x
  have hJm : MeasurableSet {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} :=
    measurableSet_box _ (fun _ => measurableSet_Ico)
  have hB0 : MeasurableSet {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} :=
    measurableSet_box _ (fun _ => measurableSet_Ico)
  have step1 : ∫⁻ x in Geometry.cell Geometry.torus, F (x - s)
      = ∫⁻ x in {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)}, F x := by
    rw [hcellE, ← lintegral_indicator hB0, ← lintegral_indicator hJm,
      ← lintegral_sub_right_eq_self (Set.indicator {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} F) s]
    congr 1
    funext x
    have hsub : ∀ i, (x - s) i = x i - s i := fun i => rfl
    have hiff : (∀ i, (0 : ℝ) ≤ x i ∧ x i < 1) ↔
        (∀ i, -s i ≤ (x - s) i ∧ (x - s) i < -s i + 1) := by
      refine forall_congr' fun i => ?_
      rw [hsub]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : ∀ i, (0 : ℝ) ≤ x i ∧ x i < 1
    · rw [Set.indicator_of_mem (show x ∈ {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} from h),
        Set.indicator_of_mem (show x - s ∈ {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} from
          hiff.mp h)]
    · rw [Set.indicator_of_notMem (show x ∉ {z : Pos | ∀ i, z i ∈ Set.Ico (0 : ℝ) 1} from h),
        Set.indicator_of_notMem (show x - s ∉ {z : Pos | ∀ i, z i ∈ Set.Ico (-s i) (-s i + 1)} from
          fun h' => h (hiff.mpr h'))]
  rw [step1, hcellE]
  exact IsAddFundamentalDomain.setLIntegral_eq hB hA F hinv

/-- Integrals over `cell × ℝ³` by Tonelli, outer variable `v`. -/
theorem lintegral_cell_prod (H : Phase → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z in Geometry.cell Geometry.torus ×ˢ (Set.univ : Set Pos), H z
      = ∫⁻ v, ∫⁻ x in Geometry.cell Geometry.torus, H (x, v) := by
  have hmeas : MeasurableSet (Geometry.cell Geometry.torus ×ˢ (Set.univ : Set Pos)) :=
    (measurableSet_cell _).prod MeasurableSet.univ
  rw [← lintegral_indicator hmeas, Measure.volume_eq_prod, lintegral_prod_symm]
  · congr 1
    funext v
    rw [← lintegral_indicator (measurableSet_cell _)]
    congr 1
    funext x
    by_cases hx : x ∈ Geometry.cell Geometry.torus
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (show (x, v) ∈ Geometry.cell Geometry.torus ×ˢ (Set.univ : Set Pos) from ⟨hx, trivial⟩)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show (x, v) ∉ Geometry.cell Geometry.torus ×ˢ (Set.univ : Set Pos) from fun h => hx h.1)]
  · exact (hH.indicator hmeas).aemeasurable

/-- **Shear invariance of the domain integral (G3).** For `G.domain` and functions periodic in `x`. -/
theorem lintegral_shear_domain (G : Geometry) (τ : ℝ) (q : Pos × Pos) {F : Phase → ℝ≥0∞}
    (hF : Measurable F) (hper : ∀ y ∈ G.periods, ∀ z : Phase, F (z.1 + y, z.2) = F z) :
    ∫⁻ z in G.domain, F (shearPt τ q z) = ∫⁻ z in G.domain, F z := by
  have hsh : Measurable (fun z : Phase => F (shearPt τ q z)) :=
    hF.comp (by unfold shearPt; fun_prop)
  cases G with
  | whole =>
    have hdom : Geometry.domain Geometry.whole = Set.univ := by
      simp [Geometry.domain, Geometry.cell]
    rw [hdom, Measure.restrict_univ]
    exact (shearPt_measurePreserving τ q).lintegral_comp hF
  | torus =>
    have hdom : Geometry.domain Geometry.torus
        = Geometry.cell Geometry.torus ×ˢ (Set.univ : Set Pos) := rfl
    rw [hdom, lintegral_cell_prod _ hsh, lintegral_cell_prod _ hF]
    have hsec : ∀ v : Pos, ∫⁻ x in Geometry.cell Geometry.torus, F (shearPt τ q (x, v))
        = ∫⁻ x in Geometry.cell Geometry.torus, F (x, v - q.2) := by
      intro v
      have hs := lintegral_cell_shift (fun x => F (x, v - q.2))
        (fun y hy x => hper y hy (x, v - q.2)) (q.1 + τ • (v - q.2))
      have hpt : ∀ x : Pos, shearPt τ q (x, v) = (x - (q.1 + τ • (v - q.2)), v - q.2) := by
        intro x
        simp only [shearPt, sub_sub]
      simp only [hpt]
      exact hs
    calc ∫⁻ v, ∫⁻ x in Geometry.cell Geometry.torus, F (shearPt τ q (x, v))
        = ∫⁻ v, ∫⁻ x in Geometry.cell Geometry.torus, F (x, v - q.2) :=
          lintegral_congr fun v => hsec v
      _ = ∫⁻ v, ∫⁻ x in Geometry.cell Geometry.torus, F (x, v) :=
          lintegral_sub_right_eq_self (fun v => ∫⁻ x in Geometry.cell Geometry.torus, F (x, v)) q.2

end VPFPChaos
