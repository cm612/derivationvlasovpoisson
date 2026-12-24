module
public import RepulsiveChaos.Blocks.Launch.Grid

/-! One-coordinate chain lemma for product measures (blueprint LG2 support). Upstream of
`Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Conditioning on the other coordinates: if an event `A` does not depend on coordinate `v`, then
`P(A ∩ {(Z v, Z p) ∈ R}) ≤ p0 · P(A)` whenever `P_a{a : (a,b) ∈ R} ≤ p0` for every `b`. -/
theorem chain_pi {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v p : Fin (m+1)) (hpv : p ≠ v) (Rset : Set (α × α)) (hR : MeasurableSet Rset)
    (p0 : ℝ≥0∞) (hp0top : p0 ≠ ⊤) (hp0 : ∀ b : α, μ {a | (a, b) ∈ Rset} ≤ p0)
    (A : Set (Fin (m+1) → α)) (hA : MeasurableSet A)
    (hAinv : ∀ Z Z' : Fin (m+1) → α, (∀ j, j ≠ v → Z j = Z' j) → (Z ∈ A ↔ Z' ∈ A)) :
    Measure.pi (fun _ : Fin (m+1) => μ) (A ∩ {Z | (Z v, Z p) ∈ Rset}) ≤
      p0 * Measure.pi (fun _ : Fin (m+1) => μ) A := by
  set ν : Measure (Fin m → α) := Measure.pi (fun _ : Fin m => μ) with hν
  have hMP := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) v
  set Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => α) v with hΦ
  have hS : MeasurableSet {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset} :=
    ((measurable_pi_apply v).prodMk (measurable_pi_apply p)) hR
  have hE : MeasurableSet (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset}) := hA.inter hS
  have hF1 : MeasurableSet (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset})) :=
    Φ.symm.measurable hE
  have hF2 : MeasurableSet (Φ.symm ⁻¹' A) := Φ.symm.measurable hA
  have hpre1 : Φ ⁻¹' (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset})) =
      A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset} := by
    ext Z; simp
  have hpre2 : Φ ⁻¹' (Φ.symm ⁻¹' A) = A := by
    ext Z; simp
  have hV1 : Measure.pi (fun _ : Fin (m+1) => μ) (A ∩ {Z | (Z v, Z p) ∈ Rset}) =
      (μ.prod ν) (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset})) := by
    have h := hMP.measure_preimage hF1.nullMeasurableSet
    rw [hpre1] at h
    exact h
  have hV2 : Measure.pi (fun _ : Fin (m+1) => μ) A = (μ.prod ν) (Φ.symm ⁻¹' A) := by
    have h := hMP.measure_preimage hF2.nullMeasurableSet
    rw [hpre2] at h
    exact h
  obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hpv
  have hvv : ∀ (x : α) (y : Fin m → α), Φ.symm (x, y) v = x := by
    intro x y
    exact Fin.insertNth_apply_same (α := fun _ : Fin (m+1) => α) v x y
  have hpi : ∀ (x : α) (y : Fin m → α), Φ.symm (x, y) p = y p' := by
    intro x y
    rw [← hp']
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m+1) => α) v x y p'
  have hinv : ∀ (x x' : α) (y : Fin m → α), ∀ j, j ≠ v → Φ.symm (x, y) j = Φ.symm (x', y) j := by
    intro x x' y j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    show Fin.insertNth (α := fun _ : Fin (m+1) => α) v x y (v.succAbove k) =
      Fin.insertNth (α := fun _ : Fin (m+1) => α) v x' y (v.succAbove k)
    simp [Fin.insertNth_apply_succAbove]
  -- fiberwise bound
  have hfib : ∀ y : Fin m → α,
      μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset}))) ≤
        p0 * μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A)) := by
    intro y
    have hsubE : ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset}))) ⊆
        ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A)) := fun x hx => hx.1
    by_cases h0 : μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A)) = 0
    · rw [measure_mono_null hsubE h0]; exact zero_le
    · obtain ⟨x1, hx1⟩ := nonempty_of_measure_ne_zero h0
      have hall : ∀ x : α, Φ.symm (x, y) ∈ A := fun x =>
        (hAinv _ _ (fun j hj => hinv x x1 y j hj)).2 hx1
      have hfull : (fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A) = univ := by
        ext x; simp only [mem_preimage, mem_univ, iff_true]; exact hall x
      rw [hfull, measure_univ, mul_one]
      refine le_trans (measure_mono ?_) (hp0 (y p'))
      intro x hx
      have hx' : Φ.symm (x, y) ∈ A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset} := hx
      have hmem := hx'.2
      simp only [mem_setOf_eq] at hmem
      rw [hvv, hpi] at hmem
      exact hmem
  calc Measure.pi (fun _ : Fin (m+1) => μ) (A ∩ {Z | (Z v, Z p) ∈ Rset})
      = ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' (A ∩ {Z : Fin (m+1) → α | (Z v, Z p) ∈ Rset}))) ∂ν := by
        rw [hV1, Measure.prod_apply_symm hF1]
    _ ≤ ∫⁻ y, p0 * μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A)) ∂ν := lintegral_mono hfib
    _ = p0 * ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' (Φ.symm ⁻¹' A)) ∂ν := lintegral_const_mul' _ _ hp0top
    _ = p0 * Measure.pi (fun _ : Fin (m+1) => μ) A := by
        rw [hV2, Measure.prod_apply_symm hF2]

end RepulsiveChaos
