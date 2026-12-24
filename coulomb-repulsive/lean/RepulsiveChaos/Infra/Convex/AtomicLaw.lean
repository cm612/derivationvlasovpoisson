module

public import RepulsiveChaos.Infra.Convex.AtomicSupport
import RepulsiveChaos.Infra.Convex.Support
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-! Atomic probability laws obtained from finite-range measurable maps.
The corresponding normalized convex potential controls the full atomic mass
in every closed ball because distinct supporting cells overlap only on null
affine hyperplanes. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem normalizedConvex_sub {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) :
    ConvexLip (fun x => φ x - φ 0) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, ?_⟩
  · have h := hφ.1.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    nlinarith [congrArg (fun t : ℝ => t * φ 0) hab]
  · apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hφ.2.dist_le_mul x y

theorem supportSlopes_sub_const {d : ℕ} (φ : Space d → ℝ) (c : ℝ) (x : Space d) :
    supportSlopes (fun y => φ y-c) x = supportSlopes φ x := by
  ext ξ
  constructor <;> intro h y <;> have h' := h y <;> dsimp at * <;> linarith

private theorem supportSlopes_aeDisjoint {d n : ℕ} {z : Fin n → Space d}
    (hz : Function.Injective z) (φ : Space d → ℝ) {i j : Fin n} (hij : i ≠ j) :
    AEDisjoint (volume : Measure (Space d)) (supportSlopes φ (z i)) (supportSlopes φ (z j)) := by
  rw [AEDisjoint]
  refine measure_mono_null ?_ (score_tie_null hz (fun i => φ (z i)) hij)
  intro ξ hξ
  have hi := hξ.1 (z j)
  have hj := hξ.2 (z i)
  simp only [inner_sub_right] at hi hj
  change inner ℝ (z i) ξ - φ (z i) = inner ℝ (z j) ξ - φ (z j)
  rw [real_inner_comm ξ (z i), real_inner_comm ξ (z j)] at *
  linarith

private theorem atomic_set_mass {d n : ℕ} {φ : Space d → ℝ} {z : Fin n → Space d}
    (hz : Function.Injective z) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (hφ : ∀ i, ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
      volume (supportSlopes φ (z i)))
    (S : Set (Space d)) (I : Finset (Fin n)) (hI : ∀ i ∈ I, z i ∈ S) :
    ENNReal.ofReal (∑ i ∈ I, a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
      volume (slopeImage φ S) := by
  have hsum := measure_biUnion_finset₀ (μ := (volume : Measure (Space d)))
    (s := I) (f := fun i => supportSlopes φ (z i))
    (fun i _ j _ h => supportSlopes_aeDisjoint hz φ h)
    (fun i _ => (supportSlopes_closed _).measurableSet.nullMeasurableSet)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ => hφ i)).trans (le_trans hsum.ge (measure_mono ?_))
  intro ξ hξ
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 hξ
  exact mem_iUnion.2 ⟨z i,mem_iUnion.2 ⟨hI i hi,hxi⟩⟩

/-- Finite-range maps push a probability onto a finite atomic law, whose
full mass on any test set is allocated to slopes of one normalized potential. -/
theorem simpleLaw_support {d : ℕ} (hd : 1 ≤ d) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (T : SimpleFunc (Space d) (Space d)) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ φ 0 = 0 ∧ ∀ S : Set (Space d), MeasurableSet S →
      μ (T ⁻¹' S) * volume (Metric.closedBall (0 : Space d) 1) ≤ volume (slopeImage φ S) := by
  classical
  let I := T.range
  let n := Fintype.card ↥I
  let e : Fin n ≃ ↥I := (Fintype.equivFin ↥I).symm
  let z (i : Fin n) : Space d := e i
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨⟨T 0,T.mem_range_self 0⟩⟩
  let a (i : Fin n) := (μ (T ⁻¹' {z i})).toReal
  have ha (i : Fin n) : 0 ≤ a i := ENNReal.toReal_nonneg
  have ham (i : Fin n) : ENNReal.ofReal (a i) = μ (T ⁻¹' {z i}) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hx (S : Set (Space d)) :
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (fun i => z i ∈ S), a i) = μ (T ⁻¹' S) := by
    let U := Finset.univ.filter (fun i => z i ∈ S)
    let V := I.filter (fun x => x ∈ S)
    have hV : U.image z = V := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_filter.2 ⟨(e i).property,(Finset.mem_filter.1 hi).2⟩
      · intro hv
        obtain ⟨hvI,hvS⟩ := Finset.mem_filter.1 hv
        let j := e.symm ⟨v,hvI⟩
        have he : z j = v := by simp [z,j]
        exact Finset.mem_image.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,he.symm ▸ hvS⟩,he⟩
    change ENNReal.ofReal (∑ i ∈ U, a i) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)]
    simp_rw [ham]
    rw [← Finset.sum_image (g := z) (f := fun v : Space d => μ (T ⁻¹' {v})) hz.injOn,hV,T.sum_measure_preimage_singleton]
    congr 1
    ext y
    simp only [Set.mem_preimage, Finset.mem_coe, V, Finset.mem_filter]
    exact ⟨And.right,fun hy => ⟨T.mem_range_self y,hy⟩⟩
  have hm : (∑ i, a i) = 1 := by
    have h := hx univ
    simp only [mem_univ, Finset.filter_true, preimage_univ, measure_univ] at h
    have hi := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => ha i), ENNReal.toReal_one] at hi
  obtain ⟨φ,hφ,h⟩ := atomic_support_volume hd hn z a ha hm
  refine ⟨fun x => φ x-φ 0,normalizedConvex_sub hφ,sub_self _, fun S _ => ?_⟩
  have he : slopeImage (fun y => φ y-φ 0) S = slopeImage φ S := by
    simp only [slopeImage, supportSlopes_sub_const]
  rw [he,← hx S]
  exact atomic_set_mass hz ha h S _ (fun i hi => (Finset.mem_filter.1 hi).2)

end RepulsiveChaos.ConvexProof
