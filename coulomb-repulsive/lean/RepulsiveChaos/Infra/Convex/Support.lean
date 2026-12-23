module

public import RepulsiveChaos.Infra.Convex.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Supporting slopes of finite convex Lipschitz functions, including closedness
of the graph and compactness of its projection over a compact base. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped Topology

private theorem support_nonempty {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (x : Space d) : (supportSlopes φ x).Nonempty := by
  let E : Set (Space d × ℝ) := {p | φ p.1 < p.2}
  have hE : Convex ℝ E := by simpa [E] using hφ.1.convex_strict_epigraph
  have ho : IsOpen E := isOpen_lt (hφ.2.continuous.comp continuous_fst) continuous_snd
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hE ho
    (show (x,φ x) ∉ E by change ¬ φ x < φ x; exact lt_irrefl _)
  let c := f (0,1)
  have hsplit (y : Space d) (t : ℝ) : f (y,t) = f (y,0) + t*c := by
    rw [show (y,t) = (y,0) + t • ((0,1) : Space d × ℝ) by simp,
      f.map_add, f.map_smul]
    rfl
  have hc : c < 0 := by
    have h := hf (x,φ x + 1) (by change φ x < φ x + 1; linarith)
    simp only [hsplit x (φ x+1), hsplit x (φ x)] at h
    linarith
  have hb (y : Space d) : f (y,φ y) ≤ f (x,φ x) := by
    by_contra! h
    let t := (f (y,φ y) - f (x,φ x)) / (2*(-c))
    have ht : 0 < t := div_pos (sub_pos.2 h) (by linarith)
    have hs := hf (y,φ y+t) (by change φ y < φ y+t; linarith)
    have he : t * (-c) = (f (y,φ y) - f (x,φ x))/2 := by
      dsimp [t]
      field_simp [hc.ne]
    simp only [hsplit y (φ y+t), hsplit x (φ x)] at hs
    simp only [hsplit y (φ y), hsplit x (φ x)] at he h
    nlinarith
  let L := (-c)⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ (Space d) ℝ))
  let ξ := (InnerProductSpace.toDual ℝ (Space d)).symm L
  refine ⟨ξ, fun y => ?_⟩
  have h := hb y
  simp only [hsplit y (φ y), hsplit x (φ x)] at h
  change φ x + inner ℝ ξ (y-x) ≤ φ y
  rw [InnerProductSpace.toDual_symm_apply (y := L)]
  have hL : L (y-x) = (f (y,0) - f (x,0)) / (-c) := by
    change (-c)⁻¹ * f (y-x,0) = _
    rw [show ((y-x,0) : Space d × ℝ) = (y,0)-(x,0) by simp, f.map_sub, div_eq_mul_inv, mul_comm]
  rw [hL, ← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < -c)]
  linarith

theorem supportSlopes_subset_ball {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (x : Space d) : supportSlopes φ x ⊆ Metric.closedBall 0 1 := by
  intro ξ hξ
  change ∀ y, φ x + inner ℝ ξ (y-x) ≤ φ y at hξ
  have h := hξ (x+ξ)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h
  have hl := hφ.2.dist_le_mul (x+ξ) x
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at hl
  rw [Real.norm_eq_abs] at hl
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [le_abs_self (φ (x+ξ) - φ x), norm_nonneg ξ]

theorem supportSlopes_closed {d : ℕ} {φ : Space d → ℝ} (x : Space d) :
    IsClosed (supportSlopes φ x) := by
  have h : supportSlopes φ x = ⋂ y : Space d, {ξ | φ x + inner ℝ ξ (y-x) ≤ φ y} := by
    ext ξ
    simp [supportSlopes]
  rw [h]
  exact isClosed_iInter fun y => isClosed_le
    (continuous_const.add (continuous_id.inner continuous_const)) continuous_const

/-- The X1 support-slope statement, proved by strict epigraph separation. -/
theorem supportSlopes_compact {d : ℕ} {φ : Space d → ℝ}
    (hφ : ConvexLip φ) (x : Space d) :
    (supportSlopes φ x).Nonempty ∧ IsCompact (supportSlopes φ x) ∧
      supportSlopes φ x ⊆ Metric.closedBall 0 1 := by
  have hb := supportSlopes_subset_ball hφ x
  exact ⟨support_nonempty hφ x,
    (isCompact_closedBall _ _).of_isClosed_subset (supportSlopes_closed x) hb, hb⟩

theorem supportGraph_closed {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) :
    IsClosed {p : Space d × Space d | p.2 ∈ supportSlopes φ p.1} := by
  have h : {p : Space d × Space d | p.2 ∈ supportSlopes φ p.1} =
      ⋂ y : Space d, {p : Space d × Space d | φ p.1 + inner ℝ p.2 (y-p.1) ≤ φ y} := by
    ext p
    simp [supportSlopes]
  rw [h]
  exact isClosed_iInter fun y => isClosed_le
    ((hφ.2.continuous.comp continuous_fst).add
      (continuous_snd.inner (continuous_const.sub continuous_fst))) continuous_const

/-- The X2 compactness statement: project a closed bounded graph over the base. -/
theorem slopeImage_compact {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {S : Set (Space d)} (hS : IsCompact S) : IsCompact (slopeImage φ S) := by
  have hc := (hS.prod (isCompact_closedBall (0 : Space d) 1)).inter_right (supportGraph_closed hφ)
  have h : slopeImage φ S = Prod.snd ''
      ((S ×ˢ Metric.closedBall (0 : Space d) 1) ∩ {p | p.2 ∈ supportSlopes φ p.1}) := by
    ext ξ
    constructor
    · intro hξ
      obtain ⟨x,h⟩ := mem_iUnion.1 hξ
      obtain ⟨hx,hs⟩ := mem_iUnion.1 h
      exact ⟨(x,ξ),⟨⟨hx,supportSlopes_subset_ball hφ x hs⟩,hs⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨hx,_⟩,hy⟩,rfl⟩
      exact mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,hy⟩⟩
  rw [h]
  exact hc.image continuous_snd

end RepulsiveChaos.ConvexProof
