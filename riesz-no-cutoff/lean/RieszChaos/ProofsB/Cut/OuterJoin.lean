module

public import RieszChaos.ProofsB.Cut.OuterStep
public import RieszChaos.ProofsB.Cut.SubStageAdd
public import RieszChaos.ProofsB.Cut.AsmMovingIntegrable

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

theorem cut_outer_join {D : CutTrial} {N : ℕ} (hN : 1 ≤ N) {a b c E F : ℝ}
    (h₁ : cut_outer_step D N a b E) (h₂ : cut_outer_step D N b c F) :
    cut_outer_step D N a c (E+F) := by
  obtain ⟨P,hP,HP⟩ := h₁
  obtain ⟨Q,hQ,HQ⟩ := h₂
  refine ⟨fun s Z => P s Z + Q s Z,indg_ssc_add hP hQ,?_⟩
  intro s hs
  have hnull : productLaw (D.F N) s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero (D.meas N hN s (profileTimeInterval_subset hs)) N
  have hfree : ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    by_contra hz
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hz)
  have he : cut_outer_kernel D N a c =
      fun r z w => cut_outer_kernel D N a b r z w + cut_outer_kernel D N b c r z w := by
    funext r z w
    unfold cut_outer_kernel
    ring
  obtain ⟨_,hM,hE⟩ := cut_sub_stage_add D N hs hfree hP hQ (HP s hs).1 (HQ s hs).1
  rw [he]
  exact ⟨hM,hE.trans (add_le_add (HP s hs).2 (HQ s hs).2)⟩

/-- One geometric increment equals the cost of one full shell. -/
theorem cut_outer_increment {C p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ C → 0 ≤ K ∧ ∀ a : ℝ, 0 < a →
      C * (2*a)^p = K * ((2*a)^p - a^p) := by
  have hh : 1 < (2:ℝ)^p := Real.one_lt_rpow (by norm_num) hp
  refine ⟨C * (2:ℝ)^p / (2^p-1),fun hC => ⟨div_nonneg (by positivity)
    (sub_nonneg.mpr hh.le),?_⟩⟩
  intro a ha
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha.le]
  field_simp [ne_of_gt (sub_pos.mpr hh)]
  <;> ring

end RieszChaos.ProofsB
