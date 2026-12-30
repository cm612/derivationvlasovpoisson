module

public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # The single sparse supported grid has logarithm tending to infinity -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

/-- Every fixed positive observation time yields arbitrarily large
logarithmic gain along the same mesh that already meets the original
particle count and parameter-width constraints. -/
theorem dense_sparse_log_atTop {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j=>t*Real.log (G.m j:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun j : ℕ=>t*((j:ℝ)+1)^2) (fun j=>?_ ) ?_
  · have hj := (G.mesh j).2.2.2
    have hr := (G.population j).2.2
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (sq_nonneg _) hr).trans hj) ht.le
  · apply tendsto_atTop.2
    intro b
    refine eventually_atTop.2 ⟨⌈b/t⌉₊,fun j hj=>?_⟩
    have hb : b/t ≤ (j:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    have hb' : b ≤ t*j := by
      simpa [mul_comm] using (div_le_iff₀ ht).mp hb
    have hj' : (j:ℝ) ≤ ((j:ℝ)+1)^2 := by
      nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
    exact hb'.trans (mul_le_mul_of_nonneg_left hj' ht.le)

end RieszChaos.ProofsB
