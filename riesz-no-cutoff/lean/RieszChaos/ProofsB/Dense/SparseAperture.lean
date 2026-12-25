module

public import RieszChaos.ProofsB.Dense.SparseLogAtTop

/-! # One aperture separates the two logarithmic Fisher scales -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

/-- Choose the aperture before observing the grid. Any fixed error
budget is then absorbed eventually at each specified positive time
on the very same sparse sequence. -/
theorem dense_sparse_fixed_aperture {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    {c d δ : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hδ : 0 < δ) :
    ∃ ξ : ℝ,0 < ξ ∧ ξ ≤ 1/8 ∧ ξ ≤ δ/2 ∧ 32*d*ξ ≤ c ∧
      ∀ E B t : ℝ,0 < t →
        ∀ᶠ j in atTop,32*(E+B) ≤ c*ξ^6*(t*Real.log (G.m j:ℝ)) := by
  let ξ : ℝ := min (1/8) (min (δ/2) (c/(32*(d+1))))
  have hξ : 0 < ξ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hξc : ξ ≤ c/(32*(d+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ξ,hξ,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_⟩
  · have H := (le_div_iff₀ (show 0 < 32*(d+1) by positivity)).mp hξc
    nlinarith only [H,hξ]
  · intro E B t ht
    have hL := (dense_sparse_log_atTop G ht).const_mul_atTop (show 0 < c*ξ^6 by positivity)
    exact (tendsto_atTop.1 hL) (32*(E+B))

end RieszChaos.ProofsB
