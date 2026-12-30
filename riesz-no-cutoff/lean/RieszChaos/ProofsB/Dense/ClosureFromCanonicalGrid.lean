module

public import RieszChaos.ProofsB.Dense.ClosureFromSupportedBlocks
public import RieszChaos.ProofsB.Dense.CanonicalGridAssembly

/-! # The same supported canonical grid closes the frozen dense conclusion -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set
open scoped Topology

/-- The independently chosen short horizon needs only its true
common frame. The supported perturbation sequence and its mesh
are constructed here; the certificate is the only analytic input. -/
theorem dense_corollary_from_canonical_grid {A T R c C : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hR : 0 ≤ R) (hc : 0 < c) (hC : 0 < C)
    (hCount : (2*R+5)^6 ≤ C)
    (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N,k N ≤ N)
    (hfrac : Tendsto (fun N : ℕ=>(k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop,1 ≤ r N) (hrat : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0))
    (O : Set ℝ) (hO : IsDenseSubset O (Ioc (0:ℝ) T)) (hOc : O.Countable)
    (X : CbSmoothProfile→FixedDatumRaw)
    (hInit : ∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u)
    (hData : ∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u))
    (B : DenseCommonFrameBounds (A+1) T X)
    (hGrid : ∀ u∈profileOA A,∀ V₀ : Set CbSmoothProfile,
      ∀ G : DenseLocalGridConstruction A R u V₀ k r 31,
        DenseGridAnalyticInput G T c C O X) :
    CorDenseDenseGdelta T k r O X A ∧ CorDenseRandomPerturbation T k r O X A := by
  have hne : O.Nonempty := by
    by_contra! hd
    have := hO.2 (show T∈Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
    simp [hd] at this
  obtain ⟨τ,hτ⟩ := hOc.exists_eq_range hne
  have hsub : profileOA A⊆profileOA (A+1) :=
    fun u hu=>(show cbNorm16 u < A from hu).trans (by linarith)
  let B' : DenseCommonFrameBounds A T X :=
    ⟨B.frame,fun u hu=>B.hFrame u (hsub hu),B.C,B.R,B.Q,B.hC,B.hR,B.hQ,B.timeSmall,
      fun u hu=>B.field u (hsub hu),fun u hu=>B.density u (hsub hu),fun u hu=>B.score u (hsub hu)⟩
  have hlocal : ∀ u∈profileOA A,∀ V₀ : Set CbSmoothProfile,IsOpen V₀ →
      (0:CbSmoothProfile)∈V₀ → Nonempty (DenseSupportedPositiveBlocks A T k r O X u V₀ c C) := by
    intro u hu V₀ hV₀ h0
    obtain ⟨G⟩ := dense_local_grid_construction (R:=R) hu hV₀ h0 k r hk hfrac hr hrat
      (show (0:ℝ) ≤ 31 by norm_num)
    exact dense_supported_positive_of_grid G hR hCount hfrac (hGrid u hu V₀ G)
  exact dense_canonical_uniform_conclusions_from_scaled hA.le k r hk hr τ hτ.symm hO.1 hOc hData
    (fun u hu=>hInit u (hsub hu)) B'
    (dense_supported_block_selection hc hC hA.le hT.le hO.1 hOc hData hInit B hlocal)

end RieszChaos.ProofsB
