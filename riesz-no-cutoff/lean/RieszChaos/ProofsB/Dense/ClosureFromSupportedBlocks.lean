module

public import RieszChaos.ProofsB.Dense.CommonFrameFromExistence
public import RieszChaos.ProofsB.Dense.CanonicalUniformConclusion
public import RieszChaos.ProofsB.Dense.SupportedBlockSelection

/-! # Exact closure with one explicit local Fisher certificate -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set
open scoped Topology

/-- The frozen category and random statements with only the supported
local block construction left as an input. In particular none of the
profile, characteristic, affinity or joint measurability hypotheses
are additional to the frozen statement. -/
theorem dense_corollary_from_supported_blocks (A : ℝ) (hA : 0<A) :
    ∃ T_A : ℝ, 0<T_A ∧
      ∀ (k : ℕ→ℕ) (r : ℕ→ℝ), (∀ N,k N≤N) →
      Tendsto (fun N : ℕ=>(k N:ℝ)/(N:ℝ)) atTop (𝓝 1) →
      (∀ᶠ N in atTop,1≤r N) →
      Tendsto (fun N : ℕ=>r N/denseRN k N) atTop (𝓝 0) →
      ∀ D : Set ℝ, IsDenseSubset D (Ioc (0:ℝ) T_A) → D.Countable →
      ∀ X : CbSmoothProfile→FixedDatumRaw,
        (∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u) →
        (∀ u∈profileOA (A+1),IsSmoothFixedDatum T_A (X u)) →
        (∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ u∈profileOA A,∀ V₀,IsOpen V₀ →
          (0:CbSmoothProfile)∈V₀ → Nonempty (DenseSupportedPositiveBlocks A T_A k r D X u V₀ c C)) →
        CorDenseDenseGdelta T_A k r D X A ∧ CorDenseRandomPerturbation T_A k r D X A := by
  obtain ⟨T,hT,H⟩ := dense_common_frame_extended hA.le
  refine ⟨T,hT,?_⟩
  intro k r hk _ hr _ D hD hDc X hinit hdata hlocal
  have hne : D.Nonempty := by
    by_contra! hd
    have := hD.2 (show T∈Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
    simp [hd] at this
  obtain ⟨τ,hτ⟩ := hDc.exists_eq_range hne
  obtain ⟨B⟩ := H X hinit hdata
  obtain ⟨c,C,hc,hC,hl⟩ := hlocal
  have hsub : profileOA A⊆profileOA (A+1) :=
    fun u hu=>(show cbNorm16 u<A from hu).trans (by linarith)
  let B' : DenseCommonFrameBounds A T X :=
    ⟨B.frame,fun u hu=>B.hFrame u (hsub hu),B.C,B.R,B.Q,B.hC,B.hR,B.hQ,B.timeSmall,
      fun u hu=>B.field u (hsub hu),fun u hu=>B.density u (hsub hu),fun u hu=>B.score u (hsub hu)⟩
  exact dense_canonical_uniform_conclusions_from_scaled hA.le k r hk hr τ hτ.symm hD.1 hDc hdata
    (fun u hu=>hinit u (hsub hu)) B'
    (dense_supported_block_selection hc hC hA.le hT.le hD.1 hDc hdata hinit B hl)

end RieszChaos.ProofsB
