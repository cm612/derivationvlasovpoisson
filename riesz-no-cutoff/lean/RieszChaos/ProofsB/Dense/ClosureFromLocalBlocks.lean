module

public import RieszChaos.ProofsB.Dense.CommonFrameFromExistence
public import RieszChaos.ProofsB.Dense.CanonicalUniformConclusion

/-! # The dense statement reduced to local measured information blocks -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set
open scoped Topology

/-- The one remaining input to the dense conclusion: one measured local
perturbation block construction, uniform in the observation window
chosen in this theorem. No global measurability or frame hypothesis
on the supplied datum is required beyond the frozen regularity. -/
theorem dense_corollary_from_local_blocks (A : ℝ) (hA : 0<A) :
    ∃ T_A : ℝ, 0<T_A ∧
      ∀ (k : ℕ→ℕ) (r : ℕ→ℝ), (∀ N,k N≤N) →
      Tendsto (fun N : ℕ=>(k N:ℝ)/(N:ℝ)) atTop (𝓝 1) →
      (∀ᶠ N in atTop,1≤r N) →
      Tendsto (fun N : ℕ=>r N/denseRN k N) atTop (𝓝 0) →
      ∀ D : Set ℝ, IsDenseSubset D (Ioc (0:ℝ) T_A) → D.Countable →
      ∀ X : CbSmoothProfile→FixedDatumRaw,
        (∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u) →
        (∀ u∈profileOA (A+1),IsSmoothFixedDatum T_A (X u)) →
        DenseLocalAffinityInput A T_A k r D (denseCanonicalDatum ∘ X) →
        CorDenseDenseGdelta T_A k r D X A ∧ CorDenseRandomPerturbation T_A k r D X A := by
  obtain ⟨T,hT,H⟩ := dense_common_frame_from_existence hA.le
  refine ⟨T,hT,?_⟩
  intro k r hk _ hr _ D hD hDc X hinit hdata hlocal
  have hne : D.Nonempty := by
    by_contra! hd
    have := hD.2 (show T∈Ioc (0:ℝ) T from ⟨hT,le_rfl⟩)
    simp [hd] at this
  obtain ⟨τ,hτ⟩ := hDc.exists_eq_range hne
  obtain ⟨B⟩ := H X hinit hdata
  exact dense_canonical_uniform_conclusions_on_window hA.le k r hk hr τ hτ.symm hD.1 hDc hdata
    (fun u hu=>hinit u ((show cbNorm16 u<A from hu).trans (by linarith))) B hlocal

end RieszChaos.ProofsB
