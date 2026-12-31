module

public import RieszChaos.ProofsB.VarCor.VarCorDenseAnalytic
public import RieszChaos.ProofsB.VarCor.VarCorDenseBlocks
public import RieszChaos.ProofsB.Dense.ClosureFromSupportedBlocks

/-! # Corollary `cor:dense` with one perturbation law for all profiles -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos

open RieszChaos.ProofsB

/-- The random perturbation in `cor:dense` (TeX 2804-2807), with a distribution which does
not depend on the profile `u`. -/
def CorDensePerturbationLaw (T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (A : ℝ) : Prop :=
  ∀ V₀ : Set CbSmoothProfile, IsOpen V₀ → (0 : CbSmoothProfile) ∈ V₀ →
    ∃ V : Set CbSmoothProfile, IsOpen V ∧ (0 : CbSmoothProfile) ∈ V ∧ V ⊆ V₀ ∧
      (∀ u ∈ profileOA A, ∀ v ∈ V, u + v ∈ profileOA (A + 1)) ∧
      ∃ ν : Measure CbSmoothProfile, IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, v ∈ V) ∧
        ∀ u ∈ profileOA A, ∀ᵐ v ∂ν, CorDenseSubsequenceProperty T k r D X (u + v)

theorem corollary_dense_law :
    ∀ A : ℝ, 0 < A → ∃ T_A : ℝ, 0 < T_A ∧
      ∀ (k : ℕ → ℕ) (r : ℕ → ℝ), (∀ N : ℕ, k N ≤ N) →
        Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
        (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
        Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
        ∀ (D : Set ℝ), IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) → D.Countable →
          ∀ (X : CbSmoothProfile → FixedDatumRaw),
            (∀ u ∈ profileOA (A + 1), fixedDatumInitial (X u) = normalizedExpDensity u) →
            (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
              CorDenseDenseGdelta T_A k r D X A ∧ CorDensePerturbationLaw T_A k r D X A := by
  intro A hA
  obtain ⟨T, R, c, C, hT, hR, hc, hC, hCount, hmain⟩ := dcl_analytic A hA
  refine ⟨T, hT, ?_⟩
  intro k r hk hfrac hr hrat D hD hDc X hInit hData
  obtain ⟨⟨BC⟩, hGrid⟩ := hmain k r hk hfrac hr hrat D hD hDc X hInit hData
  have hA0 : (0:ℝ) ≤ A := hA.le
  have hsub : profileOA A ⊆ profileOA (A+1) :=
    fun u hu => (show cbNorm16 u < A from hu).trans (by linarith)
  let B' : DenseCommonFrameBounds A T X :=
    ⟨BC.frame, fun u hu => BC.hFrame u (hsub hu), BC.C, BC.R, BC.Q, BC.hC, BC.hR, BC.hQ,
      BC.timeSmall, fun u hu => BC.field u (hsub hu), fun u hu => BC.density u (hsub hu),
      fun u hu => BC.score u (hsub hu)⟩
  have hr0 : ∀ᶠ N : ℕ in atTop, 0 < r N := hr.mono fun _ h => lt_of_lt_of_le zero_lt_one h
  have hne : D.Nonempty := by
    by_contra! hd
    have := hD.2 (show T ∈ Ioc (0:ℝ) T from ⟨hT, le_rfl⟩)
    simp [hd] at this
  obtain ⟨τ, hτ⟩ := hDc.exists_eq_range hne
  have hlocal : ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile, IsOpen V₀ →
      (0:CbSmoothProfile) ∈ V₀ → Nonempty (DenseSupportedPositiveBlocks A T k r D X u V₀ c C) := by
    intro u hu V₀ hV₀ h0
    obtain ⟨G⟩ := dense_local_grid_construction (R := R) (hsub hu) hV₀ h0 k r hk hfrac hr hrat
      (show (0:ℝ) ≤ 31 by norm_num)
    obtain ⟨cI, Cstar, hcI, hCs, hcert⟩ := hGrid u V₀ G
    exact ⟨dcl_blocks G hR hCount hfrac cI Cstar hcI hCs hcert⟩
  have hcat := (dense_canonical_uniform_conclusions_from_scaled hA0 k r hk hr τ hτ.symm hD.1 hDc
    hData (fun u hu => hInit u (hsub hu)) B'
    (dense_supported_block_selection hc hC hA0 hT.le hD.1 hDc hData hInit BC hlocal)).1
  refine ⟨hcat, ?_⟩
  intro V₀ hV₀ h0
  have hV₁ : IsOpen (V₀ ∩ {v | cbNorm16 v < 1}) :=
    hV₀.inter (isOpen_lt cbNorm16_continuous continuous_const)
  have h01 : (0:CbSmoothProfile) ∈ V₀ ∩ {v | cbNorm16 v < 1} := by
    refine ⟨h0, ?_⟩
    show cbNorm16 0 < 1
    rw [cbNorm16_zero]
    norm_num
  have h0A : (0:CbSmoothProfile) ∈ profileOA (A+1) := by
    unfold profileOA
    exact zero_mem_profileBall (by linarith)
  obtain ⟨G0⟩ := dense_local_grid_construction (R := R) h0A hV₁ h01 k r hk hfrac hr hrat
    (show (0:ℝ) ≤ 31 by norm_num)
  refine ⟨G0.V, G0.openV, G0.zeroV, fun v hv => (G0.subV hv).1, ?_, dcl_law G0,
    dcl_law_prob G0, dcl_law_ae G0, ?_⟩
  · intro u hu v hv
    have h1 : cbNormUpTo 16 u < A := hu
    have h2 : cbNormUpTo 16 v < 1 := (G0.subV hv).2
    have h3 := cbNormUpTo_add_le 16 u v
    show cbNormUpTo 16 (u+v) < A+1
    linarith
  · intro u hu
    have hu' : cbNorm16 u < A := hu
    obtain ⟨cI, Cstar, hcI, hCs, hcert⟩ := hGrid u (V₀ ∩ {v | cbNorm16 v < 1})
      (dcl_translate G0 hu' (fun v hv => (G0.subV hv).2))
    exact dcl_block_ae hc hC hA0 hT.le hD.1 hDc hk hr0 hData hInit BC
      (dcl_blocks (dcl_translate G0 hu' (fun v hv => (G0.subV hv).2)) hR hCount hfrac cI Cstar
        hcI hCs hcert)

end RieszChaos
