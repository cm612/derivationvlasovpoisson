module
public import ThermalChaos.Chaos.CommonEvent
public import ThermalChaos.Chaos.Prelude.Marginal

/-! Gate E2b, block A.  A13: from the common-set entropy bound to the marginals (TeX L126-142,
L745-751, `eq:chaos`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- A13a (TeX L745-751): from a common set to the total variation of the true marginals, with the
mixture with the cemetery.  For any sign and any `CommonSet` `G` (error `C N^{-α}`, entropy `≤ C`):
`TV(F_N^{(k)}(t), Q_k) ≤ C N^{-α} + √(C k / N)` for `t ∈ [0,T]`, `1 ≤ k ≤ N`.
Proof route: `F_N(t) = P(𝒢) P_t + P(𝒢ᶜ) P_t'` with `P_t = conditionalF G t` (alive on `G`, since
`G ⊆ {T < ζ}`), so `TV(F^{(k)}, P_t^{(k)}) ≤ P(𝒢ᶜ) ≤ C N^{-α}` (total variation of a mixture, the cemetery
is just an atom of the enlarged space); `laws_symmetric` (`P_t` invariant under relabelling since `G` is
symmetric); `block_marginal_tv` (R2) with `C₁ = C` gives `TV(P_t^{(k)}, Q_k) ≤ √(C k/N)`.
Difference from the paper: explicit constants `C N^{-α} + √(C k/N)` rather than "`C_T(√(k/N)+N^{-α})`";
the clause of `AttractionConclusion` follows with `C' = max(C, √C)`. -/
theorem marginal_tv_common_set (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (C α : ℝ) (hC : 0 < C)
    (G : Set (Config g N)) (hG : CommonSet g s β T C α ρ N G) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) / 2 ≤
        C * (N:ℝ)^(-α) + Real.sqrt (C * k / N) :=
  ChaosProofs.marginal_tv_common_set_proof g hg s β Cρ T hβ hCρ hT ρ heq N hN C α hC G hG

/-- A13b (TeX L126-142, `theo:main` and `eq:chaos`): the attractive theorem's conclusion is the
conjunction of the common set (A12d) and the marginal bound (A13a); the headline constant is
`C' = max(C, √C)`.  Stated as a theorem so that the packaging, not only the ingredients, is a visible
step; it is a pure consequence of `common_set_entropy` and `marginal_tv_common_set`. -/
theorem attraction_conclusion_of_common_set (g : Geometry) (hg : ValidGeometry g) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ρ : Position g → ℝ)
    (heq : Equilibrium g .attract β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (C α : ℝ) (hC : 0 < C)
    (G : Set (Config g N)) (hG : CommonSet g .attract β T C α ρ N G) :
    AttractionConclusion g β T (max C (Real.sqrt C)) α ρ N := by
  rw [attractionConclusion_iff]
  refine ⟨G, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG
    refine ⟨h1, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_),
      fun t ht => (h6 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro k hk1 hk t ht
    refine (marginal_tv_common_set g hg .attract β Cρ T hβ hCρ hT ρ heq N hN C α hC G hG
      k hk1 hk t ht).trans ?_
    have hs : Real.sqrt (C * k / N) = Real.sqrt C * Real.sqrt ((k:ℝ) / N) := by
      rw [mul_div_assoc, Real.sqrt_mul hC.le]
    rw [hs]
    have h1 : C ≤ max C (Real.sqrt C) := le_max_left _ _
    have h2 : Real.sqrt C ≤ max C (Real.sqrt C) := le_max_right _ _
    have hn : 0 ≤ (N:ℝ)^(-α) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hq : 0 ≤ Real.sqrt ((k:ℝ) / N) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h1 hn, mul_le_mul_of_nonneg_right h2 hq]

end ThermalChaos
