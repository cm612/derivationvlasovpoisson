module

public import ChaosF.Final.Proofs.ThbE

/-! # Thermal part, B3 (2/3): the GLZ tail for the core sum `B_t^N`.

`thb_B` is `charge N * pairSum univ (thb_cen ..)`, which is the normalised U-statistic `N^{-1} sum_{i<j}` of
`eq:glz`.  Applying `CoulombCutoff.glz_tail` to the centred core kernel (uniform constants, `thb_cen_glz`) gives a
Markov-type bound for `P(u <= |B_t^N|)` with an explicit power of `q`; the constant `Cg` of Part A does not depend
on the density, the time, `eps` or `N`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The normalised pair sum: `charge N * pairSum univ U Z = N^{-1} sum_i sum_{j > i} U(Z_i, Z_j)`. -/
lemma thb_pairSum_eq {N : ℕ} (U : Phase → Phase → ℝ) (Z : Config N) :
    charge N * pairSum Finset.univ U Z = (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, U (Z i) (Z j) := by
  unfold charge pairSum
  simp only [Finset.filter_lt_eq_Ioi]

/-- GLZ tail for the core sum, with a constant `Cg` uniform in the density, time, `eps`, `K` and `N`. -/
theorem thb_B_glz_tail {T pad C c : ℝ} : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (f : ℝ → Phase → ℝ), DensData T pad C c f →
    ∀ {ζ : ℝ → ℝ}, Cutoff ζ → ∀ {t : ℝ}, t ∈ paddedWindow T pad → ∀ {ε : ℝ}, 0 < ε → ∀ {K : ℝ},
    (∀ z : Phase, ∫ z', (thb_cen ζ ε f t z z') ^ 2 ∂(markLaw f t) ≤ K) →
    ∀ (N : ℕ), 1 ≤ N → ∀ (q : ℝ), 2 ≤ q → ∀ (u : ℝ), 0 < u →
    productLaw f t N {Z : Config N | u ≤ |charge N * pairSum Finset.univ (thb_cen ζ ε f t) Z|} ≤
      ENNReal.ofReal ((Cg * (Real.sqrt q * Real.sqrt K + q * (|K| + 1) +
        q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
        q ^ 2 / N * (4 * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε))) / u) ^ q) := by
  obtain ⟨Cg, hCg, hG⟩ := CoulombCutoff.glz_tail
  refine ⟨Cg, hCg, fun f hf ζ hζ t ht ε hε K hK N hN q hq u hu => ?_⟩
  have := thb_markLaw_prob hf ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := thb_cen_glz hf hζ ht hε hK
  have hS0 : 0 ≤ 4 * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε) :=
    (abs_nonneg _).trans (thb_cen_abs_le hf hζ ht hε 0 0)
  have key := hG (markLaw f t) (thb_cen ζ ε f t) h1 h2 h3 (Real.sqrt_nonneg K) (by positivity)
    (Real.sqrt_nonneg K) hS0 h4 h5 h6 h7 N hN q hq u hu
  have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t) := rfl
  have hset : {Z : Config N | u ≤ |charge N * pairSum Finset.univ (thb_cen ζ ε f t) Z|} =
      {Z : Config N | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, thb_cen ζ ε f t (Z i) (Z j)|} := by
    ext Z
    simp only [Set.mem_setOf_eq, thb_pairSum_eq]
  rw [hprod, hset]
  exact key

end ChaosF
