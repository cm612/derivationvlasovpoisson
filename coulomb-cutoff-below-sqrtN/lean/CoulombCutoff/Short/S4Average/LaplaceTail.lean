module

public import CoulombCutoff.Short.S4Average.TwoPartners
public import CoulombCutoff.Infra.Probability.Laplace
public import CoulombCutoff.Short.S4Average.TwoPartnersAuxTail

/-!
# Two partners: the Laplace trick and the tail

Realises rev4 L713-728 (node A.S4.20; R4.4.17b; Q11, Q16): "for the actual choice of `𝒢`,
`|X_j| ≲ D₀² τ M² = N^{-1/12}` for `j ∈ J ∩ 𝒢`.  This bound holds only on the samples under
consideration.  In order to preserve centring use `e^x ≤ 1 + x + 2x²` (`|x| ≤ 1`) (A.I6.11) and
`1 + x + 2x² > 0`.  Take `x = ± N^{0.002} X_j`.  On the event of the pointwise bounds majorise the
exponential of the sum by the product of the polynomials and integrate the latter over all `J`
variables.  The conditional integral is at most `exp(C_A N^{0.139} log^C N)`.  Hence the probability
of exceeding `p N^{-0.001}` in absolute value together with the stated bounds is at most
`2 exp(-c N^{0.141})`.  This absorbs the `exp(O(p log N))` possible choices of `𝒢`."
Lean form: for a *prescribed* colouring `ξ` and *prescribed* `𝒢` with `|𝒢ᶜ| ≤ K₁ p`, the
`μ_t^{⊗N}`-measure of the event
`{ |∑_{j∈J∩𝒢} X_j| > p N^{-0.001}, ∑_{i∈I}|a_i|² ≤ K₂/ε, ∀ i ∈ I∩𝒢: ∑_{i'∈I∩𝒢} Γ ≤ K₃ (log N)^κ D₀τ³M,
∀ j ∈ J∩𝒢: |X_j| ≤ K₄ (log N)^κ D₀²τM² }` is `≤ 2 exp(-c₀ N^{0.141})`, `c₀ > 0` and `N₀` depending on
`K₁,…,K₄, κ`, never on `ξ`, `𝒢`, `f`.  The union over the `≤ exp(O(p log N))` sets `𝒢` is taken in
`Colouring.lean`.
Differs from the paper: the three conditional bounds are explicit conjuncts of the event rather
than "samples under consideration"; the exponent `0.141` is `141/1000`; `c₀ = 1/2`; the hypothesis
`|𝒢ᶜ| ≤ K₁ p` is not used for a prescribed `𝒢`.
Proof: `pi_laplace_le` (TwoPartnersAuxTail) for `X` and `-X`, with `λ = N^{0.002}`, the event `A` of
the two bounds on the `I` variables, and `V = max(B, 0) max(S, 0)` from
`two_partner_second_moment_of_nonneg`; `laplace_tail_numerics` for the exponents.

Main declaration: `two_partner_tail`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Tail of the colour sum for a prescribed `𝒢`** (A.S4.20; R4.4.17b; Q11, Q16). The
hypothesis `|𝒢ᶜ| ≤ K₁ p` of the frozen form was dropped (DEVLOG 2026-12-17): it was unused, and
`eq:good` only gives `|𝒢ᶜ| ≤ C₀ (log N)^{κ₀} p`. -/
theorem two_partner_tail :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ K₂ K₃ K₄ κ : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ (ξ : Fin N → Bool) (𝒢 : Finset (Fin N)),
      Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)
        {Z | (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N < |c.colourSum N t Z ξ 𝒢| ∧
          (∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
            K₂ * (shortCutoff N)⁻¹) ∧
          (∀ i ∈ colourClass ξ false ∩ 𝒢, ∑ i' ∈ colourClass ξ false ∩ 𝒢,
            c.Gamma N t (Z i) (Z i') ≤
              K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) ∧
          (∀ j ∈ colourClass ξ true ∩ 𝒢,
            |c.Xfun N t Z (colourClass ξ false) 𝒢 (Z j)| ≤
              K₄ * Real.log N ^ κ * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2)} ≤
        ENNReal.ofReal (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ)))) := by
  intro χ hχ ω hω T hT c' hc' C Ψ K₂ K₃ K₄ κ
  refine ⟨1 / 2, by norm_num, ?_⟩
  obtain ⟨N₁, h1⟩ := two_partner_second_moment_of_nonneg χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, h2⟩ := Xfun_integrable χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₃, h3⟩ := laplace_tail_numerics K₂ K₃ K₄ κ
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN c hc t ht ξ 𝒢 => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  obtain ⟨hlb, hexp⟩ := h3 N hN₃
  -- notation: `I`, `J ∩ 𝒢`, `λ = N^{0.002}`, the threshold `θ` and the bounds
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin N), I = colourClass ξ false := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin N), J = colourClass ξ true ∩ 𝒢 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (N : ℝ) ^ (2 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = K₂ * (shortCutoff N)⁻¹ := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ,
      B₀ = K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      b = K₄ * Real.log N ^ κ * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = max B₀ 0 * max S₀ 0 := ⟨_, rfl⟩
  rw [← hlam, ← hb] at hlb
  rw [← hlam, ← hB₀, ← hS₀, ← hV, ← hθ] at hexp
  have hJI : Disjoint J I := by
    rw [hJ, hI, Finset.disjoint_left]
    intro j hj hj'
    simp only [colourClass, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj hj'
    rw [hj.1] at hj'
    exact Bool.noConfusion hj'
  -- the event `A` of the `I` variables
  obtain ⟨A, hA⟩ : ∃ A : Set (Config N), A = {Z | (∑ i ∈ I, ‖c.aVec N t Z I i‖ ^ 2 ≤ S₀) ∧
      ∀ i ∈ I ∩ 𝒢, ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') ≤ B₀} := ⟨_, rfl⟩
  have hΓm := c.measurable_Gamma hχ hω hT hc' hc N ht
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_and]
    refine MeasurableSet.inter (measurableSet_le ?_ measurable_const) ?_
    · exact Finset.measurable_sum I fun i _ =>
        (c.measurable_aVec hc.2.2.sol hN1 t I i).norm.pow_const 2
    · have e : {Z : Config N | ∀ i ∈ I ∩ 𝒢, ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') ≤ B₀} =
          ⋂ i ∈ I ∩ 𝒢, {Z : Config N | ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') ≤ B₀} := by
        ext Z
        simp
      rw [e]
      refine Finset.measurableSet_biInter _ fun i _ => measurableSet_le ?_ measurable_const
      exact Finset.measurable_sum _ fun i' _ =>
        (hΓm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply i')) :
          Measurable (Function.uncurry (c.Gamma N t) ∘ fun Z : Config N => (Z i, Z i')))
  have hAI : ∀ Z Z' : Config N, (∀ i ∈ I, Z i = Z' i) → Z ∈ A → Z' ∈ A := by
    intro Z Z' hZ hZA
    rw [hA] at hZA ⊢
    obtain ⟨hs, hr⟩ := hZA
    refine ⟨?_, fun i hi => ?_⟩
    · have e : ∑ i ∈ I, ‖c.aVec N t Z' I i‖ ^ 2 = ∑ i ∈ I, ‖c.aVec N t Z I i‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [c.aVec_congr N t hZ hi]
      rw [e]
      exact hs
    · have hiI := (Finset.mem_inter.1 hi).1
      have e : ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z' i) (Z' i') =
          ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') :=
        Finset.sum_congr rfl fun i' hi' => by rw [hZ i hiI, hZ i' (Finset.mem_inter.1 hi').1]
      rw [e]
      exact hr i hi
  have hV0 : 0 ≤ V := by rw [hV]; exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hXm : Measurable (Function.uncurry fun (Z : Config N) (w : Phase) => c.Xfun N t Z I 𝒢 w) :=
    c.measurable_Xfun hχ hω hT hc' hc hN1 ht I 𝒢
  -- on `A`: integrability, centring and the second moment (A.S4.19)
  have hXA : ∀ Z ∈ A, Integrable (fun w => c.Xfun N t Z I 𝒢 w) (vlasovMeasure c.f t) ∧
      Integrable (fun w => c.Xfun N t Z I 𝒢 w ^ 2) (vlasovMeasure c.f t) ∧
      ∫ w, c.Xfun N t Z I 𝒢 w ∂(vlasovMeasure c.f t) = 0 ∧
      (N : ℝ) * ∫ w, c.Xfun N t Z I 𝒢 w ^ 2 ∂(vlasovMeasure c.f t) ≤ V := by
    intro Z hZ
    rw [hA] at hZ
    obtain ⟨hs, hr⟩ := hZ
    obtain ⟨i1, i2⟩ := h2 N hN₂ c hc t ht Z I 𝒢
    obtain ⟨c0, m2⟩ := h1 N hN₁ c hc t ht Z I 𝒢 (max S₀ 0) (max B₀ 0) (le_max_right _ _)
      (hs.trans (le_max_left _ _)) (fun i hi => (hr i hi).trans (le_max_left _ _))
    exact ⟨i1, i2, c0, by rw [hV]; exact m2⟩
  -- the two signs (Laplace trick, Markov)
  have hplus := pi_laplace_le (vlasovMeasure c.f t) hN1 I J hJI
    (fun Z w => c.Xfun N t Z I 𝒢 w) hXm (fun Z Z' hZ => c.Xfun_congr N t 𝒢 hZ) A hAm hAI V hV0
    hXA lam b θ hlam0 hlb
  have hminus := pi_laplace_le (vlasovMeasure c.f t) hN1 I J hJI
    (fun Z w => -c.Xfun N t Z I 𝒢 w) hXm.neg
    (fun Z Z' hZ => by simp only [c.Xfun_congr N t 𝒢 hZ]) A hAm hAI V hV0
    (fun Z hZ => by
      obtain ⟨i1, i2, c0, m2⟩ := hXA Z hZ
      refine ⟨i1.neg, ?_, ?_, ?_⟩
      · simp only [neg_sq]; exact i2
      · rw [integral_neg, c0, neg_zero]
      · simp only [neg_sq]; exact m2)
    lam b θ hlam0 hlb
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hplus hminus).trans ?_))
  · intro Z hZ
    obtain ⟨h1', h2', h3', h4'⟩ := hZ
    unfold AvgCtx.colourSum at h1'
    rw [← hI, ← hJ, ← hθ] at h1'
    rw [← hI, ← hS₀] at h2'
    rw [← hI, ← hB₀] at h3'
    rw [← hI, ← hJ, ← hb] at h4'
    have hZA : Z ∈ A := by rw [hA]; exact ⟨h2', h3'⟩
    rcases lt_abs.1 h1' with h | h
    · exact Or.inl ⟨h, hZA, h4'⟩
    · refine Or.inr ⟨?_, hZA, fun j hj => ?_⟩
      · show θ < ∑ j ∈ J, -c.Xfun N t Z I 𝒢 (Z j)
        rw [Finset.sum_neg_distrib]
        exact h
      · show |-c.Xfun N t Z I 𝒢 (Z j)| ≤ b
        rw [abs_neg]
        exact h4' j hj
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.exp_le_exp.2 hexp
    linarith

end CoulombCutoff
