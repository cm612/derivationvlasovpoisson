module

public import VPFPChaos.Tracking.H4.Close.DDens1

/-!
# The flux and source identities from the six families

For a fixed time, the flux pairing of the density `J` with a continuous compactly supported test field
`Ψ` is the sum over the three coordinates of the positive and negative family pieces. It equals the
sample-side flux integral of the killed weight against the regular flux vector.

Main declarations: `trkH4d_e_norm`, `trkH4d_flux_generic`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- The basis vectors have norm one. -/
lemma trkH4d_e_norm (l : Fin 3) : ‖trkH4d_e l‖ = 1 := by
  unfold trkH4d_e
  simp

/-- The coordinate pairing of a bounded continuous compactly supported field is bounded. -/
lemma trkH4d_pair_bdd {k : ℕ} (l : Fin 3) (Ψ : (Fin k → Phase) → Pos) (hΨ : Continuous Ψ)
    (hΨc : HasCompactSupport Ψ) :
    Measurable (fun z => inner ℝ (trkH4d_e l) (Ψ z)) ∧
      ∃ C : ℝ, ∀ z, |inner ℝ (trkH4d_e l) (Ψ z)| ≤ C := by
  refine ⟨(continuous_const.inner hΨ).measurable, ?_⟩
  obtain ⟨C, hC⟩ := hΨ.bounded_above_of_compact_support hΨc
  refine ⟨C, fun z => ?_⟩
  exact (abs_real_inner_le_norm _ _).trans (by rw [trkH4d_e_norm, one_mul]; exact hC z)

/-- **Flux identity.** For one time, with the six pieces of the flux density given by the families,
the pairing of `∑_l (g⁺_l - g⁻_l) e_l` against `Ψ` integrates to the sample-side flux integral of
`G ⟪V, Ψ(X)⟫`, which is also integrable. -/
theorem trkH4d_flux_generic {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (X0 : Ω → (Fin k → Phase)) (G0 : Ω → ℝ) (V0 : Ω → Pos)
    (gp gm : Fin 3 → (Fin k → Phase) → ℝ)
    (hpl : ∀ (l : Fin 3) (ψ : (Fin k → Phase) → ℝ), Measurable ψ → (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
      Integrable (fun z => ψ z * gp l z) ∧
      Integrable (fun ω => G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0 * ψ (X0 ω)) P ∧
      ∫ z, ψ z * gp l z = ∫ ω, G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0 * ψ (X0 ω) ∂P)
    (hml : ∀ (l : Fin 3) (ψ : (Fin k → Phase) → ℝ), Measurable ψ → (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
      Integrable (fun z => ψ z * gm l z) ∧
      Integrable (fun ω => G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * ψ (X0 ω)) P ∧
      ∫ z, ψ z * gm l z = ∫ ω, G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * ψ (X0 ω) ∂P)
    (Ψ : (Fin k → Phase) → Pos) (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) :
    Integrable (fun ω => G0 ω * inner ℝ (V0 ω) (Ψ (X0 ω))) P ∧
      ∫ z, inner ℝ (∑ l : Fin 3, (gp l z - gm l z) • trkH4d_e l) (Ψ z)
        = ∫ ω, G0 ω * inner ℝ (V0 ω) (Ψ (X0 ω)) ∂P := by
  -- the test functions `⟪e_l, Ψ⟫`
  have hψ : ∀ l : Fin 3, Measurable (fun z => inner ℝ (trkH4d_e l) (Ψ z)) ∧
      ∃ C : ℝ, ∀ z, |inner ℝ (trkH4d_e l) (Ψ z)| ≤ C := fun l => trkH4d_pair_bdd l Ψ hΨ hΨc
  -- the pointwise sample identity
  have hsamp : ∀ ω, G0 ω * inner ℝ (V0 ω) (Ψ (X0 ω))
      = ∑ l : Fin 3, (G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))
          - G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) := by
    intro ω
    rw [trkH4d_inner_eq_sum (V0 ω) (Ψ (X0 ω)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := max_zero_sub_max_neg_zero_eq_self (inner ℝ (trkH4d_e l) (V0 ω))
    linear_combination (-(G0 ω * inner ℝ (trkH4d_e l) (Ψ (X0 ω)))) * h
  -- integrability of each sample piece
  have hintP : ∀ l : Fin 3, Integrable (fun ω => G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0
        * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) P :=
    fun l => (hpl l _ (hψ l).1 (hψ l).2).2.1
  have hintM : ∀ l : Fin 3, Integrable (fun ω => G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0
        * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) P :=
    fun l => (hml l _ (hψ l).1 (hψ l).2).2.1
  have hsumI : Integrable (fun ω => ∑ l : Fin 3, (G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0
        * inner ℝ (trkH4d_e l) (Ψ (X0 ω))
          - G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω)))) P :=
    integrable_finsetSum _ fun l _ => (hintP l).sub (hintM l)
  refine ⟨?_, ?_⟩
  · exact hsumI.congr (ae_of_all _ fun ω => (hsamp ω).symm)
  · -- z-side: expand into the six families
    have hzside : ∀ z, inner ℝ (∑ l : Fin 3, (gp l z - gm l z) • trkH4d_e l) (Ψ z)
        = ∑ l : Fin 3, (inner ℝ (trkH4d_e l) (Ψ z) * gp l z
            - inner ℝ (trkH4d_e l) (Ψ z) * gm l z) := by
      intro z
      rw [sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, real_inner_comm]
      ring
    simp_rw [hzside]
    have hzI : ∀ l : Fin 3, Integrable (fun z => inner ℝ (trkH4d_e l) (Ψ z) * gp l z)
        ∧ Integrable (fun z => inner ℝ (trkH4d_e l) (Ψ z) * gm l z) := fun l =>
      ⟨(hpl l _ (hψ l).1 (hψ l).2).1, (hml l _ (hψ l).1 (hψ l).2).1⟩
    have hsum1 : ∫ z, ∑ l : Fin 3, (inner ℝ (trkH4d_e l) (Ψ z) * gp l z
          - inner ℝ (trkH4d_e l) (Ψ z) * gm l z)
        = ∑ l : Fin 3, ∫ z, (inner ℝ (trkH4d_e l) (Ψ z) * gp l z
          - inner ℝ (trkH4d_e l) (Ψ z) * gm l z) :=
      integral_finsetSum _ (fun l _ => (hzI l).1.sub (hzI l).2)
    rw [hsum1]
    have hstep : ∀ l : Fin 3, ∫ z, (inner ℝ (trkH4d_e l) (Ψ z) * gp l z
            - inner ℝ (trkH4d_e l) (Ψ z) * gm l z)
          = ∫ ω, (G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))
            - G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) ∂P := by
      intro l
      rw [integral_sub (hzI l).1 (hzI l).2]
      rw [integral_sub (hintP l) (hintM l)]
      rw [(hpl l _ (hψ l).1 (hψ l).2).2.2, (hml l _ (hψ l).1 (hψ l).2).2.2]
    simp_rw [hstep]
    have hsum2 : ∫ ω, ∑ l : Fin 3, (G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0
          * inner ℝ (trkH4d_e l) (Ψ (X0 ω))
          - G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) ∂P
        = ∑ l : Fin 3, ∫ ω, (G0 ω * max (inner ℝ (trkH4d_e l) (V0 ω)) 0
          * inner ℝ (trkH4d_e l) (Ψ (X0 ω))
          - G0 ω * max (-inner ℝ (trkH4d_e l) (V0 ω)) 0 * inner ℝ (trkH4d_e l) (Ψ (X0 ω))) ∂P :=
      integral_finsetSum _ (fun l _ => (hintP l).sub (hintM l))
    rw [← hsum2]
    exact integral_congr_ae (ae_of_all _ fun ω => (hsamp ω).symm)

end VPFPChaos.Tracking.H4.Close
