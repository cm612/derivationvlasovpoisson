module
public import ChaosF.Section6.Proofs.FrozenMeanAffineTimeJets
public import ChaosF.Section6.Proofs.FrozenMeanWeightedJets

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
noncomputable local instance (j : ℕ) : MeasurableSpace (Pos [×j]→L[ℝ] Pos) := borel _
local instance (j : ℕ) : BorelSpace (Pos [×j]→L[ℝ] Pos) := ⟨rfl⟩
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The high spatial derivatives of a time-integrated affine term
are obtained by integrating the same weighted derivatives pointwise.
The integrable envelope is allowed to vary in time. -/
theorem frozen_affine_integral_jet (μ : Measure ℝ) (U : Set Pos) (hU : IsOpen U)
    (K : Pos → Pos) (hK : ContDiff ℝ ∞ₛ K)
    (L : ℝ → Pos →L[ℝ] Pos) (b : ℝ → Pos) (hL : Measurable L) (hb : Measurable b)
    (a : ℝ → ℝ) (ha : Measurable a) (C : ℕ → ℝ → ℝ)
    (hC : ∀ j, Integrable (C j) μ)
    (hbound : ∀ᵐ u ∂μ, ∀ x∈U, ∀ j,
      ‖a u • iteratedFDeriv ℝ j (fun y => K (L u y+b u)) x‖≤C j u) :
    let G := fun x => ∫ u, a u • K (L u x+b u) ∂μ
    ContDiffOn ℝ ∞ₛ G U ∧ ∀ x∈U, ∀ j,
      ‖iteratedFDeriv ℝ j G x‖≤∫ u, C j u ∂μ := by
  let D := fun x u => a u • K (L u x+b u)
  let p := fun x u j => iteratedFDeriv ℝ j (D · u) x
  have hc (u : ℝ) : ContDiff ℝ ∞ₛ (D · u) :=
    (hK.comp ((L u).contDiff.add contDiff_const)).const_smul _
  have heq (x : Pos) (u : ℝ) (j : ℕ) : p x u j =
      a u • iteratedFDeriv ℝ j (fun y => K (L u y+b u)) x := by
    exact iteratedFDeriv_const_smul_apply'
      ((hK.comp ((L u).contDiff.add contDiff_const)).of_le (by simp)).contDiffAt
  have hresult (n : ℕ) :
      ContDiffOn ℝ n (fun x => ∫ u, D x u ∂μ) U ∧ ∀ x∈U, ∀ j≤n,
        iteratedFDeriv ℝ j (fun x => ∫ u, D x u ∂μ) x = ∫ u, p x u j ∂μ ∧
        ‖iteratedFDeriv ℝ j (fun x => ∫ u, D x u ∂μ) x‖≤∫ u, C j u ∂μ := by
    apply frozen_weighted_integral_jets μ U hU n D p C
    · intro x hx j hj
      simp only [heq]
      exact (ha.stronglyMeasurable.smul (frozen_affine_kernel_time_jet K hK L b hL hb x j)).aestronglyMeasurable
    · exact fun j _ => hC j
    · exact hbound.mono fun u hu x hx j _ => by rw [heq]; exact hu x hx j
    · refine ae_of_all _ fun u => ?_
      exact ((hc u).of_le (by simp : (n:WithTop ENat)≤∞ₛ)).ftaylorSeries.hasFTaylorSeriesUpToOn U

  exact ⟨contDiffOn_infty.mpr (fun n => (hresult n).1),fun x hx j => ((hresult j).2 x hx j le_rfl).2⟩

end ChaosF.S6
