module

public import ChaosF.Section7.Proofs.SignedClippedSourceTails

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

/-- Reindex the second-colour fibre by its own finite type. It contains
all outside marks, not just sources active in the retained list. -/
theorem signed_source_fibre_tails {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → Phase)
    (hX : ∀ i, Measurable (X i)) (hXi : ∀ i, Integrable (fun z => ‖X i z‖^2) μ)
    (σ : ℝ) (hσ : 0 ≤ σ) (hMom : ∀ i, (Fintype.card κ:ℝ)*(∫ z, ‖X i z‖^2 ∂μ) ≤ σ^2)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (p : ℝ) (hp : 0 < p)
    (D : Ω → ℝ) (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hDcap : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hDdom : ∀ z, (∑ i, π i*min p ‖X i z‖) ≤ D z)
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t)
    (hvar : (Fintype.card κ:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let Y := fun i z => rproj p (X i z)
    let H := fun i (Z : κ → Ω) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
    let G := fun Z : κ → Ω => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
    let W := ∑ i, π i
    let E := Real.sqrt (2*V*t)+(2*b)*t/3
    let ν := Measure.pi fun _ : κ => μ
    ν {Z | W*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
    ν {Z | W*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
    ν {Z | W*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Ω) e
  let ρ := Measure.pi fun _ : Fin n => μ
  let ν := Measure.pi fun _ : κ => μ
  have hMP : MeasurePreserving E ρ ν := measurePreserving_piCongrLeft (fun _ : κ => μ) e
  have hmeas (S : Set (κ → Ω)) : ν S = ρ (E ⁻¹' S) := by
    rw [←hMP.map_eq,E.map_apply]
  let Y := fun i z => rproj p (X i z)
  let W := ∑ i, π i
  let t₀ := Real.sqrt (2*V*t)+(2*b)*t/3
  have hcomp (Z : Fin n → Ω) (j : Fin n) : E Z (e j) = Z j := by
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : κ => Ω) e Z j
  have heq (Z : Fin n → Ω) (A : Ω → ℝ) : (∑ j : κ, A (E Z j)) = ∑ j : Fin n, A (Z j) := by
    rw [←e.sum_comp (fun j => A (E Z j))]
    simp only [hcomp]
  have heq' (Z : Fin n → Ω) (i : ι) :
      (∑ j : κ, (Y i (E Z j)-∫ z, Y i z ∂μ)) =
       ∑ j : Fin n, (Y i (Z j)-∫ z, Y i z ∂μ) := by
    rw [←e.sum_comp (fun j => Y i (E Z j)-∫ z, Y i z ∂μ)]
    simp only [hcomp]
  obtain ⟨h₁,h₂,h₃⟩ := signed_clipped_source_tails μ n X hX hXi σ hσ hMom π hπ p hp D hD
    b hb hDcap hDdom V t hV ht hvar
  constructor
  · change ν {Z | W*(Real.sqrt 2*σ)+t₀ ≤
      ∑ i, π i*‖∑ j : κ, (Y i (Z j)-∫ z, Y i z ∂μ)‖} ≤ _
    rw [hmeas]
    simpa only [Set.preimage_setOf_eq,heq'] using h₁
  constructor
  · change ν {Z | W*(2*σ^2)+(2*p)*t₀ ≤
      ∑ i, π i*signedHuber p ‖∑ j : κ, (Y i (Z j)-∫ z, Y i z ∂μ)‖} ≤ _
    rw [hmeas]
    simpa only [Set.preimage_setOf_eq,heq'] using h₂
  · change ν {Z | W*(σ^2/p)+t₀ ≤
      ∑ j : κ, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)} ≤ _
    rw [hmeas]
    have hev (Z : Fin n → Ω) := heq Z (fun z => ∑ i, π i*(if p < ‖X i z‖ then p else 0))
    simpa only [Set.preimage_setOf_eq,hev] using h₃

end ChaosF.S7
