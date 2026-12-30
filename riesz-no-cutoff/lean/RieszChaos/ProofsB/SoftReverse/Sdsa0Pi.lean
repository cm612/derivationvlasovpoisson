module

public import RieszChaos.Setting.Prelude
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Restrict

/-! # Product formulas for lower integrals and density measures on `Config N` (prefix `sdsa_`)

`sdsa_lintegral_pi`: the lower integral of a product of one-coordinate functions against a product measure
factorises.  `sdsa_pi_withDensity`: the product of `N` copies of a density measure is the density measure with the
product density. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos

variable {α : Type*} [MeasurableSpace α]

/-- Lower integral of a product of one-coordinate functions under a product measure. -/
theorem sdsa_lintegral_pi (ν : Measure α) [SigmaFinite ν] :
    ∀ (n : ℕ) (h : Fin n → α → ENNReal), (∀ i, Measurable (h i)) →
      ∫⁻ Z : Fin n → α, ∏ i, h i (Z i) ∂(Measure.pi fun _ : Fin n => ν) = ∏ i, ∫⁻ z, h i z ∂ν
  | 0, h, _ => by
    simp
  | n + 1, h, hh => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0 with he
    let g : α × (Fin n → α) → ENNReal := fun p => h 0 p.1 * ∏ j : Fin n, h (Fin.succ j) (p.2 j)
    have hg : Measurable g := by
      apply Measurable.mul
      · exact (hh 0).comp measurable_fst
      · apply Finset.measurable_prod
        intro j _
        exact (hh (Fin.succ j)).comp ((measurable_pi_apply j).comp measurable_snd)
    have hfun : ∀ Z : Fin (n + 1) → α, ∏ i, h i (Z i) = g (e Z) := by
      intro Z
      simp only [g, he, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      simp [Fin.tail]
    have hY : Measurable (fun Y : Fin n → α => ∏ j, h (Fin.succ j) (Y j)) :=
      Finset.measurable_prod _ (fun j _ => (hh (Fin.succ j)).comp (measurable_pi_apply j))
    calc ∫⁻ Z : Fin (n + 1) → α, ∏ i, h i (Z i) ∂(Measure.pi fun _ : Fin (n + 1) => ν)
        = ∫⁻ Z : Fin (n + 1) → α, g (e Z) ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
          congr 1
          funext Z
          exact hfun Z
      _ = ∫⁻ p, g p ∂((ν).prod (Measure.pi fun j : Fin n => ν)) := hmp.lintegral_comp hg
      _ = (∫⁻ x, h 0 x ∂ν) * ∫⁻ Y : Fin n → α, ∏ j, h (Fin.succ j) (Y j) ∂(Measure.pi fun _ : Fin n => ν) :=
          lintegral_prod_mul (hh 0).aemeasurable hY.aemeasurable
      _ = ∏ i, ∫⁻ z, h i z ∂ν := by
          rw [sdsa_lintegral_pi ν n (fun j => h (Fin.succ j)) (fun j => hh _), Fin.prod_univ_succ]

/-- The product of `N` copies of a density measure is the density measure with the product density. -/
theorem sdsa_pi_withDensity (ν : Measure α) [SigmaFinite ν] (φ : α → ENNReal) (hφ : Measurable φ)
    [SigmaFinite (ν.withDensity φ)] (N : ℕ) :
    Measure.pi (fun _ : Fin N => ν.withDensity φ)
      = (Measure.pi fun _ : Fin N => ν).withDensity (fun Z : Fin N → α => ∏ i, φ (Z i)) := by
  apply Measure.pi_eq
  intro s hs
  have hA : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  have hpt : ∀ Z : Fin N → α, (Set.univ.pi s).indicator (fun Z : Fin N → α => ∏ i, φ (Z i)) Z
      = ∏ i, (s i).indicator φ (Z i) := by
    intro Z
    by_cases hZ : ∀ i, Z i ∈ s i
    · have hmem : Z ∈ Set.univ.pi s := fun i _ => hZ i
      rw [indicator_of_mem hmem]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hZ i) _).symm)
    · push_neg at hZ
      obtain ⟨i, hi⟩ := hZ
      have hnmem : Z ∉ Set.univ.pi s := fun h => hi (h i (Set.mem_univ i))
      rw [indicator_of_notMem hnmem]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  calc ∫⁻ Z, (Set.univ.pi s).indicator (fun Z : Fin N → α => ∏ i, φ (Z i)) Z ∂(Measure.pi fun _ : Fin N => ν)
      = ∫⁻ Z, ∏ i, (s i).indicator φ (Z i) ∂(Measure.pi fun _ : Fin N => ν) :=
        lintegral_congr (fun Z => hpt Z)
    _ = ∏ i, ∫⁻ z, (s i).indicator φ z ∂ν :=
        sdsa_lintegral_pi ν N (fun i => (s i).indicator φ) (fun i => hφ.indicator (hs i))
    _ = ∏ i, (ν.withDensity φ) (s i) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

end RieszChaos.ProofsB
