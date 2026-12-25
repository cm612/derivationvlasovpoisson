module

public import ChaosF.Section9.Proofs.LngCTargetPortion
public import ChaosF.Section9.Proofs.LngCTargetSample
public import ChaosF.Section9.Proofs.LngCShellAssemble

/-! # A sampled carrier list for the selected shell portions -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

theorem lngC_target_carrier :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ (D : Block N) (H : Entries N) (P : Pm) (k : ℕ) (τ : Fin k → VisitTest) (ω : Fin k → ℝ)
        (Ω A t B U x : ℝ) (s : Fin N → ℝ),
        (∀ e, 0 ≤ ω e) → ∑ e, ω e ≤ Ω → 0 < A →
        (∀ i, i ∉ D.O → ∀ a ∈ Icc 0 t, ∀ b ∈ Icc a t, b ≤ entry D H i →
          shellB D H U a b i ≤
            ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc a b, lngC_ShellTubeHit P D U i (τ e) u), ω e) →
        ∃ L : Finset (Fin k), (L.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧
          ∀ i, lngC_Portion D H t B A U x (s i) i → ∃ e ∈ L,
            ∃ u ∈ Icc (s i) t, u ≤ entry D H i ∧ lngC_ShellTubeHit P D U i (τ e) u ∧
              ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ B * sc (xT + x) N := by
  obtain ⟨C, hC, hpick⟩ := lngC_target_sample
  refine ⟨C, hC, ?_⟩
  intro N hN D H P k τ ω Ω A t B U x s hw hΩ hA hcov
  let Q := fun i => lngC_Portion D H t B A U x (s i) i
  let R := fun i e => ∃ u ∈ Icc (s i) t,
    u ≤ entry D H i ∧ lngC_ShellTubeHit P D U i (τ e) u ∧
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ B * sc (xT + x) N
  refine hpick N hN k ω Ω A hw hΩ hA Q R ?_
  intro i hi
  obtain ⟨hiO, a, ha, b, hb, he, hs, hmass, htrack⟩ := hi
  refine hmass.le.trans ((hcov i hiO a ha b hb he).trans ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw e)
  intro e he'
  obtain ⟨_, u, hu, hhit⟩ := Finset.mem_filter.mp he'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    u, ⟨hs.trans hu.1, hu.2.trans hb.2⟩, hu.2.trans he, hhit, htrack u hu⟩

end ChaosF.Proofs
