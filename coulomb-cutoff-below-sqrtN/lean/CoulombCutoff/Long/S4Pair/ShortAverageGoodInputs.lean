module

public import CoulombCutoff.Long.S4Pair.ShortAverageSetupTests
public import CoulombCutoff.Long.S4Pair.ShortAverageActualMedium

/-! Extract the actual shifted marks and the omitted-row/acceleration
budget at a good regular time. -/

@[expose] public section

namespace CoulombCutoff

open Set

theorem shortAvg_shiftMap_continued_marks {N : ℕ} (e : PairEnv)
    {Cb cc c₁ T ts t : ℝ} {tl Φ : ℝ → Config N → Config N}
    (hshift : e.IsShiftMap Cb cc c₁ T N tl)
    (Z₀ : Config N) (i j : Fin N) (ht : t ∈ Icc 0 T) (hstop : t ≤ ts)
    (hsmall : ∀ k, ‖tl t (Φ t Z₀) k - Φ t Z₀ k‖ ≤ etaScale e.β N) :
    let z := tl t (Φ t Z₀) i
    let z' := tl t (Φ t Z₀) j
    let q := shortAvgExtended Φ e.φ ts Z₀ t i
    let q' := shortAvgExtended Φ e.φ ts Z₀ t j
    z.1 = q.1 ∧ z'.1 = q'.1 ∧ ‖z-q‖ ≤ etaScale e.β N ∧
      ‖z'-q'‖ ≤ etaScale e.β N ∧ ‖(z.2-z'.2)-(q.2-q'.2)‖ ≤ 2*etaScale e.β N := by
  intro z z' q q'
  have hq : q = Φ t Z₀ i := by simp [q, shortAvgExtended, hstop]
  have hq' : q' = Φ t Z₀ j := by simp [q', shortAvgExtended, hstop]
  have hs := (hshift t ht (Φ t Z₀)).2
  rw [hq, hq']
  refine ⟨(hs i).1, (hs j).1, hsmall i, hsmall j, ?_⟩
  rw [show z.2 - z'.2 - ((Φ t Z₀ i).2 - (Φ t Z₀ j).2) =
    (z.2 - (Φ t Z₀ i).2) - (z'.2 - (Φ t Z₀ j).2) by abel]
  have hi := (norm_snd_le (z - Φ t Z₀ i)).trans (hsmall i)
  have hj := (norm_snd_le (z' - Φ t Z₀ j)).trans (hsmall j)
  change ‖z.2 - (Φ t Z₀ i).2‖ ≤ etaScale e.β N at hi
  change ‖z'.2 - (Φ t Z₀ j).2‖ ≤ etaScale e.β N at hj
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 700000 in
theorem shortAvg_good_basic_inputs {N : ℕ} (e : PairEnv)
    {Cb cc T M C₁ C₂ A B U t : ℝ} {Z : Config N}
    {tl Φ : ℝ → Config N → Config N} {G : ℝ → Config N → Finset (Fin N)}
    (ho : OccupationCondition e.β C₁ C₂ Z) (hr : (t,Z) ∈ e.regSet Cb cc N T M tl Φ)
    (hg : (t,Z) ∉ shortAvgBadTests e Cb cc T M C₁ C₂ A B U tl Φ G) :
    e.CutoffNear Cb cc N Φ t Z ∧
    (∀ i : Fin N, ‖e.eVelPath (shiftPath Φ tl t Z) t i‖ ≤ A) ∧
    (↑((G t (tl t Z))ᶜ.card) : ℝ) ≤ B ∧
    (∀ i : Fin N, e.Bi Cb N t (tl t Z) i ≤ U) ∧
    (∀ i : Fin N, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) := by
  have hs : ¬ (¬ e.CutoffNear Cb cc N Φ t Z ∨
      (∃ i : Fin N, A < ‖e.eVelPath (shiftPath Φ tl t Z) t i‖) ∨
      B < (↑((G t (tl t Z))ᶜ.card) : ℝ) ∨
      (∃ i : Fin N, U < e.Bi Cb N t (tl t Z) i) ∨
      ∃ i : Fin N, etaScale e.β N < ‖tl t Z i - Z i‖) :=
    fun h => hg ⟨ho,hr,h⟩
  refine ⟨not_not.mp (fun h => hs (Or.inl h)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact le_of_not_gt (fun h => hs (Or.inr (Or.inl ⟨i,h⟩)))
  · exact le_of_not_gt (fun h => hs (Or.inr (Or.inr (Or.inl h))))
  · intro i
    exact le_of_not_gt (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,h⟩)))))
  · intro i
    exact le_of_not_gt (fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,h⟩)))))

end CoulombCutoff
