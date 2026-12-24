module
public import ChaosF.Section6.Proofs.InitialPartition
public import ChaosF.Section6.Proofs.InitialUnselected
public import ChaosF.Section6.Proofs.InitialScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem initial_crow_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    0 ≤ F.crow s Z i j := by
  unfold Pred.crow gz scRf powScale
  positivity

theorem initial_unselected_cost_pred {F : Pred} {N : ℕ} (s A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hS : F.Coarse s Zh A Λ S) (U : Finset (Fin N × Fin N))
    (hU : U ⊆ initialEdges (F:=F) s A Zh S)
    (hbad : ∀ e∈U, ¬F.Selected s Zh e.1 e.2) :
    ∑ e∈U, F.Jw s Zh (A+1) (F.hor N) e.1 e.2 ≤ Λ*initialBadBudget N := by
  classical
  refine (initial_unselected_cost S U _ _ (initial_J_nonneg s (A+1) Zh (F.hor N))
    (initial_crow_nonneg s Zh) (price_Jw_comm F s (A+1) Zh (F.hor N)) ?_).trans hS.sumB
  intro e he
  obtain ⟨hi,hj,hlt,hcand⟩ := initialEdges_mem s A Zh S e (hU he)
  refine ⟨hi,hj,hlt,?_⟩
  have hh := hbad e he
  unfold Pred.Selected at hh
  push_neg at hh
  obtain ⟨k,hki,hkj,himp⟩ := hh
  exact ⟨k,hki,hkj,by by_cases hlt : F.crow s Zh e.1 k < 1; exact Or.inr (himp hlt); exact Or.inl (le_of_not_gt hlt)⟩

/-- Express the marker-free predictor as the sum over the enlarged
candidates; all other pairs have zero work on unit offsets. -/
theorem initial_Pi_candidates {F : Pred} {N : ℕ} (s A : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (ξ : Fin N → Pos) (t₁ t₂ : ℝ)
    (hz : ∀ i j : Fin N, i≠j → ¬F.Cand s Zh A (Icc F.α F.θ) i j →
        F.work s (shift Zh ξ) (Icc t₁ t₂) i j = 0) :
    F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S =
      ∑ e ∈ initialEdges (F:=F) s A Zh S,
        F.mult s (shift Zh ξ) e.1 e.2 * F.work s (shift Zh ξ) (Icc t₁ t₂) e.1 e.2 := by
  classical
  unfold Pred.Pi initialEdges
  simp_rw [pi_mark_zero,mul_one,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i < j
  · by_cases hc : F.Cand s Zh A (Icc F.α F.θ) i j
    · simp [hij,hc]
    · simp [hij,hc,hz i j hij.ne hc]
  · simp [hij]

/-- Finite union bound with an arbitrary fixed number of matching
classes. The small probability of off-ball offsets is handled separately. -/
theorem initial_union_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (B : Set Ω) (U V : ι → Set Ω) (D : Set Ω)
    (hD : μ D=0) (δ : ℝ≥0∞) (hU : ∀ i, μ (U i) ≤ δ) (hV : ∀ i, μ (V i) ≤ δ)
    (hsub : B ⊆ D ∪ ((⋃ i, U i) ∪ (⋃ i, V i))) :
    μ B ≤ (2*(Fintype.card ι):ℝ≥0∞)*δ := by
  calc
    _ ≤ μ (D ∪ ((⋃ i, U i) ∪ (⋃ i, V i))) := measure_mono hsub
    _ ≤ μ D + μ ((⋃ i, U i) ∪ (⋃ i, V i)) := measure_union_le _ _
    _ ≤ _ := by
      rw [hD,zero_add]
      refine (measure_union_le _ _).trans ?_
      have hu := (measure_iUnion_le U).trans (ENNReal.tsum_le_tsum hU)
      have hv := (measure_iUnion_le V).trans (ENNReal.tsum_le_tsum hV)
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu hv
      calc
        _ ≤ _ := add_le_add hu hv
        _ = _ := by ring

end ChaosF.Proofs
