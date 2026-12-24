module
public import ChaosF.Section6.Proofs.CoarseEncounter
public import ChaosF.Section6.Proofs.CoarseForestScales
public import ChaosF.Section6.Proofs.CoarseKernelBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseFullGraph (F : Pred) (N : ℕ) (s A U C : ℝ) (Z : Config N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => coarseEncounter F N s ((A+1)*scRf N) U C (Z i) (Z j)

theorem coarseFullGraph_adj {F : Pred} {N : ℕ} (s A U C : ℝ) (Z : Config N) {i j : Fin N} :
    (coarseFullGraph F N s A U C Z).Adj i j ↔ i ≠ j ∧ coarseEncounter F N s ((A+1)*scRf N) U C (Z i) (Z j) := by
  unfold coarseFullGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun h => ⟨h.1,h.2.elim id (coarseEncounter_symm _ _ _ _ _ _ _ _).mpr⟩,fun h => ⟨h.1,Or.inl h.2⟩⟩

theorem coarseFullGraph_contains {F : Pred} {N : ℕ} (s A U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hA : 0 ≤ A) (hU : 0 < U) (Z : Config N) (hv : ∀ i, ‖(Z i).2‖ ≤ U) :
    F.cgraph s Z A ≤ coarseFullGraph F N s A U Cf Z := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  intro i j hij
  rw [Pred.cgraph,SimpleGraph.fromRel_adj] at hij
  have hvisit : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N := by
    rcases hij.2 with h'|h'
    · exact h'
    · obtain ⟨t,ht,hr⟩ := h'
      refine ⟨t,ht,?_⟩
      change ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ _
      rw [norm_sub_rev]
      exact hr
  obtain ⟨t,ht,hx⟩ := hvisit
  have ht' : t ∈ F.hor N := ⟨ht.1,by linarith [h.ok.length,ht.2]⟩
  have hx' : ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ (A+1)*scRf N :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  exact (coarseFullGraph_adj s A U Cf Z).mpr ⟨hij.1,coarseEncounter_of_visit s ((A+1)*scRf N) U P Bs T pad Cf cf h hpad (by positivity) hU _ _ (hv i) (hv j) ⟨t,ht',hx'⟩⟩

theorem coarseFullGraph_Jzero {F : Pred} {N : ℕ} (s A U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hA : 0 ≤ A) (hU : 0 < U) (Z : Config N) (hv : ∀ i, ‖(Z i).2‖ ≤ U)
    (i j : Fin N) (hij : i ≠ j) (he : ¬ (coarseFullGraph F N s A U Cf Z).Adj i j) :
    F.Jw s Z (A+1) (F.hor N) i j = 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hno (t : ℝ) (ht : t ∈ F.hor N) : ¬ ‖(F.rel s Z i j t).1‖ ≤ (A+1)*scRf N := by
    intro hx
    exact he ((coarseFullGraph_adj s A U Cf Z).mpr ⟨hij,coarseEncounter_of_visit s ((A+1)*scRf N) U P Bs T pad Cf cf h hpad
      (by positivity) hU _ _ (hv i) (hv j) ⟨t,ht,hx⟩⟩)
  unfold Pred.Jw
  have hzero : (∫ t in F.hor N, if ‖(F.rel s Z i j t).1‖ ≤ (A+1)*scRf N then min 1 ‖(F.rel s Z i j F.α).2‖ else 0) = 0 := by
    calc
      _ = ∫ t in F.hor N, (0:ℝ) := setIntegral_congr_fun measurableSet_Icc (fun t ht => if_neg (hno t ht))
      _ = 0 := by simp
  rw [hzero,mul_zero]
end ChaosF.Proofs
