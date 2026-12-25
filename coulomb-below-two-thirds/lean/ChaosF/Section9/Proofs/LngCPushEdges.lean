module

public import ChaosF.Section9.Proofs.LngCPushMatch

/-! # Edges between a target and a slow regular partner -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

def lngC_push_edge {N : ℕ} (P : Pm) (D : Block N) (L : ℝ → Finset VisitTest)
    (e : Fin N × Fin N) : Prop :=
  ¬ Sec D e.1 ∧ ∃ x, IsLvl N x ∧ (∃ τ ∈ L x, ∃ u, Hits P D τ u e.1) ∧
    Meets D (P.Lv N * sc (xT + (if Sec D e.2 then xf else xD)) N)
      (P.Lv N * sc (xVp x) N) e.1 e.2

theorem lngC_push_cover {N : ℕ} (P : Pm) (D : Block N) (L : ℝ → Finset VisitTest)
    (hO : Closed D D.O) (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀)
    (θ : ℝ) (hθ : 0 < θ) (hk : 0 ≤ D.k)
    (hcount : ∀ M : Finset (Fin N × Fin N), Apart D M → (∀ e ∈ M, lngC_push_edge P D L e) →
      (M.card : ℝ) ≤ θ / (4 * ((P.m₀ : ℝ) + 1)) * D.k) :
    ∃ W : Finset (Fin N), Closed D W ∧ (W.card : ℝ) ≤ θ / 2 * D.k ∧
      ∀ i j, i ∉ D.O → j ∉ D.O → i ≠ j → lngC_push_edge P D L (i,j) → i ∈ W ∨ j ∈ W := by
  let E := Finset.univ.filter fun e : Fin N × Fin N =>
    (e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2) ∧ lngC_push_edge P D L e
  obtain ⟨M,hs,ha,W,hW,_,hw,hcov⟩ := lngC_push_match P D hO hsize E
    (fun _ he => (Finset.mem_filter.mp he).2.1)
  have hc := hcount M ha fun _ he => (Finset.mem_filter.mp (hs he)).2.2
  refine ⟨W,hW,?_,fun i j hi hj hne he => hcov (i,j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hi,hj,hne⟩,he⟩)⟩
  have hw' : (W.card : ℝ) ≤ 2 * (P.m₀ : ℝ) * M.card := by exact_mod_cast hw
  refine hw'.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hk
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end ChaosF.Proofs
