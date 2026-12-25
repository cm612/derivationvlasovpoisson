module
public import ChaosF.Section4.Proofs.ContactBetaVector
public import ChaosF.Section4.Proofs.PackingRow
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Classical Finset S4
set_option backward.isDefEq.respectTransparency false

theorem cbBetaVec_le_one (v : Pos) : cbBetaVec v ≤ 1 :=
  (cbBetaVec_decay v).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))

/-- The localized exponential test needs only a ball count, plus
an exponentially small tail. The logarithmic loss absorbs this relaxed
finite-radius version of the shell summation. -/
theorem contact_tube_sum_bound {n : ℕ} (u : Fin n → ℝ) (y : Fin n → Pos)
    (a r M V₀ V₁ : ℝ) (hr : 0<r) (hM : 0≤M)
    (hT : ContactTubes u y a (20*r) M V₀ V₁)
    (U : ℝ) (x v : Pos) (hv₀ : V₀≤‖v‖) (hv₁ : ‖v‖≤V₁)
    (S : Finset (Fin n)) (hS : ∀ j∈S,u j∈Icc U (U+a)) (H : ℝ) (hH : 1≤H) :
    ∑ j∈S, cbBetaVec (r⁻¹ • (x+(u j-U)•v-y j)) ≤
      27*M*H^3 + n*Real.exp (-20*H) := by
  classical
  let X := fun j => y j - (u j-U)•v
  let D := S.filter fun j => ‖x-X j‖ ≤ (20*r)*H
  have hc (w : Pos) : ((S.filter fun j => ‖X j-w‖≤20*r).card : ℝ) ≤ M := by
    have hsub : S.filter (fun j => ‖X j-w‖≤20*r) ⊆
      Finset.univ.filter (fun j => u j∈Icc U (U+a) ∧ ‖w+(u j-U)•v-y j‖≤20*r) := by
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS j hj'.1,?_⟩
      rw [show w+(u j-U)•v-y j = -(X j-w) by dsimp [X]; abel,norm_neg]
      exact hj'.2
    exact (by exact_mod_cast Finset.card_le_card hsub : (_:ℝ)≤_).trans (hT U w v hv₀ hv₁)
  have hD : (D.card:ℝ) ≤ 27*M*H^3 := by
    have he := packing_row_count X S (20*r) M (by positivity) hM hc x ((20*r)*H)
      (le_mul_of_one_le_right (by positivity) hH)
    convert he using 1
    field_simp
  have htail (j : Fin n) (hj : j∈S \ D) :
      cbBetaVec (r⁻¹ • (x+(u j-U)•v-y j)) ≤ Real.exp (-20*H) := by
    have hj' := Finset.mem_sdiff.mp hj
    have hdist : 20*r*H < ‖x-X j‖ := by
      by_contra! h
      exact hj'.2 (Finset.mem_filter.mpr ⟨hj'.1,h⟩)
    have he : x+(u j-U)•v-y j = x-X j := by dsimp [X]; abel
    rw [he]
    apply (cbBetaVec_decay _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have h := mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr hr.le)
    have h' : r⁻¹*(20*r*H) = 20*H := by field_simp
    rw [h'] at h
    linarith
  have hsub : D⊆S := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff (f:=fun j => cbBetaVec (r⁻¹ • (x+(u j-U)•v-y j))) hsub
  rw [← hsplit]
  calc
    _ ≤ (∑ _j∈S \ D,Real.exp (-20*H))+∑ _j∈D,1 :=
      add_le_add (Finset.sum_le_sum htail) (Finset.sum_le_sum fun j _ => cbBetaVec_le_one _)
    _ = (S \ D).card*Real.exp (-20*H)+D.card := by simp [nsmul_eq_mul]
    _ ≤ n*Real.exp (-20*H)+27*M*H^3 := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ((Finset.card_le_univ (s:=S \ D)).trans_eq (Fintype.card_fin n))) (Real.exp_pos _).le) hD
    _ = _ := by ring

end ChaosF.Proofs
