module
public import ChaosF.Section6.Proofs.FrozenOffsets

@[expose] public section
namespace ChaosF.S6
open Set

/-- The predictor of one endpoint does not use the state of its partner. -/
theorem frozen_pred_congr_except_partner {N : ℕ} (F : Pred) (s : ℝ)
    (Z Z' : Config N) (i j : Fin N) (hij : i ≠ j) (hZ : ∀ k ≠ j, Z k = Z' k) (t : ℝ) :
    F.pred s Z i j t = F.pred s Z' i j t := by
  have hi := hZ i hij
  have hp (u : ℝ) : F.path s Z i u = F.path s Z' i u := by simp only [Pred.path,hi]
  have hr (k : Fin N) (hk : k ≠ j) (u : ℝ) :
      F.rel s Z i k u = F.rel s Z' i k u := by simp only [Pred.rel,Pred.path,hi,hZ k hk]
  have ha (u : ℝ) : F.acc s Z i j u = F.acc s Z' i j u := by
    unfold Pred.acc
    have he : (∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z i k u).1) =
        ∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z' i k u).1 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hr k (Finset.mem_erase.mp hk).1]
    rw [he,hp]
  have hc (u : ℝ) : F.corr s Z i j u = F.corr s Z' i j u := by
    unfold Pred.corr
    simp_rw [ha]
  have hβ : F.beta s Z i j = F.beta s Z' i j := by
    unfold Pred.beta
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [hr k (Finset.mem_erase.mp hk).1]
  have hγ : F.gam s Z i j = F.gam s Z' i j := by
    unfold Pred.gam
    simp_rw [hc]
  unfold Pred.pred Pred.den
  rw [hp,hβ,hγ,hc]

/-- Changing a component of the receiving offset changes only
the corresponding initial particle state. -/
theorem frozen_shift_update_congr_component {N n : ℕ} (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x y : Pos × Pos) (k : Fin N)
    (hL : x.1 = y.1 ∨ k ≠ (M e).1) (hR : x.2 = y.2 ∨ k ≠ (M e).2) :
    shift Zh (freeze M Q e (glue M ξ (Function.update ω e x))) k =
      shift Zh (freeze M Q e (glue M ξ (Function.update ω e y))) k := by
  classical
  simp only [shift,freeze,glue]
  split_ifs with hF h₁ h₂
  · rfl
  · by_cases h : h₁.choose = e
    · have hk : k = (M e).1 := h ▸ h₁.choose_spec
      simp only [h,Function.update_self,hL.resolve_right (not_not.mpr hk)]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  · by_cases h : h₂.choose = e
    · have hk : k = (M e).2 := h ▸ h₂.choose_spec
      simp only [h,Function.update_self,hR.resolve_right (not_not.mpr hk)]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
  · rfl

/-- Given the other offsets, the two positional predictors separate
into functions of their own offsets. -/
theorem frozen_relative_separates {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (hne : (M e).1 ≠ (M e).2)
    (x y : Pos) (t : ℝ) :
    let A (u v : Pos) := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (u,v))))
    (F.dz s (A x y) (M e).1 (M e).2 t).1 =
      (F.pred s (A x 0) (M e).1 (M e).2 t).1 -
        (F.pred s (A 0 y) (M e).2 (M e).1 t).1 := by
  dsimp only
  let A (u v : Pos) := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (u,v))))
  have hleft : F.pred s (A x y) (M e).1 (M e).2 t = F.pred s (A x 0) (M e).1 (M e).2 t :=
    frozen_pred_congr_except_partner F s _ _ _ _ hne
      (fun k hk => frozen_shift_update_congr_component Zh M ξ Q ω e (x,y) (x,0) k
        (Or.inl rfl) (Or.inr hk)) t
  have hright : F.pred s (A x y) (M e).2 (M e).1 t = F.pred s (A 0 y) (M e).2 (M e).1 t :=
    frozen_pred_congr_except_partner F s _ _ _ _ hne.symm
      (fun k hk => frozen_shift_update_congr_component Zh M ξ Q ω e (x,y) (0,y) k
        (Or.inr hk) (Or.inl rfl)) t
  change (F.dz s (A x y) (M e).1 (M e).2 t).1 = _
  unfold Pred.dz
  rw [hleft,hright]
  rfl

end ChaosF.S6
