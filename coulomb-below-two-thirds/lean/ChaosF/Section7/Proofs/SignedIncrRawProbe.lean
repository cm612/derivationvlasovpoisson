module

public import ChaosF.Section7.Proofs.SignedIncrOffsets

@[expose] public section
namespace ChaosF.S7
open S6

/-- The denominator, like the predictor, does not see the partner's
state. This transports the positive-gate conclusion to the raw probe. -/
theorem signed_incr_den_congr_partner {N : ℕ} (F : Pred) (s : ℝ)
    (Z Z' : Config N) (i j : Fin N) (hij : i ≠ j) (hZ : ∀ k ≠ j, Z k = Z' k) :
    F.den s Z i j = F.den s Z' i j := by
  have hi := hZ i hij
  have hp (u : ℝ) : F.path s Z i u = F.path s Z' i u := by simp only [Pred.path,hi]
  have hr (k : Fin N) (hk : k ≠ j) (u : ℝ) :
      F.rel s Z i k u = F.rel s Z' i k u := by simp only [Pred.rel,Pred.path,hi,hZ k hk]
  have ha (u : ℝ) : F.acc s Z i j u = F.acc s Z' i j u := by
    unfold Pred.acc
    have he : (∑ k ∈ (Finset.univ.erase i).erase j,F.KR (F.rel s Z i k u).1) =
        ∑ k ∈ (Finset.univ.erase i).erase j,F.KR (F.rel s Z' i k u).1 := by
      refine Finset.sum_congr rfl fun k hk => ?_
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
  unfold Pred.den
  rw [hβ,hγ]

/-- With the right endpoint fixed, the relative position under a
positive gate is the unguarded raw left probe minus a constant. The
gate is needed only at the offset used by the increment. -/
theorem signed_incr_relative_raw_left {F : Pred} {N n : ℕ} (s t : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n)
    (x y : Pos) (hx : ‖x‖ ≤ 1) (hne : (M e).1 ≠ (M e).2)
    (hden : F.den s (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,y)))))
      (M e).1 (M e).2 = 1) :
    let Z (u v : Pos) := shift Zh (freeze M C e (glue M ξ (Function.update ω e (u,v))))
    let Z₀ := frozenRawArray Zh M ξ C ω e x
    (F.dz s (Z x y) (M e).1 (M e).2 t).1 =
      (F.path s Z₀ (M e).1 t+F.corr s Z₀ (M e).1 (M e).2 t).1-
      (F.pred s (Z 0 y) (M e).2 (M e).1 t).1 := by
  dsimp only
  have hd := signed_incr_den_congr_partner F s
    (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,0)))))
    (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,y)))))
    (M e).1 (M e).2 hne (fun k hk =>
      frozen_shift_update_congr_component Zh M ξ C ω e (x,0) (x,y) k
        (Or.inl rfl) (Or.inr hk))
  have hp := frozen_raw_pred_eq s Zh M hM ξ C ω e x hx t (hd.trans hden)
  rw [frozen_relative_separates s Zh M ξ C ω e hne x y t]
  rw [show (F.pred s (shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,0)))))
      (M e).1 (M e).2 t).1 =
      (F.path s (frozenRawArray Zh M ξ C ω e x) (M e).1 t+
        F.corr s (frozenRawArray Zh M ξ C ω e x) (M e).1 (M e).2 t).1 from by
    rw [←frozen_raw_array_eq Zh M hM ξ C ω e x hx,hp]]

end ChaosF.S7
