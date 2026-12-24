module
public import ChaosF.Section6.Proofs.FrozenMeanPartner
public import ChaosF.Section6.Proofs.RestoreOffsets
public import ChaosF.Section6.Proofs.ProbeGeometry

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- The left offset is not clipped in this auxiliary array. The other
marks remain fixed; the right partner is excluded by the predictor. -/
noncomputable def frozenRawArray {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos) :
    Config N :=
  Function.update (shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0)))))
    (M e).1 ((Zh (M e).1).1 - scRf N • x,(Zh (M e).1).2)

theorem frozen_raw_array_eq {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos) (hx : ‖x‖ ≤ 1) :
    frozenRawArray Zh M ξ Q ω e x =
      shift Zh (freeze M Q e (glue M ξ (Function.update ω e (x,0)))) := by
  classical
  funext k
  unfold frozenRawArray
  by_cases hk : k = (M e).1
  · subst k
    rw [Function.update_self]
    have hkeep := (restore_receiver_not_mem M hM Q e).1
    simp only [shift,freeze,if_neg hkeep,probe_glue_first M hM,Function.update_self,Prod.fst,
      clip,if_pos hx]
  · rw [Function.update_of_ne hk]
    exact frozen_shift_update_congr_component Zh M ξ Q ω e (0,0) (x,0) k
      (Or.inr hk) (Or.inl rfl)

/-- On the unit offset ball the true left predictor agrees with its
unclipped, unguarded extension, when the selected guard is one. -/
theorem frozen_raw_pred_eq {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos)
    (hx : ‖x‖ ≤ 1) (t : ℝ)
    (hden : F.den s (shift Zh (freeze M Q e (glue M ξ (Function.update ω e (x,0)))))
      (M e).1 (M e).2 = 1) :
    let Z := frozenRawArray Zh M ξ Q ω e x
    F.pred s Z (M e).1 (M e).2 t = F.path s Z (M e).1 t+F.corr s Z (M e).1 (M e).2 t := by
  dsimp only
  rw [frozen_raw_array_eq Zh M hM ξ Q ω e x hx]
  simp only [Pred.pred,hden,inv_one,one_smul]

/-- Exact affine-model input: in the unguarded frozen position map, only
the receiver path in the force arguments varies with the left offset. -/
theorem frozen_raw_position_formula {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos) (t : ℝ) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenRawArray Zh M ξ Q ω e x
    let Z₀ := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0))))
    let Xr (u : ℝ) := (F.E.φ u s ((Zh i).1-scRf N • x,(Zh i).2)).1
    (F.path s Z i t+F.corr s Z i j t).1 =
      Xr t + ∫ u in s..t, (t-u) •
        (charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
          F.KR (Xr u-(F.path s Z₀ k u).1) - ChaosF.E F.E.f u (Xr u)) := by
  classical
  dsimp only
  let i := (M e).1
  let j := (M e).2
  let Z := frozenRawArray Zh M ξ Q ω e x
  let Z₀ := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0))))
  let Xr (u : ℝ) := (F.E.φ u s ((Zh i).1-scRf N • x,(Zh i).2)).1
  have hi (u : ℝ) : (F.path s Z i u).1 = Xr u := by
    simp only [Z,frozenRawArray,Pred.path,i,Function.update_self,Xr]
  have hk (u : ℝ) (k : Fin N) (hk : k ≠ i) : F.path s Z k u = F.path s Z₀ k u := by
    simp only [Z,Z₀,frozenRawArray,Pred.path,i,Function.update_of_ne hk]
  change (F.path s Z i t+F.corr s Z i j t).1 = _
  rw [Prod.fst_add,hi]
  congr 1
  change (∫ u in s..t, (t-u) • F.acc s Z i j u) = _
  apply intervalIntegral.integral_congr
  intro u _
  change (t-u) • (charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
    F.KR ((F.path s Z i u).1-(F.path s Z k u).1) -
    ChaosF.E F.E.f u (F.path s Z i u).1) =
    (t-u) • (charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
    F.KR (Xr u-(F.path s Z₀ k u).1) - ChaosF.E F.E.f u (Xr u))
  rw [hi]
  have he :
      (∑ k ∈ (Finset.univ.erase i).erase j, F.KR (Xr u-(F.path s Z k u).1)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, F.KR (Xr u-(F.path s Z₀ k u).1) := by
    refine Finset.sum_congr rfl ?_
    intro k hmem
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    rw [hk u k hki]
  rw [he]

end ChaosF.S6
