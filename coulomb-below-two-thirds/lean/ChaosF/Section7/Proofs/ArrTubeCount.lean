module

public import ChaosF.Section7.Proofs.ArrTubeMatch
public import ChaosF.Section7.Proofs.ArrTubeDet
public import ChaosF.Section7.Proofs.ArrTubeWeights

/-! # Receiver and pair counts in a window -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_tube_count {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (D S' S : Finset (Fin N)) (κ Λ K z y u : ℝ)
    (hs : S ⊆ S') (hd : ∀ i ∈ S, i ∉ D) (hc : F.Coarse (L.I.from' b) Z 20 Λ S')
    (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hy : 0 ≤ y) (hb : ∀ i ∈ S, arr_Window.Bounded N (Z i))
    (hspd : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4*logScale N^2)
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hm : arr_MatchAt F L b Z D κ K (arr_tube_vol N y u) z y u)
    (W : arr_Window) (hw : W.Valid F N) :
    let B := Hits F L b Z W.w y u W.l W.r
    let V := arr_tube_vol N y u
    ((S.filter fun i => B i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20*scRf N).card:ℝ) ≤
        (4*K*Λ)*(1+(N:ℝ)^2*scTau N*(scRf N)^2*V) ∧
    ((((S.filter B) ×ˢ S).filter fun e =>
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ) ≤
        (4*K*Λ^2)*(1+(N:ℝ)^2*scTau N*z^2*V) := by
  intro B V
  let s := L.I.from' b
  let Pc (i j : Fin N) := i ≠ j ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ 20*scRf N
  let Pf := Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let Kc := K*(1+(N:ℝ)^2*scTau N*(scRf N)^2*V)
  let Kf := K*(1+(N:ℝ)^2*scTau N*z^2*V)
  have hV : 0 ≤ V := arr_tube_vol_nonneg hy u
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hKc : 0 ≤ Kc := by dsimp [Kc]; positivity
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hPc (i : Fin N) (_ : i ∈ S) (j : Fin N) (_ : j ∈ S) (hp : Pc i j) :
      (F.cgraph s Z 20).Adj i j :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hp.1,Or.inl hp.2⟩
  have hshared (k : ℕ) (M : Fin k → Fin 2 → Fin N) (hi : Function.Injective (Function.uncurry M))
      (hmem : ∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ B (M e 0)) :
      ((∀ e, Pf (M e 0) (M e 1)) → (k:ℝ) ≤ Kf) ∧
      ((∀ e, Pc (M e 0) (M e 1)) → (k:ℝ) ≤ Kc) := by
    apply hm W hw u (Or.inl le_rfl) k M hi
    · intro e j
      fin_cases j
      · exact hd _ (hmem e).1
      · exact hd _ (hmem e).2.1
    · intro e
      exact ⟨hb _ (hmem e).1,(hmem e).2.2,hspd _ (hmem e).1 _ (hmem e).2.1⟩
  have hcountC := (arr_tube_det F s Z S' S Λ Kc Pc B hs hc hΛ hKc hPc
    (fun k M hi hmem => (hshared k M hi (fun e =>
      ⟨(hmem e).1,(hmem e).2.1,(hmem e).2.2.2⟩)).2 (fun e => (hmem e).2.2.1))).1
  have hcountF := (arr_tube_det F s Z S' S Λ Kf Pf B hs hc hΛ hKf hf
    (fun k M hi hmem => (hshared k M hi (fun e =>
      ⟨(hmem e).1,(hmem e).2.1,(hmem e).2.2.2⟩)).1 (fun e => (hmem e).2.2.1))).2
  constructor
  · refine le_trans ?_ (hcountC.trans_eq (by dsimp [Kc]; ring))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simpa only [Finset.mem_filter,Pc,ne_comm] using hi
  · exact hcountF.trans_eq (by dsimp [Kf]; ring)

end ChaosF.Proofs
