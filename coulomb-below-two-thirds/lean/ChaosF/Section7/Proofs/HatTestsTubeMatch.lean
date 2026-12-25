module

public import ChaosF.Section7.Proofs.HatTestsTubeCatalogue
public import ChaosF.Section7.Proofs.HatTestsTubeBatch
public import ChaosF.Section7.Proofs.ArrTubeRound

/-! # Rounding translated tube tests without altering the receivers -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

def hatTubeFineAt {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N) (ξ : Fin N → Pos)
    (D : Finset (Fin N)) (K₀ κ Λ V z y u : ℝ) : Prop :=
  let Z := shift Zh ξ
  let Y := fun i j t => ypos F L false Z i j t +
    if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  ∀ W : arr_Window, W.Valid F N → ∀ v, (v ≤ u ∨ 1 ≤ u) →
    ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N,
      Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
      (∀ e, (∀ η : Pos, ‖η‖ ≤ 1 → arr_Window.Bounded N
          ((Z (M e 0)).1+scRf N • η,(Z (M e 0)).2)) ∧
        W.Hit F.E L.I.a y v (Z (M e 0)) ∧ spd F L false Z (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
        hatRowOK F L K₀ Zh (M e 0) (M e 1) ∧
        Fine F L false Z Y κ z (Icc L.I.b L.T') (M e 0) (M e 1)) →
      (k:ℝ) ≤ Λ*(1+(N:ℝ)^2*scTau N*z^2*V)

theorem hat_tests_tube_match_round {N : ℕ} {F : Pred} {L : Restart N} {χ : ℝ → ℝ}
    {Zh : Config N} {ξ : Fin N → Pos} {D D' : Finset (Fin N)}
    {K₀ κ Λ A z z' y y' u u' : ℝ}
    (h : hatTubeFineAt F L χ Zh ξ D' K₀ κ Λ (A*arr_tube_vol N y' u') z' y' u')
    (hD : D' ⊆ D) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hz : 0 ≤ z) (hzz : z ≤ z') (hzz' : z' ≤ 2*z)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hY : y ≤ y') (hY' : y' ≤ 2*y)
    (hU : 0 ≤ u') (hU' : u' ≤ 2*u) (hc : y ≤ scTau N → y' ≤ scTau N)
    (huu : u ≤ u' ∨ 1 ≤ u') :
    hatTubeFineAt F L χ Zh ξ D K₀ κ (Λ*(1+256*A)) (arr_tube_vol N y u) z y u := by
  intro W hW v hv k M hM havoid hgood
  have hsub : v ≤ u' ∨ 1 ≤ u' := by
    rcases huu with h'|h'
    · exact hv.imp (fun hv => hv.trans h') (fun hv => hv.trans h')
    · exact Or.inr h'
  have H := h W hW v hsub k M hM (fun e j h' => havoid e j (hD h')) (by
    intro e
    obtain ⟨hbound, ⟨t,ht,hd,hv'⟩,hspd,hrow,hne,hfast,s,hs,hfine⟩ := hgood e
    exact ⟨hbound,⟨t,ht,hd.trans hY,hv'⟩,hspd,hrow,hne,hfast,s,hs,
      hfine.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩)
  have hV := arr_tube_vol_double hy hu hY hY' hU hU' hc
  have hV₀ := arr_tube_vol_nonneg (N := N) hy u
  have hV₁ := arr_tube_vol_nonneg (N := N) (hy.trans hY) u'
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine H.trans ?_
  calc
    _ ≤ Λ*(1+(N:ℝ)^2*scTau N*(2*z)^2*(A*(64*arr_tube_vol N y u))) := by
      gcongr
      exact hz.trans hzz
    _ ≤ Λ*(1+256*A)*(1+(N:ℝ)^2*scTau N*z^2*arr_tube_vol N y u) := by
      have he : Λ*(1+(N:ℝ)^2*scTau N*(2*z)^2*(A*(64*arr_tube_vol N y u))) =
          Λ + Λ*(256*A)*((N:ℝ)^2*scTau N*z^2*arr_tube_vol N y u) := by ring
      rw [he]
      have H₁ : 0 ≤ Λ*(256*A) := by positivity
      have H₂ : 0 ≤ Λ*((N:ℝ)^2*scTau N*z^2*arr_tube_vol N y u) := by positivity
      linarith only [H₁,H₂]

end ChaosF.Proofs
