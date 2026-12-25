module

public import ChaosF.Section7.Proofs.ArrTubeRound
public import ChaosF.Section5.Proofs.LightGrid

/-! # Rounding sparse witness tests in the three dyadic parameters -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

noncomputable def arr_sparse_cost {N : ℕ} (L : Restart N) (z y u : ℝ) : ℝ :=
  1+N*L.I.h^3*(N*scTau N*z^2)*(N*scTau N*y^2*min 1 (u^4))

theorem arr_sparse_cost_nonneg {N : ℕ} (L : Restart N) (hh : 0 ≤ L.I.h) (z y u : ℝ) :
    0 ≤ arr_sparse_cost L z y u := by
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold arr_sparse_cost
  positivity

def arr_SparseAt {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (D : Finset (Fin N)) (κ K z y u : ℝ) : Prop :=
  ∀ x ∈ lightGrid N, ∀ t : ℕ, ∀ M : Fin t → Fin 3 → Fin N,
    Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
    (∀ e, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
      ‖(Z (M e 2)).1-x‖ ≤ 2*logScale N^3*L.I.h ∧
      (∃ r ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).1‖ ≤ y ∧
        ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).2‖ ≤ u) ∧
      spd F L b Z (M e 0) (M e 1) ≤ 4*logScale N^2) →
    (t:ℝ) ≤ K*arr_sparse_cost L z y u

theorem arr_sparse_round {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {Z : Config N}
    {D D' : Finset (Fin N)} {κ K A z z' y y' u u' : ℝ}
    (h : arr_SparseAt F L b Z D' κ K z' y' u')
    (hd : D' ⊆ D) (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hKA : 256*K ≤ A) (hh : 0 ≤ L.I.h)
    (hz : 0 ≤ z) (hzz : z ≤ z') (hzz' : z' ≤ 2*z)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hY : y ≤ y') (hY' : y' ≤ 2*y)
    (hU : u ≤ u') (hU' : u' ≤ 2*u) (ht : y' ≤ scTau N) :
    arr_SparseAt F L b Z D κ A z y u := by
  intro x hx t M hi hn hm
  refine (h x hx t M hi (fun e j he => hn e j (hd he)) ?_).trans ?_
  · intro e
    obtain ⟨⟨hne,hs,r,hr,hrz⟩,hb,⟨v,hv,hx,hv'⟩,hs'⟩ := hm e
    exact ⟨⟨hne,hs,r,hr,hrz.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩,
      hb,⟨v,hv,hx.trans hY,hv'.trans hU⟩,hs'⟩
  have hv := arr_tube_vol_double hy hu hY hY' (hu.trans hU) hU' (fun _ => ht)
  unfold arr_tube_vol at hv
  rw [ite_eq_left ht,ite_eq_left (hY.trans ht)] at hv
  have hτ := hy.trans (hY.trans ht)
  have hz' := hz.trans hzz
  have hcost : arr_sparse_cost L z' y' u' ≤ 256*arr_sparse_cost L z y u := by
    unfold arr_sparse_cost
    rw [show N*scTau N*y'^2*min 1 (u'^4) = (N:ℝ)*(scTau N*y'^2*min 1 (u'^4)) by ring]
    calc
      _ ≤ 1+N*L.I.h^3*(N*scTau N*(2*z)^2)*(N*(64*(scTau N*y^2*min 1 (u^4)))) := by
        gcongr
      _ ≤ _ := by linarith only
  exact (mul_le_mul_of_nonneg_left hcost hK).trans
    ((by ring : K*(256*arr_sparse_cost L z y u) = 256*K*arr_sparse_cost L z y u).le.trans
      (mul_le_mul_of_nonneg_right hKA (arr_sparse_cost_nonneg L hh z y u)))

end ChaosF.Proofs
