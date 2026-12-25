module

public import ChaosF.Section7.Proofs.PthShortGeometry
public import ChaosF.Section7.Proofs.PthOmitCover
public import ChaosF.Section7.Proofs.PthLargeBoth

/-! # The fine-visit cost of pairs with an endpoint close to an omitted centre -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

private lemma pth_short_reverse {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    pth_total S (fun i j => Q j i) f = pth_total S Q f := by
  have he (R : Fin N → Fin N → Prop) :
      pth_total S R f = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i ∧ R i j then f i j else 0 := by
    unfold pth_total
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]
  rw [he, he, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij, hf j i]

theorem pth_short_drop_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ z : ℝ) (b : Bool)
    (C : Finset Pos) (D : ℝ) (hz : 0 < z)
    (hm : ∀ i ∈ S, ∀ a, ‖(Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N ^ 3 * L.I.h / 2)
    (hv : ∀ u : Pos, pth_total S (fun i _ => ‖(Z (L.I.from' b) i).1 - u‖ ≤ logScale N ^ 3 * L.I.h)
      (Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')) ≤ D) :
    pth_total S (pth_short_drop L Z C) (Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')) ≤
      2 * (C.card : ℝ) * D := by
  let f := Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')
  let Q := fun i (_j : Fin N) => pth_short_close L Z C i
  let P := fun u i (_j : Fin N) => ‖(Z (L.I.from' b) i).1 - u‖ ≤ logScale N ^ 3 * L.I.h
  have hf (i j : Fin N) : 0 ≤ f i j := by
    dsimp only [f, Uw]
    split
    · exact div_nonneg (by unfold charge; positivity) hz.le
    · exact le_rfl
  have hcover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j → ∃ u ∈ C, P u i j := by
    intro i hi j _ _ hq
    obtain ⟨a, u, huc, hnear⟩ := hq
    refine ⟨u, huc, ?_⟩
    have htri := norm_sub_le ((Z (L.I.from' b) i).1 - (Z (L.I.from' a) i).1)
      (u - (Z (L.I.from' a) i).1)
    rw [sub_sub_sub_cancel_right] at htri
    have hmove := hm i hi a
    rw [norm_sub_rev ((Z (L.I.from' a) i).1) ((Z (L.I.from' b) i).1)] at hmove
    rw [norm_sub_rev ((Z (L.I.from' a) i).1) u] at hnear
    exact htri.trans (by linarith)
  have hc : pth_total S Q f ≤ (C.card : ℝ) * D := calc
    _ ≤ ∑ u ∈ C, pth_total S (P u) f := pth_omit_cover S Q f C P hcover hf
    _ ≤ ∑ _u ∈ C, D := Finset.sum_le_sum fun u _ => hv u
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  refine (pth_total_union S Q (fun i j => Q j i) f (fun i _ j _ _ _ => hf i j)).trans ?_
  rw [pth_short_reverse S Q f (pth_large_uw_symm F L Z U κ z b (Icc L.I.b L.T'))]
  linarith

end ChaosF.Proofs
