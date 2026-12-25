module
public import ChaosF.Section7.Proofs.SignedColourPlacementFibre
public import ChaosF.Section7.Proofs.SignedSimultaneousTubeTrimming

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- A full retained tube bound transfers to every colour-restricted fibre.
The weights of all receivers outside that colour, and inside the prescribed
cut, must vanish. No source mark in the complementary fibre is fixed. -/
theorem signed_cut_colour_tube_le {F : Pred} {N : ℕ} (L : Restart N)
    (Z Z' : Config N) (p : Fin N → Prop) (hAgree : ∀ i, p i → Z' i = Z i)
    (exc : Finset (Fin N)) (π π' : Fin N → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hπ' : ∀ i, π' i ≤ π i)
    (hzero : ∀ i, ¬ (p i ∧ i ∉ exc) → π' i = 0)
    (z : Phase) (y u : ℝ) :
    open Classical in
    let hits := fun Z₀ : Config N => Finset.univ.filter (fun i =>
      ∃ t∈Icc L.I.a (L.I.a+L.I.h),
        ‖(F.E.φ t L.I.a (Z₀ i)).1-(F.E.φ t L.I.a z).1‖≤y ∧
        ‖(F.E.φ t L.I.a (Z₀ i)).2-(F.E.φ t L.I.a z).2‖≤u)
    (∑ i∈hits Z', π' i) ≤ (∑ i∈hits Z \ exc, π i) := by
  classical
  dsimp only
  let hit := fun (Z₀ : Config N) => Finset.univ.filter (fun i =>
      ∃ t∈Icc L.I.a (L.I.a+L.I.h),
        ‖(F.E.φ t L.I.a (Z₀ i)).1-(F.E.φ t L.I.a z).1‖≤y ∧
        ‖(F.E.φ t L.I.a (Z₀ i)).2-(F.E.φ t L.I.a z).2‖≤u)
  change (∑ i∈hit Z', π' i) ≤ _
  let keep := (hit Z').filter (fun i => p i ∧ i∉exc)
  calc
    (∑ i∈hit Z', π' i) = ∑ i∈keep, π' i := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hnot =>
        hzero i (fun h => hnot (Finset.mem_filter.mpr ⟨hi,h⟩)))
    _ ≤ ∑ i∈keep, π i := Finset.sum_le_sum (fun i _ => hπ' i)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hπ i)
      intro i hi
      obtain ⟨hi',hp,hexc⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,hexc⟩
      change i ∈ hit Z
      simp only [hit,Finset.mem_filter,Finset.mem_univ,true_and] at hi' ⊢
      simpa only [hAgree i hp] using hi'

/-- In applying the geometric test at triple the shell radius and speed,
the discretization then doubles both again. This costs at most (6^6)
in the weighted near-impulse incidence. -/
theorem signed_triple_tube_factor (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (2*(3*r))^2*(2*(3*u))*min 1 ((2*(3*u))^3) ≤
      46656*(r^2*u*min 1 (u^3)) := by
  have hm : min 1 ((2*(3*u))^3) ≤ 216*min 1 (u^3) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤216)]
    apply le_min
    · exact (min_le_left _ _).trans (by norm_num)
    · exact (min_le_right _ _).trans_eq (by ring)
  calc
    _ ≤ (2*(3*r))^2*(2*(3*u))*(216*min 1 (u^3)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end ChaosF.S7
