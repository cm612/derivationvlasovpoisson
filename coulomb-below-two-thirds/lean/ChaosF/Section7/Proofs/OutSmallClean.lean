module

public import ChaosF.Section7.Proofs.OutSmallBallDet
public import ChaosF.Section7.Proofs.OutSmallBallBatch
public import ChaosF.Section7.Proofs.OutGapCover
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section7.Proofs.OutFarRef

/-! # Restriction to a common set for the four small-pair tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S7 Classical

def out_SmallDegrees {N : ℕ} (E : Env) (I : Step N) (b : Bool) (Λ : ℝ)
    (S : Finset (Fin N)) (Z : Config N) : Prop :=
  ∀ i ∈ S, ∀ y ∈ Icc I.d I.h, ∀ u : ℝ, y / I.h ≤ u →
    (((S.erase i).filter fun k => I.pr E b (Z i) (Z k) ≤ y ∧
        ‖(Z i).2 - (Z k).2‖ ≤ u).card : ℝ) ≤ Λ * (1 + N * I.h * y ^ 2 * u ^ 4)

theorem out_small_degrees_mono {N : ℕ} {E : Env} {I : Step N} {b : Bool} {Λ Λ' : ℝ}
    {S S' : Finset (Fin N)} {Z : Config N} (hh : 0≤I.h)
    (hsub : S' ⊆ S) (hle : Λ ≤ Λ') (h : out_SmallDegrees E I b Λ S Z) :
    out_SmallDegrees E I b Λ' S' Z := by
  intro i hi y hy u hu
  refine le_trans ?_ ((h i (hsub hi) y hy u hu).trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset_erase _ hsub)))
theorem out_small_clean {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env) (b : Bool)
    (hs : I.Scales) (hd : I.d=scd1 N) (Z : Config N) (S : Finset (Fin N))
    (Λ : ℝ) (hΛ : 1≤Λ) (hvel : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2)
    (hdeg : out_SmallDegrees E I b Λ S Z)
    (hmatch : ∀ x : Pos, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, (∀ j, M e j ∈ S) ∧ Small E I b (Z (M e 0)) (Z (M e 1)) ∧
        ‖(Z (M e 0)).1-x‖ ≤ logScale N^3*I.h) → (k:ℝ) ≤ Λ)
    (U : Set (Fin 2 → Phase)) (V : Set (Fin 3 → Phase))
    (hU : ∀ w : Fin 2 → Phase, Small E I b (w 0) (w 1) →
      I.pu E b (w 0) (w 1) < 2*Uof E I b (w 0) (w 1) → w ∈ U)
    (hV : ∀ w : Fin 3 → Phase, (∀ j, ‖(w j).2‖ ≤ logScale N^2) → Small E I b (w 0) (w 1) →
      ∀ y ∈ Icc I.d (2*scDprime N), I.pr E b (w 0) (w 2) ≤ y →
        max (y/I.h) ‖(w 0).2-(w 2).2‖ < Uof E I b (w 0) (w 1)*I.d/y → w ∈ V)
    (hu : ∀ M : Fin 2 → Fin N, Function.Injective M → Z ∘ M ∈ U → ∃ j, M j ∉ S)
    (hv : ∀ M : Fin 3 → Fin N, Function.Injective M → Z ∘ M ∈ V → ∃ j, M j ∉ S) :
    SmallTests E I b (100*Λ^2*logScale N^8) S Z := by
  have hl := st_logScale_one hN
  have hle : Λ ≤ 100*Λ^2*logScale N^8 :=
    (by nlinarith : Λ ≤ 100*Λ^2).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hh := (miss_step_scales I hN hs).1
  refine ⟨out_small_ball_det hN I E b Z S Λ hΛ hs hd hvel hdeg hmatch,?_,?_,
    out_small_degrees_mono hh.le (Finset.Subset.refl _) hle hdeg⟩
  · intro i hi j hj hij hsmall
    by_contra! h
    let M : Fin 2 → Fin N := ![i,j]
    have hm : Function.Injective M := by
      intro s t hst
      fin_cases s <;> fin_cases t <;> first
        | rfl
        | (exfalso; apply hij; simpa [M] using hst)
        | (exfalso; apply hij; simpa [M] using hst.symm)
    obtain ⟨l,hl'⟩ := hu M hm (hU (Z ∘ M) hsmall h)
    fin_cases l
    · exact hl' hi
    · exact hl' hj
  · intro i hi j hj hij hsmall k hk hki hkj y hy hpr
    by_contra! h
    let M : Fin 3 → Fin N := ![i,j,k]
    have hm : Function.Injective M := by
      intro s t hst
      fin_cases s <;> fin_cases t <;> first
        | rfl
        | (exfalso; apply hij; simpa [M] using hst)
        | (exfalso; apply hki; simpa [M] using hst)
        | (exfalso; apply hkj; simpa [M] using hst)
        | (exfalso; apply hij; simpa [M] using hst.symm)
        | (exfalso; apply hki; simpa [M] using hst.symm)
        | (exfalso; apply hkj; simpa [M] using hst.symm)
    have hmem (l) : M l ∈ S := by
      fin_cases l
      · exact hi
      · exact hj
      · exact hk
    obtain ⟨l,hl'⟩ := hv M hm (hV (Z ∘ M) (fun l => hvel _ (hmem l)) hsmall y hy hpr h)
    exact hl' (hmem l)

end ChaosF.Proofs
