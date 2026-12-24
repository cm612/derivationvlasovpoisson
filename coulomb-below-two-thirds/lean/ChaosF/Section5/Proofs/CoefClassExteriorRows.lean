module
public import ChaosF.Section5.Proofs.CoefClassPair

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Exterior row bounds for an arbitrary receiving map. The class
J was prescribed before testing, and the same terminal event
works for either impulse orientation. -/
theorem coef_class_ext_rows {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hε : 0 < E.ε N) (hpad : I.h < pad)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (J : Finset (Fin N)) (w : Config N) (Λ : ℝ)
    (hExt : ExteriorImpulseBounds Λ (scH N) (scd N) I.b I.a
      (fun u i=>outRow (outForce χ E.ζ (E.ε N) (scd N)) E.f u (fun k=>E.φ u I.b (w k)) J i)) :
    ∃ D : Finset (Fin N),(D.card:ℝ) ≤ Λ*likelihoodScale N ∧
      (∀ i∉D,‖∑ j∈J.erase i,M (w i) (coefExterior χ I E back (w i) (w j))‖ ≤ 2*max 1 CM*Λ*eStar N) ∧
      ∑ i∈Dᶜ,‖∑ j∈J.erase i,M (w i) (coefExterior χ I E back (w i) (w j))‖^2 ≤ (2*max 1 CM)^2*Λ*scH N := by
  obtain ⟨s,hs,_,hss,D,hD,hsD⟩ := hExt
  let K := outForce χ E.ζ (E.ε N) I.d
  let Y := fun u i=>outRow K E.f u (fun k=>E.φ u I.b (w k)) J i
  let F := fun i j u=>charge N • K ((E.φ u I.b (w i)).1-(E.φ u I.b (w j)).1)-
      ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b (w i)).1
  have hK0 := pointwise_core_cont hE.cut hε
  have hK : Continuous K := hK0.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0)
  have hsub : Icc I.a I.b⊆Icc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  have hF (i j : Fin N) : ContinuousOn (F i j) (Icc I.a I.b) :=
    (coef_class_cont hE I ht hh hpad K hK (w i) (w j)).mono hsub
  have hY (i : Fin N) : ContinuousOn (fun u=>Y u i) (Icc I.a I.b) :=
    continuousOn_finsetSum _ fun j _=>hF i j
  have hIcc : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by
    cases back <;> simp [Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hrow (i : Fin N) : (∑ j∈J.erase i,M (w i) (coefExterior χ I E back (w i) (w j)))=
      M (w i) (impulseVec I.h (I.from' back) (I.to' back) (fun u=>Y u i)) := by
    let L := IsLinearMap.mk' (M (w i)) (hM.linear (w i))
    calc
      _ = L (∑ j∈J.erase i,coefExterior χ I E back (w i) (w j)) := (map_sum L _ _).symm
      _ = _ := by
        change M (w i) (∑ j∈J.erase i,impulseVec I.h (I.from' back) (I.to' back) (F i j))=_
        rw [←pointwise_impulse_sum _ _ _ _ _ (fun j _=>hIcc.symm ▸ hF i j)]
        rfl
  have hpos (i : Fin N) : 0 ≤ s i := (norm_nonneg _).trans (hs i I.a (by rw [Set.uIcc_comm I.b I.a,Set.uIcc_of_le ht.order]; exact ⟨le_rfl,ht.order⟩))
  have hs' (i : Fin N) : ‖impulseVec I.h I.b I.a (fun u=>Y u i)‖ ≤ s i := by
    unfold Y K
    rw [hI.1,hI.2]
    exact hs i I.a (by rw [Set.uIcc_comm I.b I.a,Set.uIcc_of_le ht.order]; exact ⟨le_rfl,ht.order⟩)
  have hnorm (i : Fin N) : ‖∑ j∈J.erase i,M (w i) (coefExterior χ I E back (w i) (w j))‖ ≤ 2*max 1 CM*s i := by
    rw [hrow i]
    have hbound : ‖impulseVec I.h (I.from' back) (I.to' back) (fun u=>Y u i)‖ ≤ 2*s i := by
      cases back
      · exact (coef_impulse_reverse I.a I.b I.h ht.order hh ht.length _ (hY i)).trans (mul_le_mul_of_nonneg_left (hs' i) (by norm_num))
      · exact (hs' i).trans (by linarith [hpos i])
    have he := (hM.bound (w i) (impulseVec I.h (I.from' back) (I.to' back) (fun u=>Y u i))).trans (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg (impulseVec I.h (I.from' back) (I.to' back) (fun u=>Y u i))))
    exact he.trans ((mul_le_mul_of_nonneg_left hbound (zero_le_one.trans (le_max_left _ _))).trans_eq (by ring))
  refine ⟨D,hD,?_,?_⟩
  · intro i hi
    exact (hnorm i).trans ((mul_le_mul_of_nonneg_left (hsD i hi) (by positivity : 0 ≤ 2*max 1 CM)).trans_eq (by unfold eStar a0; ring))
  · calc
      _ ≤ ∑ i∈Dᶜ,(2*max 1 CM*s i)^2 := sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2)
      _ = (2*max 1 CM)^2*(∑ i∈Dᶜ,s i^2) := by simp_rw [mul_pow,←mul_sum]
      _ ≤ (2*max 1 CM)^2*(∑ i,s i^2) := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hss (sq_nonneg _)).trans_eq (by ring)

end ChaosF.Proofs
