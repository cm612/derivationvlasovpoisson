module
public import ChaosF.Section7.Proofs.SignedTupleImpulsePenalty

@[expose] public section
namespace ChaosF.S7

/-- Charge the same four costs in each tree placement, then aggregate.
The physical source list excludes only the receiver itself; trimming
and colour selection act on the weights, not on the physical impulse. -/
theorem signed_placement_impulse_glue {N m : ℕ}
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (X : Fin N → Fin N → Phase) (mean clippedMean farBias : Fin N → Phase)
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hErr : ∀ i : Fin N, (N:ℝ)*‖clippedMean i-mean i‖+
      (m:ℝ)*‖mean i‖+‖farBias i‖ ≤ e) :
    open Classical in
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj p (X (t 0) j)-clippedMean (t 0))
    let R := fun t => ∑ j∈(T t).erase (t 0), min p ‖X (t 0) j‖
    let G := fun t => ∑ j∈Finset.univ \ T t, if p < ‖X (t 0) j‖ then p else 0
    let J := fun i => rproj p ((∑ j∈Finset.univ.erase i, (X i j-mean i))+farBias i)
    (∑ t∈E, w t*‖J (t 0)‖) ≤
        (∑ t∈E, w t*‖Y t‖)+e*(∑ t∈E, w t)+(∑ t∈E, w t*R t)+(∑ t∈E, w t*G t) ∧
      (∑ t∈E, w t*‖J (t 0)‖^2) ≤
        ((∑ t∈E, w t*signedHuber p ‖(2:ℝ) • Y t‖)+4*e^2*(∑ t∈E, w t))/2+
          (2*p)*(∑ t∈E, w t*R t)+p*(∑ t∈E, w t*G t) := by
  classical
  dsimp only
  let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
  let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj p (X (t 0) j)-clippedMean (t 0))
  let R := fun t => ∑ j∈(T t).erase (t 0), min p ‖X (t 0) j‖
  let G := fun t => ∑ j∈Finset.univ \ T t, if p < ‖X (t 0) j‖ then p else 0
  let J := fun i => rproj p ((∑ j∈Finset.univ.erase i, (X i j-mean i))+farBias i)
  change (∑ t∈E, w t*‖J (t 0)‖) ≤
        (∑ t∈E, w t*‖Y t‖)+e*(∑ t∈E, w t)+(∑ t∈E, w t*R t)+(∑ t∈E, w t*G t) ∧
      (∑ t∈E, w t*‖J (t 0)‖^2) ≤
        ((∑ t∈E, w t*signedHuber p ‖(2:ℝ) • Y t‖)+4*e^2*(∑ t∈E, w t))/2+
          (2*p)*(∑ t∈E, w t*R t)+p*(∑ t∈E, w t*G t)
  have hOne (t) (ht : t∈E) : ‖J (t 0)‖ ≤ ‖Y t‖+e+R t+G t ∧
      ‖J (t 0)‖^2 ≤ (signedHuber p ‖(2:ℝ) • Y t‖+4*e^2)/2+(2*p)*R t+p*G t := by
    let S := Finset.univ.erase (t 0)
    let I := Finset.univ \ T t
    let K := (T t).erase (t 0)
    have hroot : t 0∈T t := Finset.mem_image_of_mem t (Finset.mem_univ _)
    have hDis : Disjoint I K := Finset.disjoint_left.mpr (fun j hj hk =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_of_mem_erase hk))
    have hS : I∪K=S := by
      ext j
      change j∈(Finset.univ \ T t)∪(T t).erase (t 0) ↔ j∈Finset.univ.erase (t 0)
      simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_univ,true_and,and_true]
      constructor
      · rintro (hi|⟨hn,_⟩)
        · rintro rfl; exact hi hroot
        · exact hn
      · intro hj
        by_cases hm : j∈T t
        · exact Or.inr ⟨hj,hm⟩
        · exact Or.inl hm
    have hI : (I.card:ℝ)≤N := by
      exact_mod_cast ((Finset.card_le_univ I).trans_eq (Fintype.card_fin _))
    have hK : (K.card:ℝ)=m := by
      have he' : (T t).card=m+1 := by
        unfold T
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp ht).2,Finset.card_univ,Fintype.card_fin]
      simp only [K,Finset.card_erase_of_mem hroot,he',Nat.add_sub_cancel]
    let err := farBias (t 0)+(I.card:ℝ) • (clippedMean (t 0)-mean (t 0))-(K.card:ℝ) • mean (t 0)
    have hE : ‖err‖ ≤ e := by
      have h := signed_tuple_impulse_error I K (mean (t 0)) (clippedMean (t 0)) (farBias (t 0))
      unfold err
      rw [hK] at h ⊢
      linarith [hErr (t 0),mul_le_mul_of_nonneg_right hI (norm_nonneg (clippedMean (t 0)-mean (t 0)))]
    have hE₂ : ‖err‖^2 ≤ e^2 := by nlinarith [norm_nonneg err]
    obtain ⟨hl,hs⟩ := signed_tuple_impulse_penalty S I K hDis hS (X (t 0))
      (mean (t 0)) (clippedMean (t 0)) (farBias (t 0)) p hp
    change ‖J (t 0)‖ ≤ ‖Y t‖+‖err‖+R t+G t at hl
    change ‖J (t 0)‖^2 ≤ (signedHuber p ‖(2:ℝ) • Y t‖+4*‖err‖^2)/2+(2*p)*R t+p*G t at hs
    exact ⟨by linarith,by linarith⟩
  constructor
  · refine (Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hOne t ht).1 (hw t))).trans_eq ?_
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [←Finset.sum_mul,←Finset.mul_sum]
    ring
  · refine (Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hOne t ht).2 (hw t))).trans_eq ?_
    simp only [mul_add,add_div,mul_div_assoc,Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
    ring_nf
    simp only [mul_comm (w _) (e^2),mul_comm (w _) p]
    ring

end ChaosF.S7
