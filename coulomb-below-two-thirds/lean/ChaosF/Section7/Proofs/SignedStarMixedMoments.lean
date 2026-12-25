module
public import ChaosF.Section7.Proofs.SignedStarRepeatedLast

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- The three repeated leaf choices in a four-label star, for any distinct
impulse receiver. Swapping the two endpoints covers a central source. -/
theorem signed_star_mixed_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hH : Measurable (Function.uncurry H))
    (hX : Measurable (Function.uncurry X)) (hSym : ∀ x y, X x y=X y x)
    (j h v u : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ y,J x y ∂μ ≤ j) (hH₁ : ∀ x, ∫⁻ y,H x y ∂μ ≤ h)
    (hJV : ∀ x y, ∫⁻ z,J x z*X y z ∂μ ≤ v)
    (hHU : ∀ x y, ∫⁻ z,H x z*X y z ∂μ ≤ u)
    (r s : Fin 4) (hrs : r≠s) :
    (∫⁻ z : Fin 4 → α, J (z 0) (z 1)*H (z 0) (z 2)*H (z 0) (z 3)*X (z r) (z s)
        ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ max (h*h*v) (j*h*u) := by
  classical
  let ν := Measure.pi fun _ : Fin 4 => μ
  let f := fun r s (z : Fin 4 → α) => J (z 0) (z 1)*H (z 0) (z 2)*H (z 0) (z 3)*X (z r) (z s)
  have hm (G : α → α → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) (i k : Fin 4) :
      Measurable (fun z : Fin 4 → α => G (z i) (z k)) := by
    change Measurable (Function.uncurry G ∘ fun z : Fin 4 → α => (z i,z k))
    exact hG.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hf (r s) : Measurable (f r s) :=
    (((hm J hJ 0 1).mul (hm H hH 0 2)).mul (hm H hH 0 3)).mul (hm X hX r s)
  have hperm (e : Fin 4 ≃ Fin 4) (r s) :
      (∫⁻ z, f r s z ∂ν) = ∫⁻ z, f r s (z ∘ e) ∂ν := by
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => α) e.symm
    have hE : MeasurePreserving E ν ν := measurePreserving_piCongrLeft (fun _ : Fin 4 => μ) e.symm
    rw [←hE.lintegral_comp (hf r s)]
    apply lintegral_congr
    intro z
    congr 1
    funext i
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin 4 => α) e.symm z (e i)
    simpa [E] using he
  have hCast (k : Fin 4) (hk : k≠3) : ∃ i : Fin 3, k=i.castSucc := by
    refine ⟨⟨k.val,by
      have hkl : k.val<4 := k.isLt
      by_contra hc
      exact hk (Fin.ext (by omega))⟩,Fin.ext rfl⟩
  have hLeaf (r s : Fin 4) (hr : r≠s) (hs : s≠0) :
      (∫⁻ z, f r s z ∂ν) ≤ max (h*h*v) (j*h*u) := by
    fin_cases s
    · exact (hs rfl).elim
    · let e := Equiv.swap (1:Fin 4) 3
      have he0 : e 0=0 := by decide
      have he1 : e 1=3 := by decide
      have he2 : e 2=2 := by decide
      have he3 : e 3=1 := by decide
      have hr' : e r≠3 := fun he => hr (e.injective (he.trans he1.symm))
      obtain ⟨i,hi⟩ := hCast (e r) hr'
      rw [hperm e]
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans
        ((signed_star_repeated_last_moment μ H H J X hH hH hJ hX h h v hH₁ hH₁ hJV i).trans (le_max_left _ _))
      simp only [f,Function.comp_apply,he0,he1,he2,he3,hi]
      ac_rfl
    · let e := Equiv.swap (2:Fin 4) 3
      have he0 : e 0=0 := by decide
      have he1 : e 1=1 := by decide
      have he2 : e 2=3 := by decide
      have he3 : e 3=2 := by decide
      have hr' : e r≠3 := fun he => hr (e.injective (he.trans he2.symm))
      obtain ⟨i,hi⟩ := hCast (e r) hr'
      rw [hperm e]
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans
        ((signed_star_repeated_last_moment μ J H H X hJ hH hH hX j h u hJ₁ hH₁ hHU i).trans (le_max_right _ _))
      simp only [f,Function.comp_apply,he0,he1,he2,he3,hi]
      ac_rfl
    · obtain ⟨i,hi⟩ := hCast r hr
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans
        ((signed_star_repeated_last_moment μ J H H X hJ hH hH hX j h u hJ₁ hH₁ hHU i).trans (le_max_right _ _))
      simp only [f,hi,mul_assoc]
      rfl
  change (∫⁻ z, f r s z ∂ν) ≤ _
  by_cases hs : s=0
  · subst s
    exact (le_of_eq (lintegral_congr (fun z => by unfold f; rw [hSym (z r) (z 0)]))).trans
      (hLeaf 0 r hrs.symm hrs)
  · exact hLeaf r s hrs hs

end ChaosF.S7
