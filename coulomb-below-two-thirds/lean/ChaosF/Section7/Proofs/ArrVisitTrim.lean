module

public import ChaosF.Section7.Proofs.ArrVisitTail
public import ChaosF.Section7.Proofs.TupleTrim

/-! # Deterministic trimming of the fine-visit graph -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem arr_visit_uncurry_injective {α : Type*} {k : ℕ}
    (M : Fin k → Fin 2 → α)
    (hc : ∀ e, M e 0 ≠ M e 1)
    (hd : ∀ e e', e ≠ e' → ∀ i j, M e i ≠ M e' j) :
    Function.Injective (Function.uncurry M) := by
  rintro ⟨e,i⟩ ⟨e',j⟩ heq
  have he : e = e' := by
    by_contra hn
    exact hd e e' hn i j heq
  subst e'
  have hi : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hc e heq).elim
    · exact (hc e heq.symm).elim
    · rfl
  subst j
  rfl

theorem arr_visit_trim {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ z U : ℝ) (k : ℕ) (hk : Z ∉ arr_visit_bad F L back κ z U k)
    (S : Finset (Fin N)) :
    let A := (S ×ˢ S).filter fun e =>
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
        spd F L back Z e.1 e.2 ≤ 2*U
    (∃ O : Finset (Fin N), O.card ≤ 2*k ∧ ∀ e ∈ A, e.1 ∈ O ∨ e.2 ∈ O) ∧
      ∀ D : ℕ, (∀ i, (A.filter fun e => e.1=i ∨ e.2=i).card ≤ D) → A.card ≤ 2*k*D := by
  intro A
  let v := fun e : Fin N × Fin N => ![e.1,e.2]
  have hv : Function.Injective v := by
    intro e e' h
    exact Prod.ext (congrFun h (0:Fin 2)) (congrFun h (1:Fin 2))
  let T := A.image v
  have hcard (E : Finset (Fin 2 → Fin N)) (hE : E ⊆ T)
      (hd : ∀ f ∈ E, ∀ g ∈ E, f ≠ g → ∀ i j, f i ≠ g j) : E.card ≤ k := by
    by_contra! hlt
    let φ : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
    let M := fun e : Fin k => (φ (Fin.castLE hlt.le e)).val
    have hM (e : Fin k) : M e ∈ E := (φ (Fin.castLE hlt.le e)).property
    have hi : Function.Injective M := fun _ _ h =>
      Fin.castLE_injective _ (φ.injective (Subtype.ext h))
    have hm (e : Fin k) :
        Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
          spd F L back Z (M e 0) (M e 1) ≤ 2*U := by
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp (hE (hM e))
      rw [← he]
      have hw' := Finset.mem_filter.mp hw
      exact hw'.2
    exact hk ⟨M,arr_visit_uncurry_injective M (fun e => (hm e).1.1)
      (fun e e' hne i j => hd _ (hM e) _ (hM e') (fun he => hne (hi he)) i j),hm⟩
  obtain ⟨⟨O,hO,hcover⟩,hdeg⟩ := tuple_trim_proof 2 k T (by norm_num) hcard
  refine ⟨⟨O,hO,?_⟩,?_⟩
  · intro e he
    obtain ⟨i,hi⟩ := hcover (v e) (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro D hdegA
    have hfilter (i : Fin N) : (T.filter fun τ => ∃ j, τ j = i) =
        (A.filter fun e => e.1=i ∨ e.2=i).image v := by
      ext τ
      constructor
      · rintro ht
        obtain ⟨ht, j,hj⟩ := Finset.mem_filter.mp ht
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
        refine Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,rfl⟩
        fin_cases j
        · exact Or.inl hj
        · exact Or.inr hj
      · rintro ht
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨he,he'⟩ := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,?_⟩
        rcases he' with h₁ | h₂
        · exact ⟨0,h₁⟩
        · exact ⟨1,h₂⟩
    have hdegT (i : Fin N) : (T.filter fun τ => ∃ j, τ j=i).card ≤ D := by
      rw [hfilter, Finset.card_image_of_injective _ hv]
      exact hdegA i
    have ht := hdeg D (fun i => by
      refine le_trans (Finset.card_le_card ?_) (hdegT i)
      intro τ hτ
      simpa only [Finset.mem_filter] using hτ)
    rwa [show T.card = A.card from Finset.card_image_of_injective _ hv] at ht

end ChaosF.Proofs
