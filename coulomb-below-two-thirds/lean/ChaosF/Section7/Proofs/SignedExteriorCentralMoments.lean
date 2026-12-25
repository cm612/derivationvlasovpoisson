module
public import ChaosF.Section7.Proofs.SignedExteriorFarLeafMoment
public import ChaosF.Section7.Proofs.SignedPiPermuteLeaf

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1800000 in
/-- With the impulse at the central label, repeatedly peel the unmarked
visit leaves until the second marked endpoint is a leaf of the residual tree. -/
theorem signed_exterior_central_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H B X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hB : Measurable (Function.uncurry B))
    (hH : Measurable (Function.uncurry H)) (hX : Measurable (Function.uncurry X))
    (hSym : ∀ x y,X x y=X y x) (j h b v u w : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ z,J x z ∂μ ≤ j) (hH₁ : ∀ x, ∫⁻ z,H x z ∂μ ≤ h)
    (hB₁ : ∀ x, ∫⁻ z,B x z ∂μ ≤ b)
    (hJV : ∀ x y, ∫⁻ z,J x z*X y z ∂μ ≤ v)
    (hHU : ∀ x y, ∫⁻ z,H x z*X y z ∂μ ≤ u)
    (hBW : ∀ x y, ∫⁻ z,B x z*X y z ∂μ ≤ w)
    (a : Bool) (s : Fin 5) (hs : s≠0) :
    (∫⁻ z : Fin 5 → α,
      J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*B (z (if a then 1 else 0)) (z 2)*X (z 0) (z s)
        ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ max (j*b*h*v) (max (j*j*b*u) (j*j*h*w)) := by
  let ν (n : ℕ) := Measure.pi fun _ : Fin n => μ
  let a₀ : Fin 4 := if a then 1 else 0
  let f := fun s (z : Fin 5 → α) =>
    J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*B (z (if a then 1 else 0)) (z 2)*X (z 0) (z s)
  have hm {n : ℕ} (G : α → α → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) (i k : Fin n) :
      Measurable (fun z : Fin n → α => G (z i) (z k)) := by
    change Measurable (Function.uncurry G ∘ fun z : Fin n → α => (z i,z k))
    exact hG.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hf (s) : Measurable (f s) :=
    ((((hm J hJ 0 1).mul (hm J hJ 2 3)).mul (hm H hH 0 4)).mul
      (hm B hB (if a then 1 else 0) 2)).mul (hm X hX 0 s)
  let e₂ := Equiv.ofBijective (![0,1,3,4,2] : Fin 5 → Fin 5) (by decide)
  have hpe (s : Fin 5) : (∫⁻ z,f s z ∂ν 5) = ∫⁻ z,f s (z ∘ e₂) ∂ν 5 :=
    signed_lintegral_pi_permute μ e₂ (f s) (hf s)
  let p₀ : Fin 2 → Fin 3 := fun _ => 0
  have hp₀ (i : Fin 2) : (p₀ i).val < i.val+1 := by unfold p₀; simp
  change (∫⁻ z,f s z ∂ν 5) ≤ _
  fin_cases s
  · exact (hs rfl).elim
  · cases a
    · let e := Equiv.ofBijective (![0,4,1,2,3] : Fin 5 → Fin 5) (by decide)
      let parent : Fin 3 → Fin 4 := ![0,1,0]
      let θ : Fin 3 → α→α→ℝ≥0∞ := ![B,J,H]
      let C : Fin 3 → ℝ≥0∞ := ![b,j,h]
      have hp (i) : (parent i).val < i.val+1 := by fin_cases i <;> decide
      have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hB,hJ,hH]
      have hC (i : Fin 3) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hB₁ x,hJ₁ x,hH₁ x]
      have ht := signed_tree_mixed_last_leaf μ parent hp θ hθ C hC J X hJ hX v hJV 0 0
      simp only [Fin.prod_univ_three] at ht
      have ht' : (∫⁻ z : Fin 5→α, B (z 0) (z 1)*J (z 1) (z 2)*H (z 0) (z 3)*
          (J (z 0) (z 4)*X (z 0) (z 4)) ∂ν 5) ≤ b*j*h*v := ht
      rw [signed_lintegral_pi_permute μ e (f _) (hf _)]
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (ht'.trans ?_)
      · change J (z 0) (z 4)*J (z 1) (z 2)*H (z 0) (z 3)*B (z 0) (z 1)*X (z 0) (z 4) = _
        ac_rfl
      · rw [mul_comm b j]; exact le_max_left _ _
    · let g := fun z : Fin 4 → α => J (z 0) (z 1)*H (z 0) (z 2)*X (z 0) (z 1)*B (z 1) (z 3)
      let k := fun z : Fin 3 → α => H (z 0) (z 1)*(J (z 0) (z 2)*X (z 0) (z 2))
      let hg : Measurable g := (((hm J hJ 0 1).mul (hm H hH 0 2)).mul (hm X hX 0 1)).mul (hm B hB 1 3)
      let hk : Measurable k := (hm H hH 0 1).mul ((hm J hJ 0 2).mul (hm X hX 0 2))
      have hPeel := signed_peel_last_ordinary μ g hg J hJ (3:Fin 4) j hJ₁
      have hK : (∫⁻ z,k z ∂ν 3) ≤ h*v := by
        let θ : Fin 1 → α→α→ℝ≥0∞ := fun _ => H
        let C : Fin 1 → ℝ≥0∞ := fun _ => h
        have ht := signed_tree_mixed_last_leaf μ (fun _ : Fin 1 => (0:Fin 2))
          (fun i => by fin_cases i; decide) θ (fun _ => hH) C (fun _ => hH₁) J X hJ hX v hJV 0 0
        simp only [Fin.prod_univ_one] at ht
        exact ht
      have hg' : (∫⁻ z,g z ∂ν 4) ≤ b*(h*v) := by
        let e := Equiv.swap (1:Fin 4) 2
        rw [signed_lintegral_pi_permute μ e g hg]
        have hh := signed_peel_last_ordinary μ k hk B hB (2:Fin 3) b hB₁
        refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hh.trans (mul_le_mul' (le_refl b) hK))
        change J (z 0) (z 2)*H (z 0) (z 1)*X (z 0) (z 2)*B (z 2) (z 3) =
          H (z 0) (z 1)*(J (z 0) (z 2)*X (z 0) (z 2))*B (z 2) (z 3)
        ac_rfl
      rw [hpe]
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans
        (hPeel.trans ((mul_le_mul' (le_refl j) hg').trans ?_))
      · change J (z 0) (z 1)*J (z 3) (z 4)*H (z 0) (z 2)*B (z 1) (z 3)*X (z 0) (z 1) =
          J (z 0) (z 1)*H (z 0) (z 2)*X (z 0) (z 1)*B (z 1) (z 3)*J (z 3) (z 4)
        ac_rfl
      · exact (show j*(b*(h*v))=j*b*h*v by ac_rfl).le.trans (le_max_left _ _)
  · let g := fun z : Fin 4 → α => J (z 0) (z 1)*H (z 0) (z 2)*B (z a₀) (z 3)*X (z 0) (z 3)
    have hg : Measurable g := (((hm J hJ 0 1).mul (hm H hH 0 2)).mul (hm B hB a₀ 3)).mul (hm X hX 0 3)
    have hPeel := signed_peel_last_ordinary μ g hg J hJ (3:Fin 4) j hJ₁
    let θ : Fin 2 → α→α→ℝ≥0∞ := ![J,H]
    let C : Fin 2 → ℝ≥0∞ := ![j,h]
    have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hJ,hH]
    have hC (i : Fin 2) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hJ₁ x,hH₁ x]
    have hg' : (∫⁻ z,g z ∂ν 4) ≤ j*h*w := by
      have ht := signed_tree_mixed_last_leaf μ p₀ hp₀ θ hθ C hC B X hB hX w hBW (if a then 1 else 0) 0
      simp only [Fin.prod_univ_two] at ht
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans ht
      cases a <;> unfold g a₀ θ p₀ <;> dsimp <;> ac_rfl
    rw [hpe]
    refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hPeel.trans ((mul_le_mul' (le_refl j) hg').trans ?_))
    · cases a
      · change J (z 0) (z 1)*J (z 3) (z 4)*H (z 0) (z 2)*B (z 0) (z 3)*X (z 0) (z 3) =
              J (z 0) (z 1)*H (z 0) (z 2)*B (z 0) (z 3)*X (z 0) (z 3)*J (z 3) (z 4)
        ac_rfl
      · change J (z 0) (z 1)*J (z 3) (z 4)*H (z 0) (z 2)*B (z 1) (z 3)*X (z 0) (z 3) =
              J (z 0) (z 1)*H (z 0) (z 2)*B (z 1) (z 3)*X (z 0) (z 3)*J (z 3) (z 4)
        ac_rfl
    · exact (show j*(j*h*w)=j*j*h*w by ac_rfl).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · let e := Equiv.swap (3:Fin 5) 4
    let parent : Fin 3 → Fin 4 := ![0,a₀,0]
    let θ : Fin 3 → α→α→ℝ≥0∞ := ![J,B,H]
    let C : Fin 3 → ℝ≥0∞ := ![j,b,h]
    have hp (i) : (parent i).val < i.val+1 := by cases a <;> fin_cases i <;> decide
    have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hJ,hB,hH]
    have hC (i : Fin 3) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hJ₁ x,hB₁ x,hH₁ x]
    have ht := signed_tree_mixed_last_leaf μ parent hp θ hθ C hC J X hJ hX v hJV 2 0
    simp only [Fin.prod_univ_three] at ht
    rw [signed_lintegral_pi_permute μ e (f _) (hf _)]
    refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (ht.trans ?_)
    · cases a
      · change J (z 0) (z 1)*J (z 2) (z 4)*H (z 0) (z 3)*B (z 0) (z 2)*X (z 0) (z 4) =
              J (z 0) (z 1)*B (z 0) (z 2)*H (z 0) (z 3)*(J (z 2) (z 4)*X (z 0) (z 4))
        ac_rfl
      · change J (z 0) (z 1)*J (z 2) (z 4)*H (z 0) (z 3)*B (z 1) (z 2)*X (z 0) (z 4) =
              J (z 0) (z 1)*B (z 1) (z 2)*H (z 0) (z 3)*(J (z 2) (z 4)*X (z 0) (z 4))
        ac_rfl
    · exact le_max_left _ _
  · exact (signed_exterior_far_leaf_moment μ J H B X hJ hB hH hX hSym j b u hJ₁ hB₁ hHU
      a 0 4 (by decide) (Or.inr rfl)).trans ((le_max_left _ _).trans (le_max_right _ _))

end ChaosF.S7
