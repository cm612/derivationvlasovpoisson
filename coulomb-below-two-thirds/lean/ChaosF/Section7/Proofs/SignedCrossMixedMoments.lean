module
public import ChaosF.Section7.Proofs.SignedTwoEdgeMixedLeaf
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- The repeated-source tests of the two rooted cross placements.
When the repeated source is the opposite internal vertex, make the
cross edge the mixed edge and integrate both visit leaves ordinarily. -/
theorem signed_cross_mixed_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hH : Measurable (Function.uncurry H))
    (hX : Measurable (Function.uncurry X)) (hSym : ∀ x y,H x y=H y x)
    (j h v u : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ y,J x y ∂μ ≤ j) (hH₁ : ∀ x, ∫⁻ y,H x y ∂μ ≤ h)
    (hJV : ∀ x y, ∫⁻ z,J x z*X y z ∂μ ≤ v)
    (hHU : ∀ x y, ∫⁻ z,H x z*X y z ∂μ ≤ u)
    (r s : Fin 4) (hr : r=0 ∨ r=2) (hrs : r≠s) :
    (∫⁻ z : Fin 4 → α, J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 2)*X (z r) (z s)
        ∂(Measure.pi fun _ : Fin 4 => μ)) ≤ max (j*h*v) (j*j*u) := by
  classical
  let ν := Measure.pi fun _ : Fin 4 => μ
  let f := fun r s (z : Fin 4 → α) => J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 2)*X (z r) (z s)
  have hm (G : α → α → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) (i k : Fin 4) :
      Measurable (fun z : Fin 4 → α => G (z i) (z k)) := by
    change Measurable (Function.uncurry G ∘ fun z : Fin 4 → α => (z i,z k))
    exact hG.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hf (r s) : Measurable (f r s) :=
    (((hm J hJ 0 1).mul (hm J hJ 2 3)).mul (hm H hH 0 2)).mul (hm X hX r s)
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
  let p₀ : Fin 2 → Fin 3 := fun _ => 0
  let p₁ : Fin 2 → Fin 3 := ![0,1]
  have hp₀ (i : Fin 2) : (p₀ i).val < i.val+1 := by unfold p₀; simp
  have hp₁ (i : Fin 2) : (p₁ i).val < i.val+1 := by fin_cases i <;> decide
  have hi0 : (0:Fin 3).castSucc=(0:Fin 4) := rfl
  have hi2 : (2:Fin 3).castSucc=(2:Fin 4) := rfl
  have he0 : (0:Fin 2).succ.castSucc=(1:Fin 4) := rfl
  have he1 : (1:Fin 2).succ.castSucc=(2:Fin 4) := rfl
  have h0 (s : Fin 4) (hs : s≠0) : (∫⁻ z, f 0 s z ∂ν) ≤ max (j*h*v) (j*j*u) := by
    fin_cases s
    · exact (hs rfl).elim
    · let e := Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide)
      have he0 : e 0=0 := by decide
      have he1 : e 1=3 := by decide
      have he2 : e 2=1 := by decide
      have he3 : e 3=2 := by decide
      let θ : Fin 2 → α→α→ℝ≥0∞ := ![H,J]
      let C : Fin 2 → ℝ≥0∞ := ![h,j]
      have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hH,hJ]
      have hC (i : Fin 2) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hH₁ x,hJ₁ x]
      have hh := signed_two_edge_mixed_leaf μ p₁ hp₁ θ hθ C hC J X hJ hX v hJV 0 0
      have hh' : (∫⁻ z, H (z 0) (z 1)*J (z 1) (z 2)*(J (z 0) (z 3)*X (z 0) (z 3)) ∂ν) ≤ h*j*v := by
        have he0' : (Fin.succ (0:Fin 2)).castSucc = (1:Fin 4) := rfl
        have he1' : (Fin.succ (1:Fin 2)).castSucc = (2:Fin 4) := rfl
        simp only [Fin.prod_univ_two,hi0,hi2,he0',he1',
          show (p₁ 0).castSucc=(0:Fin 4) from rfl, show (p₁ 1).castSucc=(1:Fin 4) from rfl,
          show θ 0=H from rfl,show θ 1=J from rfl,show C 0=h from rfl,show C 1=j from rfl] at hh
        exact hh
      rw [hperm e]
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hh'.trans ?_)
      · simp only [f,Function.comp_apply,he0,he1,he2,he3]; ac_rfl
      · rw [mul_comm h j]; exact le_max_left _ _
    · let Y := fun x y => H x y*X x y
      let θ : Fin 2 → α→α→ℝ≥0∞ := ![J,Y]
      let C : Fin 2 → ℝ≥0∞ := ![j,u]
      have hθ (i) : Measurable (Function.uncurry (θ i)) := by
        fin_cases i
        · exact hJ
        · exact hH.mul hX
      have hC (i : Fin 2) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hJ₁ x,hHU x x]
      have hMix (x y : α) : ∫⁻ z, J x z*(1:ℝ≥0∞) ∂μ ≤ j := by simpa only [mul_one] using hJ₁ x
      have hh := signed_two_edge_mixed_leaf μ p₀ hp₀ θ hθ C hC J (fun _ _ => 1)
        hJ measurable_const j hMix 2 0
      have hh' : (∫⁻ z, J (z 0) (z 1)*Y (z 0) (z 2)*J (z 2) (z 3) ∂ν) ≤ j*u*j := by
        simpa only [Fin.prod_univ_two,hi0,hi2,he0,he1,mul_one,
          show (p₀ 0).castSucc=(0:Fin 4) from rfl, show (p₀ 1).castSucc=(0:Fin 4) from rfl,
          show θ 0=J from rfl,show θ 1=Y from rfl,show C 0=j from rfl,show C 1=u from rfl] using hh
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hh'.trans ?_)
      · change J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 2)*X (z 0) (z 2) = _
        unfold Y
        ac_rfl
      · rw [mul_assoc j u j,mul_comm u j,←mul_assoc]; exact le_max_right _ _
    · let θ : Fin 2 → α→α→ℝ≥0∞ := ![J,H]
      let C : Fin 2 → ℝ≥0∞ := ![j,h]
      have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hJ,hH]
      have hC (i : Fin 2) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hJ₁ x,hH₁ x]
      have hh := signed_two_edge_mixed_leaf μ p₀ hp₀ θ hθ C hC J X hJ hX v hJV 2 0
      have hh' : (∫⁻ z, J (z 0) (z 1)*H (z 0) (z 2)*(J (z 2) (z 3)*X (z 0) (z 3)) ∂ν) ≤ j*h*v := by
        simpa only [Fin.prod_univ_two,hi0,hi2,he0,he1,
          show (p₀ 0).castSucc=(0:Fin 4) from rfl, show (p₀ 1).castSucc=(0:Fin 4) from rfl,
          show θ 0=J from rfl,show θ 1=H from rfl,show C 0=j from rfl,show C 1=h from rfl] using hh
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hh'.trans (le_max_left _ _))
      change J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 2)*X (z 0) (z 3) = _
      ac_rfl
  change (∫⁻ z, f r s z ∂ν) ≤ _
  rcases hr with rfl|rfl
  · exact h0 s hrs.symm
  · let e := Equiv.ofBijective (![2,3,0,1] : Fin 4 → Fin 4) (by decide)
    have he0 : e 0 = 2 := by decide
    have he1 : e 1 = 3 := by decide
    have he2 : e 2 = 0 := by decide
    have he3 : e 3 = 1 := by decide
    have hse : e s≠0 := fun h' => hrs ((e.injective (h'.trans he2.symm)).symm)
    rw [hperm e]
    refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (h0 (e s) hse)
    simp only [f,Function.comp_apply,he0,he1,he2,he3,hSym (z 2) (z 0)]
    ac_rfl

end ChaosF.S7
