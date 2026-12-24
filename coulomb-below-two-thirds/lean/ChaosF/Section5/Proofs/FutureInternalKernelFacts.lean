module
public import ChaosF.Section5.Proofs.FutureInternalKernel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- The two fixed-bin arrays are measurable, bounded, and depend
only on their stated at-most-four-label support. -/
theorem future_internal_first_facts {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) (J P D : α→α→ℝ) (j₀ p₀ d₀ : ℝ)
    (hJ : FuturePairTest μ J j₀) (hP : FuturePairTest μ P p₀) (hD : FuturePairTest μ D d₀)
    (p : FutureQuad N) :
    Measurable (futureInternalFirst J P D p) ∧
    (∀ w,0≤futureInternalFirst J P D p w ∧ futureInternalFirst J P D p w≤1) ∧
    ∀ w w',(∀ i∈futureQuadSupport p,w i=w' i) → futureInternalFirst J P D p w=futureInternalFirst J P D p w' := by
  have hM (K : α→α→ℝ) (hK : Measurable (Function.uncurry K)) (i j : Fin N) :
      Measurable (fun w : Fin N→α=>K (w i) (w j)) :=
    hK.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  refine ⟨?_,?_,?_⟩
  · unfold futureInternalFirst
    split
    · split
      · exact hM D hD.meas _ _
      · exact (hM J hJ.meas _ _).mul (hM P hP.meas _ _)
    · exact measurable_const
  · intro w
    unfold futureInternalFirst
    split
    · split
      · exact hD.bound _ _
      · exact ⟨mul_nonneg (hJ.bound _ _).1 (hP.bound _ _).1,
          (mul_le_mul (hJ.bound _ _).2 (hP.bound _ _).2 (hP.bound _ _).1 zero_le_one).trans_eq (by ring)⟩
    · norm_num
  · intro w w' he
    have h₁ := he p.1 (by simp [futureQuadSupport])
    have h₂ := he p.2.1 (by simp [futureQuadSupport])
    have h₃ := he p.2.2.1 (by simp [futureQuadSupport])
    simp only [futureInternalFirst,h₁,h₂,h₃]

theorem future_internal_wedge_facts {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) (J P Q D : α→α→ℝ) (E : α→α→α→ℝ) (back : Bool) (j₀ p₀ q₀ d₀ e₀ : ℝ)
    (hJ : FuturePairTest μ J j₀) (hP : FuturePairTest μ P p₀) (hQ : FuturePairTest μ Q q₀)
    (hD : FuturePairTest μ D d₀) (hE : FutureJointTestData μ E e₀) (p : FutureQuad N) :
    Measurable (futureInternalWedge J P Q D E back p) ∧
    (∀ w,0≤futureInternalWedge J P Q D E back p w ∧ futureInternalWedge J P Q D E back p w≤1) ∧
    ∀ w w',(∀ i∈futureQuadSupport p,w i=w' i) → futureInternalWedge J P Q D E back p w=futureInternalWedge J P Q D E back p w' := by
  have hM (K : α→α→ℝ) (hK : Measurable (Function.uncurry K)) (i j : Fin N) :
      Measurable (fun w : Fin N→α=>K (w i) (w j)) :=
    hK.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hM3 (i j k : Fin N) : Measurable (fun w : Fin N→α=>E (w i) (w j) (w k)) :=
    hE.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j,w k)) from (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))
  have mulb {a b : ℝ} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) : 0≤a*b ∧ a*b≤1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (by ring)⟩
  refine ⟨?_,?_,?_⟩
  · unfold futureInternalWedge
    dsimp only
    split
    · split
      · exact (hM D hD.meas _ _).mul (hM Q hQ.meas _ _)
      · split
        · exact (hM3 _ _ _).mul (hM P hP.meas _ _)
        · exact ((hM J hJ.meas _ _).mul (hM P hP.meas _ _)).mul (hM Q hQ.meas _ _)
    · exact measurable_const
  · intro w
    unfold futureInternalWedge
    dsimp only
    split
    · split
      · exact mulb (hD.bound _ _) (hQ.bound _ _)
      · split
        · exact mulb (hE.bound _ _ _) (hP.bound _ _)
        · exact mulb (mulb (hJ.bound _ _) (hP.bound _ _)) (hQ.bound _ _)
    · norm_num
  · intro w w' he
    have h₁ := he p.1 (by simp [futureQuadSupport])
    have h₂ := he p.2.1 (by simp [futureQuadSupport])
    have h₃ := he p.2.2.1 (by simp [futureQuadSupport])
    have h₄ := he p.2.2.2 (by simp [futureQuadSupport])
    cases back <;> simp [futureInternalWedge,h₁,h₂,h₃,h₄]
end ChaosF.Proofs
