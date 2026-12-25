module

public import ChaosF.Section7.Proofs.SignedIncrReceiverEvent

@[expose] public section
namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal
attribute [local irreducible] incr Pred.canon shift tiny

set_option maxHeartbeats 750000 in
theorem signed_receiver_event_given_marks {N K : ℕ} {n : Fin K → ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c a b B : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (M : (k : Fin K) → Fin (n k) → Fin N × Fin N)
    (hcard : (Sᶜ.card : ℝ) ≤ C*logScale N^m*likelihoodScale N)
    (hMatch : ∀ k, SignMatch F L χ (A+4) (C*logScale N^m) Z S (M k))
    (hCover : ∀ i ∈ S, ∀ j ∈ S, i < j → SufVisit F L (A+4) Z i j →
      ∃! p : (k : Fin K) × Fin (n k), M p.1 p.2 = (i,j) ∨ M p.1 p.2 = (j,i))
    (hμ : ∀ i, IsProbabilityMeasure (F.offLaw N L.I.a (Z i)))
    (hSupp : ∀ i, F.offLaw N L.I.a (Z i) {x | 1 < ‖x‖} = 0)
    (hMeas : ∀ i j, Measurable (fun ξ : Fin N → Pos => incr F L χ Z (shift Z ξ) i j))
    (hIncr : ∀ i j, ∀ ξ : Fin N → Pos,
      incr F L χ Z (shift Z ξ) j i = incr F L χ Z (shift Z ξ) i j)
    (hZero : ∀ ξ : Fin N → Pos, (∀ i, ‖ξ i‖ ≤ 1) →
      ∀ i ∈ S, ∀ j ∈ S, i < j → ¬ SufVisit F L (A+4) Z i j →
        incr F L χ Z (shift Z ξ) i j = 0)
    (hCan : ∀ ξ : Fin N → Pos, (∀ i, ‖ξ i‖ ≤ 1) →
      S ⊆ F.canon L.I.a (shift Z ξ) A m₁)
    (hRow : ∀ ξ : Fin N → Pos, (∀ i, ‖ξ i‖ ≤ 1) → ∀ i∈S,
      ∑ j∈S.erase i, |incr F L χ Z (shift Z ξ) i j| ≤ B)
    (ht : ∀ k, ∀ ξ : Fin N → Pos, (Measure.pi (F.pairLaw L.I.a Z (M k)))
      {ω | b < |∑ e, Xinc F L χ Z (M k) ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)))
    (hKw : (K:ℝ)*b ≤ tiny L c)
    (hKp : (K:ℝ)*Real.exp (-(a+1)*likelihoodScale N) ≤ Real.exp (-a*likelihoodScale N)) :
    (Measure.pi fun i => F.offLaw N L.I.a (Z i))
      {ξ | (Z,ξ) ∉ signedReceiverGoodEvent F L χ A m₁ C m c B} ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  classical
  let μ := fun i => F.offLaw N L.I.a (Z i)
  let U : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖ ≤ 1}
  let G := signedReceiverGoodEvent F L χ A m₁ C m c B
  have hU : ∀ᵐ ξ ∂(Measure.pi μ), ξ ∈ U := offset_unit_ball_ae F L.I.a Z hSupp
  let T₁ (k : Fin K) : Set (Fin N → Pos) :=
    {ξ | b < |∑ e, incr F L χ Z (shift Z ξ) (M k e).1 (M k e).2|}
  have hT (k : Fin K) : Measure.pi μ (T₁ k) ≤
      ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
    signed_lift_tail F L χ Z (M k) (hMatch k).matching b _ hμ hSupp
      (fun e => hMeas (M k e).1 (M k e).2) (ht k)
  have hGood (ξ : Fin N → Pos) (hξ : ξ ∈ U) (hξ' : ξ ∉ ⋃ k, T₁ k) : (Z,ξ) ∈ G := by
    refine ⟨hξ,S,⟨hcard,hCan ξ hξ,?_⟩,hRow ξ hξ⟩
    let g := incr F L χ Z (shift Z ξ)
    have hjoin := signed_join_sum S (SufVisit F L (A+4) Z) g M
      (signed_cand_reverse F L (A+4) Z) (fun i j => hIncr i j ξ)
      (hZero ξ hξ)
      (fun k e => ⟨((hMatch k).mem e).1,((hMatch k).mem e).2,((hMatch k).visit e).1,(hMatch k).visit e⟩)
      hCover
    change |∑ i ∈ S, ∑ j ∈ S.filter (i < ·), g i j| ≤ _
    rw [hjoin]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin K, b := Finset.sum_le_sum fun k _ => le_of_not_gt (fun hlt =>
        hξ' (mem_iUnion.mpr ⟨k,hlt⟩))
      _ = (K:ℝ)*b := by simp
      _ ≤ _ := hKw
  have hsub : ∀ᵐ ξ ∂(Measure.pi μ), ξ ∈ {ξ | (Z,ξ) ∉ G} → ξ ∈ ⋃ k, T₁ k := by
    filter_upwards [hU] with ξ hξ hbad
    by_contra h
    exact hbad (hGood ξ hξ h)
  refine (measure_mono_ae hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
      Finset.sum_le_sum fun k _ => hT k
    _ = ENNReal.ofReal ((K:ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal hKp

end ChaosF.S7
