module

public import ChaosF.Section7.Proofs.SignedMatching
public import ChaosF.Section7.Proofs.SignedLift
public import ChaosF.Section7.Proofs.SignedJoin
public import ChaosF.Section7.Proofs.SignedSymmetry
public import ChaosF.Section7.Proofs.CanonMeasurable

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

theorem shift_joint_measurable (N : ℕ) :
    Measurable (fun p : Config N × (Fin N → Pos) => shift p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have h₁ : Measurable (fun p : Config N × (Fin N → Pos) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun p : Config N × (Fin N → Pos) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((measurable_fst.comp h₁).sub ((measurable_const (a := scRf N)).smul h₂)).prodMk
    (measurable_snd.comp h₁)

abbrev SignedSupportInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A Cl : ℝ) (ml : ℕ) : Prop :=
  ∀ C : ℝ, ∀ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
    F.Setup L.I.a P Bs T pad Cf cf N → SignedOuter P F L (Cl*logScale N^ml) →
    ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C*logScale N^m) S →
    ∀ (ξ : Fin N → Pos), (∀ i, ‖ξ i‖ ≤ 1) →
    ∀ i ∈ S, ∀ j ∈ S, i < j → ¬ SufVisit F L A Zh i j →
      incr F L χ Zh (shift Zh ξ) i j = 0

abbrev SignedMeasInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (Cl : ℝ) (ml : ℕ) : Prop :=
  ∀ (F : Pred) (N : ℕ) (L : Restart N), F.Setup L.I.a P Bs T pad Cf cf N →
    SignedOuter P F L (Cl*logScale N^ml) →
    ∀ i j : Fin N, Measurable (fun p : Config N × Config N => incr F L χ p.1 p.2 i j)

abbrev SignedCanonInput (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) : Prop :=
  ∀ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
    F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) →
      F.canon s Zh (A+4) m ⊆ F.canon s (shift Zh ξ) A m

def signedWorks {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c : ℝ)
    (S : Finset (Fin N)) (Z : Config N) (ξ : Fin N → Pos) : Prop :=
  (Sᶜ.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
  S ⊆ F.canon L.I.a (shift Z ξ) A m₁ ∧
  |∑ i ∈ S, ∑ j ∈ S.filter (i < ·), incr F L χ Z (shift Z ξ) i j| ≤ tiny L c

def signedGoodEvent {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c : ℝ) : Set (Config N × (Fin N → Pos)) :=
  {p | (∀ i, ‖p.2 i‖ ≤ 1) ∧ ∃ S, signedWorks F L χ A m₁ C m c S p.1 p.2}

private theorem measurable_finset_event {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [LinearOrder I] (U : Set Ω) (hU : MeasurableSet U)
    (allowed : Finset I → Prop) (good : Ω → Finset I)
    (hg : ∀ i, MeasurableSet {p | i ∈ good p}) (f : I → I → Ω → ℝ)
    (hf : ∀ i j, Measurable (f i j)) (b : ℝ) :
    MeasurableSet {p : Ω | p ∈ U ∧ ∃ S : Finset I,
      allowed S ∧ S ⊆ good p ∧ |∑ i ∈ S, ∑ j ∈ S.filter (i < ·), f i j p| ≤ b} := by
  classical
  let V (S : Finset I) : Set Ω :=
    {p | allowed S} ∩ (⋂ i, {p | i ∈ S → i ∈ good p}) ∩
      {p | |∑ i ∈ S, ∑ j ∈ S.filter (i < ·), f i j p| ≤ b}
  have hV (S : Finset I) : MeasurableSet (V S) := by
    have hi (i : I) : MeasurableSet {p | i ∈ S → i ∈ good p} := by
      by_cases h : i ∈ S
      · simpa only [h,true_implies] using hg i
      · simp [h]
    exact ((MeasurableSet.const _).inter (MeasurableSet.iInter hi)).inter
      (measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hf i j))
        measurable_const)
  have he : {p : Ω | p ∈ U ∧ ∃ S : Finset I,
      allowed S ∧ S ⊆ good p ∧ |∑ i ∈ S, ∑ j ∈ S.filter (i < ·), f i j p| ≤ b} =
      U ∩ ⋃ S, V S := by
    ext p
    simp only [V,Set.mem_ofPred_eq,mem_inter_iff,mem_iUnion,mem_iInter,Finset.subset_iff]
    constructor
    · rintro ⟨hp,S,hS,hs,ht⟩
      exact ⟨hp,S,⟨hS,hs⟩,ht⟩
    · rintro ⟨hp,S,⟨hS,hs⟩,ht⟩
      exact ⟨hp,S,hS,hs,ht⟩
  rw [he]
  exact hU.inter (MeasurableSet.iUnion hV)

section
attribute [local irreducible] incr Pred.canon shift tiny

set_option maxHeartbeats 600000 in
theorem signedGoodEvent_measurable {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c : ℝ) {pad Cf cf : ℝ}
    (hF : F.E.Good pad Cf cf) (hs : L.I.a ∈ Icc F.α F.θ)
    (hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad)
    (hMeas : ∀ i j : Fin N, Measurable (fun p : Config N × Config N => incr F L χ p.1 p.2 i j)) :
    MeasurableSet (signedGoodEvent F L χ A m₁ C m c) := by
  let Ω := Config N × (Fin N → Pos)
  let U : Set Ω := {p | ∀ i, ‖p.2 i‖ ≤ 1}
  let g : Ω → Finset (Fin N) := fun p => F.canon L.I.a (shift p.1 p.2) A m₁
  let f (i j : Fin N) : Ω → ℝ := fun p => incr F L χ p.1 (shift p.1 p.2) i j
  let w (S : Finset (Fin N)) : Prop := (Sᶜ.card:ℝ) ≤ C*logScale N^m*likelihoodScale N
  have hU : MeasurableSet U := (unit_offsets_measurable N).preimage
    (measurable_snd : Measurable (Prod.snd : Ω → (Fin N → Pos)))
  have ht : Measurable (fun p : Ω => (p.1, shift p.1 p.2)) :=
    (measurable_fst : Measurable (Prod.fst : Ω → Config N)).prodMk (shift_joint_measurable N)
  have hh (i j : Fin N) : Measurable (f i j) :=
    Measurable.comp (hMeas i j) ht
  have hg (i : Fin N) : MeasurableSet {p | i ∈ g p} :=
    (canon_mem_measurable F hF (hwin hs) hwin A m₁ i).preimage (shift_joint_measurable N)
  unfold signedGoodEvent signedWorks
  exact measurable_finset_event U hU w g hg f hh (tiny L c)

end

set_option maxHeartbeats 1500000 in
theorem signed_event_given_marks {N K : ℕ} {n : Fin K → ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c a b : ℝ)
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
    (ht : ∀ k, ∀ ξ : Fin N → Pos, (Measure.pi (F.pairLaw L.I.a Z (M k)))
      {ω | b < |∑ e, Xinc F L χ Z (M k) ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)))
    (hKw : (K:ℝ)*b ≤ tiny L c)
    (hKp : (K:ℝ)*Real.exp (-(a+1)*likelihoodScale N) ≤ Real.exp (-a*likelihoodScale N)) :
    (Measure.pi fun i => F.offLaw N L.I.a (Z i))
      {ξ | (Z,ξ) ∉ signedGoodEvent F L χ A m₁ C m c} ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  classical
  let μ := fun i => F.offLaw N L.I.a (Z i)
  let U : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖ ≤ 1}
  let G := signedGoodEvent F L χ A m₁ C m c
  have hU : ∀ᵐ ξ ∂(Measure.pi μ), ξ ∈ U := offset_unit_ball_ae F L.I.a Z hSupp
  let T₁ (k : Fin K) : Set (Fin N → Pos) :=
    {ξ | b < |∑ e, incr F L χ Z (shift Z ξ) (M k e).1 (M k e).2|}
  have hT (k : Fin K) : Measure.pi μ (T₁ k) ≤
      ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
    signed_lift_tail F L χ Z (M k) (hMatch k).matching b _ hμ hSupp
      (fun e => hMeas (M k e).1 (M k e).2) (ht k)
  have hGood (ξ : Fin N → Pos) (hξ : ξ ∈ U) (hξ' : ξ ∉ ⋃ k, T₁ k) : (Z,ξ) ∈ G := by
    refine ⟨hξ,S,hcard,hCan ξ hξ,?_⟩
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
