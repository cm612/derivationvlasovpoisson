module
public import RieszChaos.ProofsB.Mid.MidN8ForceBudget
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
/-- Conditional discrepancy times the actual three-mark coefficient,
omitting the three marked forces (which are handled separately). -/
theorem mid_N8_marked_complement {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hdhalf : d<1/2) (hαd : α≤2-d)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure f s
    ∀ i j k : Fin N,i≠j→i≠k→j≠k→∀ srcK : Bool,
    ∀ G : Phase→Phase→Phase→ℝ≥0∞,∀ Q : Phase→Phase→ℝ≥0∞,
    Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2)→Measurable (Function.uncurry Q)→
    ∀ D R : ℝ≥0∞,
    (∀ i k,∫⁻ j,G i j k ∂μ≤D)→(∀ i,∫⁻ k,Q i k ∂μ≤R)→
    let S : Finset (Fin N) := {i,j,k}
    let E (Z : Config N) := rieszField α f s (position (Z (if srcK then k else i)))
    let U (Z : Config N) := (N:ℝ)⁻¹•∑ m∈Finset.univ \ S,(rieszKernel α (position (Z (if srcK then k else i))-position (Z m))-E Z)
    ∫⁻ Z : Config N,G (Z i) (Z j) (Z k)*Q (Z i) (Z k)*ENNReal.ofReal ‖U Z‖
      ∂(Measure.pi fun _ : Fin N=>μ)≤ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R) := by
  have hαR : IsRieszExponent α := ⟨hα,by linarith⟩
  obtain ⟨C,hC,HC⟩ := mid_N8_conditional_force_actual hα hd hdhalf hαd hb hframe
  refine ⟨C,hC,?_⟩
  intro s hs N hN μ i j k hij hik hjk srcK G Q hGm hQm D R hG hQ S E U
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  let ii : ↥S := ⟨i,by simp [S]⟩
  let jj : ↥S := ⟨j,by simp [S]⟩
  let kk : ↥S := ⟨k,by simp [S]⟩
  have hij' : ii≠jj := fun h=>hij (congrArg Subtype.val h)
  have hik' : ii≠kk := fun h=>hik (congrArg Subtype.val h)
  have hjk' : jj≠kk := fun h=>hjk (congrArg Subtype.val h)
  let x (y : ↥S→Phase) := position (y (if srcK then kk else ii))
  let F (y : ↥S→Phase) := G (y ii) (y jj) (y kk)*Q (y ii) (y kk)
  have hxm : Measurable x := measurable_fst.comp (measurable_pi_apply _)
  have hmapG : Measurable (fun y : ↥S→Phase=>(y ii,y jj,y kk)) := (measurable_pi_apply ii).prodMk ((measurable_pi_apply jj).prodMk (measurable_pi_apply kk))
  have hmapQ : Measurable (fun y : ↥S→Phase=>(y ii,y kk)) := (measurable_pi_apply ii).prodMk (measurable_pi_apply kk)
  have hFm : Measurable F := by
    change Measurable (((fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) ∘ (fun y : ↥S→Phase=>(y ii,y jj,y kk))) *
      (Function.uncurry Q ∘ (fun y : ↥S→Phase=>(y ii,y kk))))
    exact (hGm.comp hmapG).mul (hQm.comp hmapQ)
  let ρ := Measure.pi fun _ : Fin N=>μ
  let B (Z : Config N) := G (Z i) (Z j) (Z k)*Q (Z i) (Z k)
  have hB (Z : Config N) : B Z=F (fun a : ↥S=>Z a) := rfl
  have hFrow : ∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ)≤D*R :=
    mid_N8_marked_coefficient ii jj kk hij' hik' hjk' G Q hGm hQm D R hG hQ
  have hU : ∫⁻ Z,B Z*ENNReal.ofReal ‖U Z‖ ∂ρ≤ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R) := by
    have H := HC s hs N hN S x hxm F hFm
    have he (Z : Config N) : U Z=(N:ℝ)⁻¹•∑ m∈Finset.univ \ S,
      (rieszKernel α (x (fun a : ↥S=>Z a)-position (Z m))-∫ w,rieszKernel α (x (fun a : ↥S=>Z a)-position w) ∂μ) := by
      unfold U E
      rw [←indd_marginal hαR hb hframe hs]
      cases srcK <;> rfl
    simp_rw [hB,he]
    exact H.trans (mul_le_mul_of_nonneg_left hFrow bot_le)
  exact hU
end RieszChaos.ProofsB
