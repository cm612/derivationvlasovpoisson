module
public import RieszChaos.ProofsB.Mid.MidN8MarkedComplement
public import RieszChaos.ProofsB.Mid.MidN8MarkedComponents
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
/-- Conditional expectation of the actual force discrepancy times the
shifted coefficient and derivative A. All three exceptional labels
are retained exactly; no maximum over particle labels is taken. -/
theorem mid_N8_marked_force_coefficient {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hdhalf : d<1/2) (hαd : α≤2-d)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C CE : ℝ,0≤C ∧ 0≤CE ∧ ∀ s∈profileTimeInterval T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure f s
    ∀ i j k : Fin N,i≠j→i≠k→j≠k→∀ srcK : Bool,
    ∀ G : Phase→Phase→Phase→ℝ≥0∞,∀ Q : Phase→Phase→ℝ≥0∞,
    Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2)→Measurable (Function.uncurry Q)→
    ∀ D W R Rw : ℝ≥0∞,
    (∀ i k,∫⁻ j,G i j k ∂μ≤D)→
    (∀ i k,∫⁻ j,G i j k*ENNReal.ofReal ‖rieszKernel α (position (if srcK then k else i)-position j)‖ ∂μ≤W)→
    (∀ i,∫⁻ k,Q i k ∂μ≤R)→
    (∀ i,∫⁻ k,Q i k*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw)→
    let Δ (Z : Config N) := rieszAcceleration α Z (if srcK then k else i)-rieszField α f s (position (Z (if srcK then k else i)))
    (∫⁻ Z : Config N,G (Z i) (Z j) (Z k)*Q (Z i) (Z k)*ENNReal.ofReal ‖Δ Z‖ ∂(Measure.pi fun _ : Fin N=>μ))≤
      ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R)+ (N:ℝ≥0∞)⁻¹*(W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  have hαR : IsRieszExponent α := ⟨hα,by linarith⟩
  obtain ⟨C,hC,HC⟩ := mid_N8_marked_complement hα hd hdhalf hαd hb hframe
  obtain ⟨CE,hCE,HE⟩ := inddb_field_unif hαR hb hframe
  refine ⟨C,CE,hC,hCE,?_⟩
  intro s hs N hN μ i j k hij hik hjk srcK G Q hGm hQm D W R Rw hG hGW hQ hQW Δ
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  let S : Finset (Fin N) := {i,j,k}
  let ρ := Measure.pi fun _ : Fin N=>μ
  let B (Z : Config N) := G (Z i) (Z j) (Z k)*Q (Z i) (Z k)
  let E (Z : Config N) := rieszField α f s (position (Z (if srcK then k else i)))
  let U (Z : Config N) := (N:ℝ)⁻¹•∑ m∈Finset.univ \ S,(rieszKernel α (position (Z (if srcK then k else i))-position (Z m))-E Z)
  let J (Z : Config N) := ENNReal.ofReal ‖rieszKernel α (position (Z (if srcK then k else i))-position (Z j))‖
  let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel α (position (Z i)-position (Z k))‖
  have hBrow : ∫⁻ Z,B Z ∂ρ≤D*R := mid_N8_marked_coefficient i j k hij hik hjk G Q hGm hQm D R hG hQ
  have hU : ∫⁻ Z,B Z*ENNReal.ofReal ‖U Z‖ ∂ρ≤ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R) :=
    HC s hs N hN i j k hij hik hjk srcK G Q hGm hQm D R hG hQ
  have hJm : Measurable (fun q : Phase×Phase×Phase=>ENNReal.ofReal ‖rieszKernel α (position (if srcK then q.2.2 else q.1)-position q.2.1)‖) := by
    have hm : Measurable (fun q : Phase×Phase×Phase=>position (if srcK then q.2.2 else q.1)-position q.2.1) := by
      cases srcK
      · exact measurable_fst.fst.sub measurable_snd.fst.fst
      · exact measurable_snd.snd.fst.sub measurable_snd.fst.fst
    exact ((pr_rieszKernel_measurable α).comp hm).norm.ennreal_ofReal
  have hJ : ∫⁻ Z,B Z*J Z ∂ρ≤W*R := by
    have H := mid_N8_marked_coefficient (μ:=μ) i j k hij hik hjk
      (fun i j k=>G i j k*ENNReal.ofReal ‖rieszKernel α (position (if srcK then k else i)-position j)‖) Q
      (hGm.mul hJm) hQm W R hGW hQ
    refine le_trans ?_ H
    apply lintegral_mono
    intro Z
    apply le_of_eq
    unfold B J
    cases srcK <;> ac_rfl
  have hKm : Measurable (fun q : Phase×Phase=>ENNReal.ofReal ‖rieszKernel α (position q.1-position q.2)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst)).norm.ennreal_ofReal
  have hK : ∫⁻ Z,B Z*K Z ∂ρ≤D*Rw := by
    have H := mid_N8_marked_coefficient (μ:=μ) i j k hij hik hjk G
      (fun i k=>Q i k*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖) hGm (hQm.mul hKm) D Rw hG hQW
    simpa only [B,K,mul_assoc] using H
  obtain ⟨hUm,hJm',hKm',hδ⟩ := mid_N8_marked_components hαR hb hframe hs (HE s hs) hN i j k hij hik hjk srcK
  have hmapG' : Measurable (fun Z : Config N=>(Z i,Z j,Z k)) := (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hmapQ' : Measurable (fun Z : Config N=>(Z i,Z k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hBm : Measurable B := by
    change Measurable (((fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) ∘ (fun Z : Config N=>(Z i,Z j,Z k))) *
      (Function.uncurry Q ∘ (fun Z : Config N=>(Z i,Z k))))
    exact (hGm.comp hmapG').mul (hQm.comp hmapQ')
  exact mid_force_lintegral_budget B (fun Z=>ENNReal.ofReal ‖U Z‖) J K (fun Z=>ENNReal.ofReal ‖Δ Z‖)
    hBm hUm.norm.ennreal_ofReal hJm' hKm' _ _ _ _ _ _ hδ hU hJ hK hBrow
end RieszChaos.ProofsB
