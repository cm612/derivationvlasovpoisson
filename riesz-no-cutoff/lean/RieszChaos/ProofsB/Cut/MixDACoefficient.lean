module
public import RieszChaos.ProofsB.Cut.MixDAComplement
public import RieszChaos.ProofsB.Cut.MixDAComponents
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
/-- Conditional expectation of the actual force discrepancy times the
shifted coefficient and derivative A. All three exceptional labels
are retained exactly; no maximum over particle labels is taken. -/
theorem cut_DA_marked_coefficient (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hαd : V.α ≤ 2-d) :
    ∃ C CE : ℝ,0≤C ∧ 0≤CE ∧ ∀ s∈Icc 0 V.T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure (V.F N) s
    ∀ i j k : Fin N,i≠j→i≠k→j≠k→∀ srcK : Bool,
    ∀ G : Phase→Phase→Phase→ℝ≥0∞,∀ Q : Phase→Phase→ℝ≥0∞,
    Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2)→Measurable (Function.uncurry Q)→
    ∀ D W R Rw : ℝ≥0∞,
    (∀ i k,∫⁻ j,G i j k ∂μ≤D)→
    (∀ i k,∫⁻ j,G i j k*ENNReal.ofReal ‖rieszKernel V.α (position (if srcK then k else i)-position j)‖ ∂μ≤W)→
    (∀ i,∫⁻ k,Q i k ∂μ≤R)→
    (∀ i,∫⁻ k,Q i k*ENNReal.ofReal ‖rieszKernel V.α (position i-position k)‖ ∂μ≤Rw)→
    let Δ (Z : Config N) := rieszAcceleration V.α Z (if srcK then k else i)-rieszField V.α (V.F N) s (position (Z (if srcK then k else i)))
    (∫⁻ Z : Config N,G (Z i) (Z j) (Z k)*Q (Z i) (Z k)*ENNReal.ofReal ‖Δ Z‖ ∂(Measure.pi fun _ : Fin N=>μ))≤
      ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R)+ (N:ℝ≥0∞)⁻¹*(W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨C,hC,HC⟩ := cut_DA_marked_complement V hm hd hdhalf hαd
  obtain ⟨CE,hCE,HE⟩ := cut_DA_field_bound V hm
  refine ⟨C,CE,hC,hCE,?_⟩
  intro s hs N hN μ i j k hij hik hjk srcK G Q hGm hQm D W R Rw hG hGW hQ hQW Δ
  haveI : IsProbabilityMeasure μ := V.prob N hN s (profileTimeInterval_subset hs)
  let S : Finset (Fin N) := {i,j,k}
  let ρ := Measure.pi fun _ : Fin N=>μ
  let B (Z : Config N) := G (Z i) (Z j) (Z k)*Q (Z i) (Z k)
  let E (Z : Config N) := rieszField V.α (V.F N) s (position (Z (if srcK then k else i)))
  let U (Z : Config N) := (N:ℝ)⁻¹•∑ m∈Finset.univ \ S,(rieszKernel V.α (position (Z (if srcK then k else i))-position (Z m))-E Z)
  let J (Z : Config N) := ENNReal.ofReal ‖rieszKernel V.α (position (Z (if srcK then k else i))-position (Z j))‖
  let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel V.α (position (Z i)-position (Z k))‖
  have hBrow : ∫⁻ Z,B Z ∂ρ≤D*R := mid_N8_marked_coefficient i j k hij hik hjk G Q hGm hQm D R hG hQ
  have hU : ∫⁻ Z,B Z*ENNReal.ofReal ‖U Z‖ ∂ρ≤ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(D*R) :=
    HC s hs N hN i j k hij hik hjk srcK G Q hGm hQm D R hG hQ
  have hJm : Measurable (fun q : Phase×Phase×Phase=>ENNReal.ofReal ‖rieszKernel V.α (position (if srcK then q.2.2 else q.1)-position q.2.1)‖) := by
    have hm : Measurable (fun q : Phase×Phase×Phase=>position (if srcK then q.2.2 else q.1)-position q.2.1) := by
      cases srcK
      · exact measurable_fst.fst.sub measurable_snd.fst.fst
      · exact measurable_snd.snd.fst.sub measurable_snd.fst.fst
    exact ((pr_rieszKernel_measurable V.α).comp hm).norm.ennreal_ofReal
  have hJ : ∫⁻ Z,B Z*J Z ∂ρ≤W*R := by
    have H := mid_N8_marked_coefficient (μ:=μ) i j k hij hik hjk
      (fun i j k=>G i j k*ENNReal.ofReal ‖rieszKernel V.α (position (if srcK then k else i)-position j)‖) Q
      (hGm.mul hJm) hQm W R hGW hQ
    refine le_trans ?_ H
    apply lintegral_mono
    intro Z
    apply le_of_eq
    unfold B J
    cases srcK <;> ac_rfl
  have hKm : Measurable (fun q : Phase×Phase=>ENNReal.ofReal ‖rieszKernel V.α (position q.1-position q.2)‖) :=
    ((pr_rieszKernel_measurable V.α).comp (measurable_fst.fst.sub measurable_snd.fst)).norm.ennreal_ofReal
  have hK : ∫⁻ Z,B Z*K Z ∂ρ≤D*Rw := by
    have H := mid_N8_marked_coefficient (μ:=μ) i j k hij hik hjk G
      (fun i k=>Q i k*ENNReal.ofReal ‖rieszKernel V.α (position i-position k)‖) hGm (hQm.mul hKm) D Rw hG hQW
    simpa only [B,K,mul_assoc] using H
  obtain ⟨hUm,hJm',hKm',hδ⟩ := cut_DA_marked_components V hm hs hN (HE N hN s hs) i j k hij hik hjk srcK
  have hmapG' : Measurable (fun Z : Config N=>(Z i,Z j,Z k)) := (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  have hmapQ' : Measurable (fun Z : Config N=>(Z i,Z k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hBm : Measurable B := by
    change Measurable (((fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) ∘ (fun Z : Config N=>(Z i,Z j,Z k))) *
      (Function.uncurry Q ∘ (fun Z : Config N=>(Z i,Z k))))
    exact (hGm.comp hmapG').mul (hQm.comp hmapQ')
  exact mid_force_lintegral_budget B (fun Z=>ENNReal.ofReal ‖U Z‖) J K (fun Z=>ENNReal.ofReal ‖Δ Z‖)
    hBm hUm.norm.ennreal_ofReal hJm' hKm' _ _ _ _ _ _ hδ hU hJ hK hBrow
end RieszChaos.ProofsB
