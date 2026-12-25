module
public import RieszChaos.ProofsB.Mid.MidN8DAAssembly
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
public import RieszChaos.ProofsB.Mid.MidN8MarkedForceCoefficient
public import RieszChaos.ProofsB.IndDbMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
/-- Assemble the normalized D'A term with the exact marked force
bound using abstract measurable A and its two derivative rows. -/
theorem mid_N8_DA_from_rows {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ CF CE : ℝ,0≤CF ∧ 0≤CE ∧ ∀ s∈profileTimeInterval T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure f s
    let Δ (Z : Config N) (i : Fin N) := rieszAcceleration α Z i-rieszField α f s (position (Z i))
    ∀ (A : Phase→Phase→Pos) (D1 D2 : Phase→Phase→(Pos→L[ℝ]Pos)) (g : Phase→Phase→(Pos→L[ℝ]ℝ)),
    Measurable (Function.uncurry A)→Measurable (Function.uncurry D1)→Measurable (Function.uncurry D2)→Measurable (Function.uncurry g)→
    ∀ D W R Rw : ℝ≥0∞,
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)→
    (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (x-position j)‖) ∂μ≤W)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D1 i k‖ ∂μ≤R)→(∀ i,∫⁻ k,ENNReal.ofReal ‖D2 i k‖ ∂μ≤R)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D1 i k‖*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D2 i k‖*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw)→
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j) (D1 (Z i) (Z k) (Δ Z i)+D2 (Z i) (Z k) (Δ Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨CF,CE,hCF,hCE,HF⟩ := mid_N8_marked_force_coefficient hα.1 hd hdhalf (by linarith) hb hframe
  refine ⟨CF,CE,hCF,hCE,?_⟩
  intro s hs' N hN μ Δ A D1 D2 g hAm hD1m hD2m hgm D W R Rw hD hW hQ1r hQ2r hQ1w hQ2w
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  let G (i j k : Phase) := ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖
  let Q1 (i k : Phase) := ENNReal.ofReal ‖D1 i k‖
  let Q2 (i k : Phase) := ENNReal.ofReal ‖D2 i k‖
  obtain ⟨hGm,hGr,_,hGWr⟩ := mid_N8_shifted_rows (μ:=μ) (N:=N) α A g hAm hgm D W hD hW
  let g' (i j k : Fin N) (Z : Config N) := g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)
  have hg'm (i j k : Fin N) : Measurable (g' i j k) := by
    have hmap : Measurable (fun Z : Config N=>(Z i,Z k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have hA' : Measurable (fun Z : Config N=>A (Z i) (Z k)) := by
      change Measurable ((fun q : Phase×Phase=>A q.1 q.2) ∘ (fun Z : Config N=>(Z i,Z k)))
      exact hAm.comp hmap
    have hsh : Measurable (fun Z : Config N=>((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k))) :=
      ((measurable_pi_apply i).fst).prodMk ((measurable_pi_apply i).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul hA'))
    exact hgm.comp (hsh.prodMk (measurable_pi_apply j))
  have hD1' (i k : Fin N) : Measurable (fun Z : Config N=>D1 (Z i) (Z k)) := by
    change Measurable (Function.uncurry D1 ∘ (fun Z : Config N=>(Z i,Z k)))
    exact hD1m.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hD2' (i k : Fin N) : Measurable (fun Z : Config N=>D2 (Z i) (Z k)) := by
    change Measurable (Function.uncurry D2 ∘ (fun Z : Config N=>(Z i,Z k)))
    exact hD2m.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hΔ (i : Fin N) : Measurable (fun Z : Config N=>Δ Z i) := by
    have hacc : Measurable (fun Z : Config N=>rieszAcceleration α Z i) := by
      unfold rieszAcceleration
      change Measurable ((N:ℝ)⁻¹ • (fun Z : Config N=>∑ j∈Finset.univ.erase i,
        rieszKernel α (position (Z i)-position (Z j))))
      apply Measurable.const_smul
      exact Finset.measurable_sum _ (fun j _=>(pr_rieszKernel_measurable α).comp
        ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst))
    exact hacc.sub ((inddb_rieszField_meas hα hb hframe hs').comp (measurable_pi_apply i).fst)
  let R0 := ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+(N:ℝ≥0∞)⁻¹*(W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R))
  have h1 (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :=
    HF s hs' N hN i j k hij hik hjk false G Q1 hGm hD1m.norm.ennreal_ofReal D W R Rw hGr (hGWr false) hQ1r hQ1w
  have h2 (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :=
    HF s hs' N hN i j k hij hik hjk true G Q2 hGm hD2m.norm.ennreal_ofReal D W R Rw hGr (hGWr true) hQ2r hQ2w
  have H := mid_N8_DA_assembly hN g' (fun i k Z=>D1 (Z i) (Z k)) (fun i k Z=>D2 (Z i) (Z k))
    (fun i Z=>Δ Z i) hg'm hD1' hD2' hΔ R0 R0 h1 h2
  refine H.trans_eq ?_
  unfold R0
  rw [←two_mul,←mul_assoc,mul_comm (N:ℝ≥0∞) 2,mul_assoc]
  congr 1
  simp only [mul_add,←mul_assoc,ENNReal.mul_inv_cancel (by positivity : (N:ℝ≥0∞)≠0) (by finiteness : (N:ℝ≥0∞)≠⊤),one_mul]
  simp only [add_assoc,add_left_comm,add_comm,mul_assoc,mul_left_comm,mul_comm]
end RieszChaos.ProofsB
