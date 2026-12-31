module
public import RieszChaos.ProofsB.Mid.MidN8DAAssembly
public import RieszChaos.ProofsB.Cut.MixDACoefficient
public import RieszChaos.ProofsB.Cut.MixDAMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
/-- Assemble the normalized D'A term with the exact marked force
bound using abstract measurable A and its two derivative rows. -/
theorem cut_DA_from_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-V.α) :
    ∃ CF CE : ℝ,0≤CF ∧ 0≤CE ∧ ∀ s∈Icc 0 V.T,∀ N : ℕ,0<N→
    let μ := vlasovMeasure (V.F N) s
    let Δ (Z : Config N) (i : Fin N) := rieszAcceleration V.α Z i-rieszField V.α (V.F N) s (position (Z i))
    ∀ (A : Phase→Phase→Pos) (D1 D2 : Phase→Phase→(Pos→L[ℝ]Pos)) (g : Phase→Phase→(Pos→L[ℝ]ℝ)),
    Measurable (Function.uncurry A)→Measurable (Function.uncurry D1)→Measurable (Function.uncurry D2)→Measurable (Function.uncurry g)→
    ∀ D W R Rw : ℝ≥0∞,
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)→
    (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel V.α (x-position j)‖) ∂μ≤W)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D1 i k‖ ∂μ≤R)→(∀ i,∫⁻ k,ENNReal.ofReal ‖D2 i k‖ ∂μ≤R)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D1 i k‖*ENNReal.ofReal ‖rieszKernel V.α (position i-position k)‖ ∂μ≤Rw)→
    (∀ i,∫⁻ k,ENNReal.ofReal ‖D2 i k‖*ENNReal.ofReal ‖rieszKernel V.α (position i-position k)‖ ∂μ≤Rw)→
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j) (D1 (Z i) (Z k) (Δ Z i)+D2 (Z i) (Z k) (Δ Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨CF,CE,hCF,hCE,HF⟩ := cut_DA_marked_coefficient V hm hd hdhalf (by linarith)
  refine ⟨CF,CE,hCF,hCE,?_⟩
  intro s hs' N hN μ Δ A D1 D2 g hAm hD1m hD2m hgm D W R Rw hD hW hQ1r hQ2r hQ1w hQ2w
  haveI : IsProbabilityMeasure μ := V.prob N hN s (profileTimeInterval_subset hs')
  let G (i j k : Phase) := ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖
  let Q1 (i k : Phase) := ENNReal.ofReal ‖D1 i k‖
  let Q2 (i k : Phase) := ENNReal.ofReal ‖D2 i k‖
  obtain ⟨hGm,hGr,_,hGWr⟩ := mid_N8_shifted_rows (μ:=μ) (N:=N) V.α A g hAm hgm D W hD hW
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
  have hΔ (i : Fin N) : Measurable (fun Z : Config N=>Δ Z i) :=
    cut_DA_discrepancy_meas V hm hN hs' i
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
