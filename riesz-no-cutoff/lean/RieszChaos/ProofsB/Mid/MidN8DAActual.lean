module
public import RieszChaos.ProofsB.Mid.MidN8DAAssembly
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
public import RieszChaos.ProofsB.Mid.MidN8DAFromRows
public import RieszChaos.ProofsB.IndDbMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
/-- Complete physical D'A term of N8. Ordinary, mutual-force and
j-force rows are separated so the exact N^(2-d)/3 exponent is retained.
Only the M3 ordinary and weighted g rows remain explicit. -/
theorem mid_N8_DA_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C Cw CF CE : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤Cw ∧ 0≤CF ∧ 0≤CE ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let D1 (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
    let D2 (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
    let Δ (Z : Config N) (i : Fin N) := rieszAcceleration α Z i-rieszField α f s (position (Z i))
    ∀ g : Phase→Phase→(Pos→L[ℝ]ℝ),Measurable (Function.uncurry g)→
    ∀ D W : ℝ≥0∞,
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)→
    (∀ i (x : Pos),∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (x-position j)‖) ∂μ≤W)→
    let R := ENNReal.ofReal (C*(shellJ B c+1 : ℕ)*L^2*B^d)
    let Rw := ENNReal.ofReal (Cw*(shellJ B c+1 : ℕ)*(c^(-ε)*B^(2-α)+ν⁻¹*B^(4-2*α)+L^2*B^d))
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j) (D1 (Z i) (Z k) (Δ Z i)+D2 (Z i) (Z k) (Δ Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤
      2*((N:ℝ≥0∞)*ENNReal.ofReal (CF*(N:ℝ)^(-(1+d)/3))*(D*R)+W*R+D*Rw+ENNReal.ofReal (3*CE)*(D*R)) := by
  obtain ⟨L₀,C,Cw,hL₀,hL₀1,hC,hCw,HR⟩ := mid_N8_impulse_derivative_facts hα hα2 hε hε1 hb hframe hχ
  obtain ⟨CF,CE,hCF,hCE,HF⟩ := mid_N8_DA_from_rows hα hd hdhalf hdα hb hframe
  refine ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,?_⟩
  intro s hs L hL hLL c B ν hc hcB hBL hB2 hν hν1 N hN A μ D1 D2 Δ g hgm D W hD hW R Rw
  have hL1 := hLL.trans hL₀1
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hD1m⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  have hD2m := mid_second_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  let G (i j k : Phase) := ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖
  let Q1 (i k : Phase) := ENNReal.ofReal ‖D1 i k‖
  let Q2 (i k : Phase) := ENNReal.ofReal ‖D2 i k‖
  obtain ⟨hGm,hGr,_,hGWr⟩ := mid_N8_shifted_rows (μ:=μ) (N:=N) α A g hAm hgm D W hD hW
  obtain ⟨_,hQr,hQWr⟩ := HR s hs L hL hLL c B ν d hc hcB hBL hB2 hν hν1 hd hdα
  have hQ1r (i : Phase) : ∫⁻ k,Q1 i k ∂μ≤R := hQr false i
  have hQ2r (i : Phase) : ∫⁻ k,Q2 i k ∂μ≤R := hQr true i
  have hQ1w (i : Phase) : ∫⁻ k,Q1 i k*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw := by
    simp_rw [Q1,←ENNReal.ofReal_mul (norm_nonneg _)]
    exact hQWr false i
  have hQ2w (i : Phase) : ∫⁻ k,Q2 i k*ENNReal.ofReal ‖rieszKernel α (position i-position k)‖ ∂μ≤Rw := by
    simp_rw [Q2,←ENNReal.ofReal_mul (norm_nonneg _)]
    exact hQWr true i
  exact HF s hs' N hN A D1 D2 g hAm hD1m hD2m hgm D W R Rw hD hW hQ1r hQ2r hQ1w hQ2w
end RieszChaos.ProofsB
