module
public import RieszChaos.ProofsB.Cut.MixShiftN5
public import RieszChaos.ProofsB.Cut.MixShiftDriftCenter
public import RieszChaos.ProofsB.Mid.MidPairSliceCenter
public import RieszChaos.ProofsB.Mid.MidZChordMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped ENNReal Interval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_mix_shift_N5_drift (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {d ε δ₀ : ℝ} (hα2 : D.α ≤ 2) (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α)
    (hε : 0 < ε) (hδ : 0 < δ₀) :
    ∃ L₀ C K CF CI CS CD : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤CF ∧ 0≤CI ∧ 0≤CS ∧ 0≤CD ∧
      ∀ᶠ N : ℕ in atTop, ∀ r h : ℝ,0 < r → r ≤ h → h ≤ 1 → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→B≤L→4*B≤1→0<ν→ν≤1→
      (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*(N:ℝ)^ε*L/(N:ℝ)≤1/4→
      C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-δ₀)→
      let p := micTriDrift D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
      let μ := vlasovMeasure (D.F N) s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j))→
      Measurable (Function.uncurry p)→
      Measurable (Function.uncurry g)→
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ P Q K' G M₂ M₁ : ℝ,0≤P→0≤Q→0≤K'→0≤G→0≤M₂→0≤M₁→
      (∀ i j,‖p i j‖≤P)→(∀ i j,‖g i j‖≤Q)→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M₂^2)→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal M₁)→
      let J : ℝ := shellJ B c
      let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*G*L*J*B^(1+d)+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
      (∫ Z : Fin N→Phase,((N:ℝ)⁻¹*midTripleSum (fun i j k=>p ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-p (Z i) (Z j)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤720*R^2 := by
  obtain ⟨L₀,C,K,CF,CI,CS,CD,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,H⟩ :=
    cut_mix_shift_N5 D hm hα2 hd hdhalf hdα hε hδ
  refine ⟨L₀,C,K,CF,CI,CS,CD,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with N HN hn
  have hN : 0<N := by omega
  intro r h hr hrh hh1 s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 hsmall hsmallL hsmallδ
  have hh : 0<h := hr.trans_le hrh
  have hL1 : L≤1 := hLL.trans hL₀1
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAm := cut_mix_shift_A_meas D hm hN hc hcB hν hL.le hL1 hs
  dsimp only
  have hcenter := cut_mix_shift_drift_center D hm ha hn hr hh hh1 hs
  generalize he : micTriDrift D.T h (shellSymmetrisedKernel D.α D.χ r (D.F N)) D.flow.Φ s = p at *
  intro hp hpm hgm
  intro hgd hDgm P Q K' G M₂ M₁ hP0 hQ hK' hG hM₂ hM₁ hpb hgb hDb hg hD2 hD1
  let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
  let J : ℝ := shellJ B c
  let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*G*L*J*B^(1+d)+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
  have hP (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos=>p (x,v) j) :=
    contDiff_one_iff_fderiv.mpr ⟨hp x j,(hgd x j).continuous⟩
  let Bsup := Q+2*L*c^(-D.α)
  have hBs : 0≤Bsup := by unfold Bsup; positivity
  have hgb' (i j : Phase) : ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤Bsup :=
    (hgb i j).trans (by unfold Bsup; exact le_add_of_nonneg_right (by positivity))
  have hAb (i k : Phase) : ‖A i k‖≤Bsup :=
    (cut_mix_shift_impulse_bound D (N:=N) (s:=s) hL hc hcB hν _ htri i k).trans (by unfold Bsup; exact le_add_of_nonneg_left (by positivity))
  have hR : 0≤R := by unfold R J; positivity [hc.trans_le hcB]
  have hgc (i : Phase) : (∫ j,fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 ∂μ)=0 := by
    simpa using mid_pair_slice_center (μ:=μ) p hpm hcenter false 1 hpb (fun i j=>hp i.1 j) hgm hgb i
  have hrow (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :=
    HN s hs L hL hLL c B ν hc hcB hB4 hν hν1 hsmall hsmallL hsmallδ lam hlam.1 hlam.2 (fun u=>1-u/L) hmtri htri
      (fun i j=>fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2) hgd hgm hDgm Q K' G M₂ M₁ hQ hK' hG hM₂ hM₁ hgb hgc hDb hg hD2 hD1
  have hrow' (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) : (∫ X : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
    fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(lam/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))))^2
    ∂(Measure.pi fun _ : Fin N=>μ))≤(Real.sqrt 720*R)^2 := by
    have H' := hrow lam hlam
    refine H'.trans_eq ?_
    simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤720)]
    rfl
  exact (mid_Z_chord_moment (μ:=μ) hN p A hP hgm hAm hBs (mul_nonneg (Real.sqrt_nonneg _) hR) hgb' hAb hrow').trans_eq
    (by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤720)])
end RieszChaos.ProofsB
