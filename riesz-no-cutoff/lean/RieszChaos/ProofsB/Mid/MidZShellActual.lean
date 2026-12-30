module

public import RieszChaos.ProofsB.Mid.MidN4ShellActualParam
public import RieszChaos.ProofsB.Mid.MidZChordMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Actual raw Z second moment via the uniform translated chord. All physical shift, kernel, measure, centering, and N2
row inputs are discharged. The three quantitative M3 rows G, M₂, M₁
remain explicit, as mandated by team ownership. -/
theorem mid_Z_shell_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ L₀ C K CF CI CS CD : ℝ,0<h₀ ∧ 0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤CF ∧ 0≤CI ∧ 0≤CS ∧ 0≤CD ∧
      ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→B≤L→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→C*L/(N:ℝ)≤1/4→
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ K' G M₂ M₁ : ℝ,0≤K'→0≤G→0≤M₂→0≤M₁→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      (∀ i : Phase,∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ≤M₂^2)→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal M₁)→
      let J : ℝ := shellJ B c
      let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*(J+1)*L^2*B^d*Real.sqrt h*r^d+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
      (∫ Z : Fin N→Phase,((N:ℝ)⁻¹*midTripleSum (fun i j k=>p ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-p (Z i) (Z j)))^2
        ∂(Measure.pi fun _ : Fin N=>μ))≤720*R^2 := by
  obtain ⟨h₀,L₀,C,K,CF,CI,CS,CD,hh₀,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,H⟩ :=
    mid_N4_shell_actual_param hα hα2 hd hdhalf hdα hbase hframe hχ
  obtain ⟨Ksup,hKsup,HS⟩ := mid_impulse_uniform hα.1 hbase.toBaseProfile hframe hχ
  refine ⟨min h₀ 1,L₀,C,K,CF,CI,CS,CD,lt_min hh₀ zero_lt_one,hL₀,hL₀1,hC,hK,hCF,hCI,hCS,hCD,?_⟩
  intro r h hr hrh hhh s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 N hN hsmall hsmallL
  have hh : 0<h := hr.trans_le hrh
  have hL1 : L≤1 := hLL.trans hL₀1
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hbase.toBaseProfile hframe hχ hr
  have hhh' : h≤1 := hhh.trans (min_le_right _ _)
  obtain ⟨hp,hpm,hgm,hgb⟩ := HP s hs h hh hhh'
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc (hc.trans_le hcB) hν
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  intro hgd hDgm K' G M₂ M₁ hK' hG hM₂ hM₁ hDb hg hD2 hD1
  let A := n2A α f χ B c ν L s Φ
  let J : ℝ := shellJ B c
  let R := CF*G*Real.sqrt L*J*B^d/Real.sqrt N+CI*(J+1)*L^2*B^d*Real.sqrt h*r^d+
        CS*L*J^2*B^(2*d)*M₂/N+Real.sqrt N*(CD*L*J^2*B^(2*d)*M₁/N)
  have hP (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos=>p (x,v) j) :=
    contDiff_one_iff_fderiv.mpr ⟨hp x j,(hgd x j).continuous⟩
  let Bsup := Cp*h+2*L*c^(-α)
  have hBs : 0≤Bsup := by unfold Bsup; positivity
  have hgb' (i j : Phase) : ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤Bsup :=
    (hgb i j).trans (by unfold Bsup; exact le_add_of_nonneg_right (by positivity))
  have hAb (i k : Phase) : ‖A i k‖≤Bsup :=
    (HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1.trans (by unfold Bsup; exact le_add_of_nonneg_left (by positivity))
  have hR : 0≤R := by unfold R J; positivity [hc.trans_le hcB]
  have hrow (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :=
    H r h hr hrh (hhh.trans (min_le_left _ _)) s hs L hL hLL c B ν hc hcB hBL hB4 hν hν1 N hN hsmall hsmallL lam hlam.1 hlam.2 true
  have hrow' (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) : (∫ X : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
    fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(lam/(N:ℝ))•A (X i) (X k)) (A (X i) (X k))))^2
    ∂(Measure.pi fun _ : Fin N=>μ))≤(Real.sqrt 720*R)^2 := by
    have H' := hrow lam hlam
    rw [he] at H'
    have H'' := H' hgd hDgm K' G M₂ M₁ hK' hG hM₂ hM₁ hDb hg hD2 hD1
    refine H''.trans_eq ?_
    simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤720)]
    rfl
  exact (mid_Z_chord_moment (μ:=μ) hN p A hP hgm hAm hBs (mul_nonneg (Real.sqrt_nonneg _) hR) hgb' hAb hrow').trans_eq
    (by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤720)])
end RieszChaos.ProofsB
