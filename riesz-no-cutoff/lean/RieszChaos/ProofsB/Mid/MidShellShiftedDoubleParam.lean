module

public import RieszChaos.ProofsB.Mid.MidShiftedDifferenceDouble
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Actual double common-translation projection for the shifted
primitive derivative and true λ A/N offset. Both measure cost and
translated majorant come from synchronized N3. The only remaining
input is the M3 first Hessian row in i and its legitimacy regularity. -/
theorem mid_shell_shifted_double_param {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (h : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K C' : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤C' ∧
      ∀ r b : ℝ,0 < r → 0 < b → b≤1 →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→
      C*L/(N:ℝ)≤1/4→∀ lam : ℝ,0≤lam→lam≤1→∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      let p := shlP T b α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let A := n2A α f χ B c ν L s Φ
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
      ∀ K' P : ℝ,0≤K'→0≤P→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤K')→
      (∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal P)→
      let V (i j k : Phase) := (g (i.1,i.2+(lam/(N:ℝ))•A i k) j-g i j) (U i k)
      (∫ j,midProjIK μ V j^2 ∂μ)≤(C'*L*(shellJ B c:ℝ)^2*B^(2*d)*P/N)^2 := by
  obtain ⟨L₀,C,K,E,C₀,C₂,hL₀,hL₀1,hC,hK,hE,hC₀,hC₂,H⟩ := mid_physical_common_majorant hα hα2 hd hdhalf hdα h hframe hχ
  obtain ⟨Cs,hCs,HS⟩ := mid_impulse_uniform hα.1 h.toBaseProfile hframe hχ
  refine ⟨L₀,C,K,E*C₂,hL₀,hL₀1,hC,hK,by positivity,?_⟩
  intro r b hr hb hb1 s hs L hL hLL c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL lam hlam hlam1 w hw hwb
  have hL1 : L≤1 := hLL.trans hL₀1
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := h.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα h.toBaseProfile hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HP s hs b hb hb1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    exact ⟨by have H := (div_le_one hL).mpr hu.2; linarith,by have H := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 h.toBaseProfile hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 h.toBaseProfile hframe hχ hs hL hL1 hc hcB hν w hw hwb
  obtain ⟨hMm,hM0,hM2,Hshift⟩ := H s hs L hL hLL c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL
  dsimp only
  generalize hpEq : shlP T b α χ r f Φ s = p at *
  intro hgd hDgm K' P hK' hP hDb hDr
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A α f χ B c ν L s Φ
  let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  let M (q : Phase×Phase) := midCenteredMajorant α Φ s L B c d C₀ q.1 q.2
  let R := C₂*L*(shellJ B c:ℝ)^2*B^(2*d)
  let G := Cp*b+2*L*c^(-α)
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hG : 0≤G := by unfold G; positivity
  have hgb' (i j : Phase) : ‖g i j‖≤G := (hgb i j).trans (by unfold G; exact le_add_of_nonneg_right (by positivity))
  have hUb (i k : Phase) : ‖U i k‖≤G :=
    (HS s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1.trans (by unfold G; exact le_add_of_nonneg_left (by positivity))
  have hMrow (i : Phase) : ∫⁻ k,ENNReal.ofReal (M (i,k)^2) ∂μ≤ENNReal.ofReal R := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hM2 i).1 (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hM2 i).2
  have hcost (l : ℝ) (hl : l∈Icc (0:ℝ) 1) := (Hshift l hl.1 hl.2).2.1
  have hmajor (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (q : Phase×Phase) :
      ‖A q.1 q.2‖*‖U q.1 q.2‖≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2 := by
    have hA := (Hshift l hl.1 hl.2).2.2 (fun u=>1-u/L) htri q
    have hU := (Hshift l hl.1 hl.2).2.2 w hwb q
    exact (mul_le_mul hA hU (norm_nonneg _) ((norm_nonneg _).trans hA)).trans_eq (by ring)
  let A' (i k : Phase) := lam • A i k
  have hA'm : Measurable (Function.uncurry A') := (measurable_const (a:=lam)).smul hAm
  have he (l : ℝ) (i k : Phase) : (l/(N:ℝ))•A' i k=((l*lam)/(N:ℝ))•A i k := by
    unfold A'
    rw [smul_smul]
    congr 1
    ring
  have hlm (l : ℝ) (hl : l∈Icc (0:ℝ) 1) : l*lam∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hl.1 hlam,(mul_le_of_le_one_right hl.1 hlam1).trans hl.2⟩
  have hcost' (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (H : Phase×Phase→ℝ≥0∞) (hH : Measurable H) :
      (∫⁻ q,H ((q.1.1,q.1.2+(l/(N:ℝ))•A' q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A' q.1 q.2)) ∂(μ.prod μ))≤ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ)) := by
    simp_rw [he]
    exact hcost (l*lam) (hlm l hl) H hH
  have hmajor' (l : ℝ) (hl : l∈Icc (0:ℝ) 1) (q : Phase×Phase) :
      ‖A' q.1 q.2‖*‖U q.1 q.2‖≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A' q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A' q.1 q.2)))^2 := by
    simp_rw [he]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hmajor (l*lam) (hlm l hl) q)
    unfold A'
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
    exact mul_le_of_le_one_left (norm_nonneg _) hlam1
  have H' := mid_shifted_difference_double_of_majorant (μ:=μ) g A' U hgd hgm hA'm hUm hDgm hN hK' hG hE.le hR hP hgb' hUb hDb hDr M hMm (fun q=>hM0 q.1 q.2) hMrow hcost' hmajor'
  have he' (i k : Phase) : (N:ℝ)⁻¹•A' i k=(lam/(N:ℝ))•A i k := by unfold A'; rw [smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [he'] at H'
  exact H'.trans_eq (by unfold R; ring)

end RieszChaos.ProofsB
