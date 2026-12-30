module

public import RieszChaos.ProofsB.Mid.MidEnlargedImpulseL1
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulseL2
public import RieszChaos.ProofsB.Mid.MidBallImpulseMeas
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulseSymm
public import RieszChaos.ProofsB.Mid.MidShiftedImpulseDomination

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- The centered majorant used in the common shift. The scale of
the added centering is independently uniform in the phase marks. -/
noncomputable def midCenteredMajorant (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L B c d C₀ : ℝ) (p z : Phase) : ℝ :=
  midEnlargedImpulse α Φ s L B c p z+C₀*L*(shellJ B c : ℝ)*B^(1+d)

/-- All three manuscript row estimates for the same physical
centered enlarged majorant. The arbitrary initial force center
is retained, and symmetry supplies the opposite orientation. -/
theorem mid_centered_majorant_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {C₀ : ℝ} (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ B c d : ℝ,0<c→c≤B→4*B≤1→0≤d→d<1/2→α≤2-d→
        let M := midCenteredMajorant α Φ s L B c d C₀
        let μ := vlasovMeasure f s
        Measurable (Function.uncurry M) ∧
        (∀ p z, M p z=M z p ∧ 0≤M p z) ∧
        (∀ p,Integrable (M p) μ ∧ ∫ z,M p z ∂μ≤C*L*(shellJ B c : ℝ)*B^(1+d)) ∧
        (∀ p,Integrable (fun z=>M p z^2) μ ∧ ∫ z,M p z^2 ∂μ≤C*L*(shellJ B c : ℝ)^2*B^(2*d)) ∧
        (∀ p ζ,Integrable (fun z=>‖rieszKernel α (ζ-position z)‖*M p z) μ ∧
          ∫ z,‖rieszKernel α (ζ-position z)‖*M p z ∂μ≤C*(shellJ B c : ℝ)*B^(2*d)) := by
  obtain ⟨C1,hC1,H1⟩ := mid_enlarged_impulse_L1 hα2 hbase hframe
  obtain ⟨C2,hC2,u2,hu2,hu21,H2⟩ := mid_enlarged_impulse_L2 hα2 hbase hframe
  obtain ⟨Cw,hCw,uw,huw,huw1,Hw⟩ := mid_enlarged_impulse_weighted hα hα2 hbase hframe
  obtain ⟨Ck,hCk,Hk⟩ := inddb_mu_kernel_unif hα hbase hframe
  let C := max (C1+C₀) (max (2*(C2+C₀^2)) (Cw+Ck*C₀))
  have hC : 0≤C := (add_nonneg hC1 hC₀).trans (le_max_left _ _)
  let u₀ := min u2 uw
  have hu₀ : 0<u₀ := lt_min hu2 huw
  have hu₁ : u₀≤1 := (min_le_left _ _).trans hu21
  refine ⟨C,hC,u₀,hu₀,hu₁,?_⟩
  intro s hs L hL hL0 B c d hc hcB hB4 hd hd2 hdα M μ
  have hB : 0<B := hc.trans_le hcB
  have hB1 : B≤1 := by linarith
  have hL1 : L≤1 := hL0.trans hu₁
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hμ1 : μ.real univ=1 := by simp [measureReal_def]
  let J : ℝ := shellJ B c
  let A := midEnlargedImpulse α Φ s L B c
  let b := C₀*L*J*B^(1+d)
  have hJ : 0≤J := by unfold J; positivity
  have hb : 0≤b := by unfold b; positivity
  have hM (p z : Phase) : M p z=A p z+b := rfl
  have hpow1 : B^(3-α)≤B^(1+d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpow2 : B^(4-2*α)≤B^(2*d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpowb : B^(1+d)≤B^(2*d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpowb2 : (B^(1+d))^2≤B^(2*d) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hB.le]
    exact Real.rpow_le_rpow_of_exponent_ge hB hB1 (by norm_num; linarith)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (mid_enlarged_impulse_joint_measurable hframe hs hL.le hL1 (α:=α) (B:=B) (c:=c)).add measurable_const
  · intro p z
    obtain ⟨he,h0⟩ := mid_enlarged_impulse_symm_nonneg α Φ s L B c hL.le hB p z
    simp_rw [hM]
    exact ⟨congrArg (·+b) he,add_nonneg h0 hb⟩
  · intro p
    obtain ⟨hI,hR⟩ := H1 s hs L hL hL1 B c hc hcB hB4 p
    simp_rw [hM]
    refine ⟨hI.add (integrable_const _),?_⟩
    rw [integral_add hI (integrable_const _),integral_const]
    have hm1 : (vlasovMeasure f s).real univ=1 := hμ1
    simp only [hm1,hμ1,one_smul]
    have H := hR.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity : 0≤C1*L*J))
    change (∫ z,A p z ∂μ)+b≤C*L*J*B^(1+d)
    calc _ ≤ C1*L*J*B^(1+d)+C₀*L*J*B^(1+d) := add_le_add H le_rfl
      _ = (C1+C₀)*L*J*B^(1+d) := by ring
      _ ≤ C*L*J*B^(1+d) := by gcongr; exact le_max_left _ _
  · intro p
    obtain ⟨hI,hR⟩ := H2 s hs L hL (hL0.trans (min_le_left _ _)) B c hc hcB hB4 p
    have hAm : AEStronglyMeasurable (A p) μ := by
      refine hI.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr (ae_of_all _ fun z=>?_ )
      exact Real.sqrt_sq (mid_enlarged_impulse_symm_nonneg α Φ s L B c hL.le hB p z).2
    have hcomp (z : Phase) : (M p z)^2≤2*((A p z)^2+b^2) := by rw [hM]; nlinarith [sq_nonneg (A p z-b)]
    have hcompI : Integrable (fun z=>2*((A p z)^2+b^2)) μ :=
      (hI.add (integrable_const _)).const_mul _
    have hMI : Integrable (fun z=>M p z^2) μ :=
      hcompI.mono' ((hAm.add aestronglyMeasurable_const).pow 2) (ae_of_all _ fun z=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hcomp z)
    refine ⟨hMI,?_⟩
    have H := integral_mono hMI hcompI hcomp
    rw [integral_const_mul,integral_add hI (integrable_const _),integral_const] at H
    have hm1 : (vlasovMeasure f s).real univ=1 := hμ1
    simp only [hm1,hμ1,one_smul] at H
    have hA2 := hR.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0≤C2*L*J^2))
    have hb2 : b^2≤C₀^2*L*J^2*B^(2*d) := by
      have hL2 : L^2≤L := by nlinarith
      unfold b
      simp only [mul_pow]
      gcongr
    calc _ ≤ 2*((∫ z,A p z^2 ∂μ)+b^2) := H
      _ ≤ 2*(C2*L*J^2*B^(2*d)+C₀^2*L*J^2*B^(2*d)) := by gcongr
      _ = 2*(C2+C₀^2)*L*J^2*B^(2*d) := by ring
      _ ≤ C*L*J^2*B^(2*d) := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · intro p ζ
    let K (z : Phase) := ‖rieszKernel α (ζ-position z)‖
    have hKm : Measurable K :=
      ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
    have hKI : Integrable K μ := by
      refine ⟨hKm.aestronglyMeasurable,?_⟩
      unfold HasFiniteIntegral
      simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
      exact (Hk s hs' ζ).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨hI,hR⟩ := Hw s hs L hL (hL0.trans (min_le_right _ _)) B c hc hcB hB4 ζ p
    have he (z : Phase) : K z*M p z=K z*A p z+b*K z := by rw [hM]; ring
    change Integrable (fun z=>K z*M p z) μ ∧ (∫ z,K z*M p z ∂μ)≤C*J*B^(2*d)
    simp_rw [he]
    refine ⟨hI.add (hKI.const_mul _),?_⟩
    rw [integral_add hI (hKI.const_mul _),integral_const_mul]
    have hkR : ∫ z,K z ∂μ≤Ck := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z=>norm_nonneg _) hKI.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hCk (Hk s hs' ζ)
    have hAR := hR.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0≤Cw*J))
    have hbR : b*Ck≤Ck*C₀*J*B^(2*d) := by
      unfold b
      calc C₀*L*J*B^(1+d)*Ck = Ck*C₀*J*(L*B^(1+d)) := by ring
        _ ≤ Ck*C₀*J*B^(2*d) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.rpow_nonneg hB.le _) hL1).trans hpowb) (by positivity)
    calc _ ≤ Cw*J*B^(2*d)+b*Ck := add_le_add hAR (mul_le_mul_of_nonneg_left hkR hb)
      _ ≤ Cw*J*B^(2*d)+Ck*C₀*J*B^(2*d) := add_le_add_right hbR _
      _ = (Cw+Ck*C₀)*J*B^(2*d) := by ring
      _ ≤ C*J*B^(2*d) := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

end RieszChaos.ProofsB
