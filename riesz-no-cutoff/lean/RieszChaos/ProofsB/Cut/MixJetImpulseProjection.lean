module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetImpulseFixed
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.NineProjection
public import RieszChaos.ProofsB.Cut.NineTransferRow
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 500000 in
private theorem cut_mix_primitive_L2_real (μ : Measure Phase) [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ) (hpm : Measurable (Function.uncurry p)) {P₀ P : ℝ}
    (hP₀ : 0 ≤ P₀) (hP : 0 ≤ P) (hpb : ∀ i j, |p i j| ≤ P₀)
    (hProw : rowNorm μ p ≤ ENNReal.ofReal P) :
    ∀ i, (∫ j,p i j^2 ∂μ) ≤ P^2 := by
  intro i
  have hpm' : Measurable (p i) := hpm.comp (measurable_prodMk_left (x := i))
  have hI : Integrable (fun j => p i j^2) μ :=
    (integrable_const (P₀^2)).mono' (hpm'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpb i j) 2)
  have hLp : eLpNorm (p i) 2 μ ≤ ENNReal.ofReal P :=
    (le_iSup (fun j => eLpNorm (p j) 2 μ) i).trans hProw
  have H := (mid_real_L2_eq (p i) hpm'.aestronglyMeasurable hI).le.trans
    (ENNReal.toReal_le_of_le_ofReal hP hLp)
  exact (Real.sqrt_le_iff.mp H).2


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 760000 in
theorem cut_mix_impulse_projection (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α ≤ 2)
    {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-D.α) :
    ∃ H C E : ℝ,0<H ∧ H≤1 ∧ 0≤C ∧ 0≤E ∧
    ∀ {N : ℕ},2≤N→∀ {s : ℝ},s∈Icc 0 D.T→∀ {K : ℝ},cut_nine_slice (D.F N) s K→
      ∀ {r h c B ν L : ℝ}, 0 < r → r ≤ h → h ≤ 1 → 0 < c → c ≤ B → B ≤ L →
      4*B ≤ 1 → 0 < ν → ν ≤ 1 → 0 < L → L ≤ H →
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      let p := cut_mix_p D h r N s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry g) →
      ∀ P ≥ 0,rowNorm μ p ≤ ENNReal.ofReal P →
      (∀ k, (∫ i,‖U i k‖^2 ∂μ)≤C*L*(shellJ B c:ℝ)^2*B^(2*d)) ∧
      (∀ i, (∫ k,‖U i k‖^2 ∂μ)≤C*L*(shellJ B c:ℝ)^2*B^(2*d)) ∧
      (∫ q : Phase×Phase,midProjI μ (fun i j k=>g i j (U i k)) q.1 q.2^2 ∂(μ.prod μ)) ≤
        (E*(K+1)*(shellJ B c+1:ℕ)*L^2*B^d*P)^2 := by
  obtain ⟨C,hC,H,hH,hH1,HC⟩ := cut_mix_impulse_norm_rows D hm hα2
  obtain ⟨E,hE,HE⟩ := cut_mix_impulse_derivative_rows D hm hα2
  refine ⟨H,C,3*(C+E),hH,hH1,hC,by positivity,?_⟩
  intro N hN s hs K S r h c B ν L hr hrh hh1 hc hcB hBL hB4 hν hν1 hL hLH w hw hwb p g U μ hgm P hP hProw
  have hn : 1≤N := by omega
  have hL1 := hLH.trans hH1
  let _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨hpd,hpm,hgm,P₀,hP₀,hpb,hgb,_⟩ := cut_mix_primitive_fixed D hm ha hN hr hrh hh1 hs hgm
  obtain ⟨hUd,hUm,hUD,M,hM,hMD⟩ := cut_mix_impulse_fixed D hm hn hs hL hL1 hc hcB hν w hw hwb
  obtain ⟨hU₁,hU₂⟩ := HC N hn s hs L hL hLH c B ν d hc hcB hB4 hν hd hdhalf hdα w hw hwb
  let J : ℝ := shellJ B c+1
  have hJ : 0≤J := by unfold J; positivity
  have hW (k : Phase) : (∫ i,|midVelocityTransfer (D.F N) s (fun z=>U z k) i| ∂μ)≤
      3*(C+E)*(K+1)*J*L^2*B^d := by
    have HD (k : Phase) := HE N hn s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb k
    have HR := cut_nine_velocity_transfer_row S U hUm hUD (C*L*(shellJ B c:ℝ)*B^(1+d))
      (E*J*L^2*B^d) hU₁ (fun k=>⟨(HD k).2.1,by simpa [J] using (HD k).2.2.2⟩)
    refine (HR k).2.trans ?_
    have hRK : 0≤K := S.nonneg
    have hB := hc.trans_le hcB
    have hBL' : C*L*(shellJ B c:ℝ)*B^(1+d) ≤ C*J*L^2*B^d := by
      rw [Real.rpow_add hB,Real.rpow_one]
      calc
        _ = C*L*(shellJ B c:ℝ)*B*B^d := by ring
        _ ≤ C*L*J*L*B^d := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
        _ = _ := by ring
    calc
      _ ≤ 3*(K+1)*(C*J*L^2*B^d+E*J*L^2*B^d) := by gcongr
      _ = _ := by ring
  have hb : ∀ i k,‖U i k‖≤2*L*c^(-D.α) := by
    intro i k
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u=>w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k)
      (C := 2*c^(-D.α)) (a := 0) (b := L)
    refine (h ?_).trans_eq (by rw [sub_zero,abs_of_pos hL]; ring)
    intro u hu
    rw [uIoc_of_le hL.le] at hu
    let R := rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s
    have hR := norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s
    have hm' : ‖∫ y,R i y ∂μ‖ ≤ c^(-D.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _=>norm_nonneg _)
          (integrable_const _) (ae_of_all _ (hR i)))
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans
      ((norm_sub_le _ _).trans ((add_le_add (hR i k) hm').trans_eq (by ring)))
  let Q := M+2*L*c^(-D.α)
  have hQ : 0≤Q := by unfold Q; positivity
  have hR : 0≤3*(C+E)*(K+1)*J*L^2*B^d := by
    have hK : 0≤K := S.nonneg
    have hB := hc.trans_le hcB
    positivity
  have H := cut_nine_vector_i_projection_of_rows S p U hpd hUd hpm hUm hgm hUD
    hP₀ hQ hP hR hpb (fun i k=>(hb i k).trans (le_add_of_nonneg_left hM))
    hgb (fun i k=>(hMD i k).trans (le_add_of_nonneg_right (by positivity)))
    (cut_mix_primitive_L2_real μ p hpm hP₀ hP hpb hProw) hW
  exact ⟨fun k=>(hU₂ k).2.2.2,fun i=>(hU₂ i).2.2.1,by simpa [J] using H⟩

end RieszChaos.ProofsB
