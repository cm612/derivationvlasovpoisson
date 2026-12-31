module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.MixJetImpulseDerivativeRows
public import RieszChaos.ProofsB.Cut.MixJetRetainedFirst
public import RieszChaos.ProofsB.Cut.MixJetRetainedSecond
public import RieszChaos.ProofsB.Cut.NineProjection
public import RieszChaos.ProofsB.Cut.NineTransferRow
public import RieszChaos.ProofsB.Mid.MidRetainedT
public import RieszChaos.ProofsB.Mid.MidUniformRawL2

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
set_option synthInstance.maxHeartbeats 380000 in
set_option maxHeartbeats 780000 in
theorem cut_mix_W_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α ≤ 2)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (hda : d ≤ 2-D.α) :
    ∃ C ≥ 0, ∃ C₂ ≥ 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {s : ℝ}, s ∈ Icc 0 D.T →
      ∀ {K : ℝ}, cut_nine_slice (D.F N) s K →
      ∀ {r h c B ν : ℝ}, 0 < r → r ≤ h → h ≤ 1 → 0 < c → c ≤ B → B ≤ 1 → 0 < ν → ν ≤ 1 →
      let p := cut_mix_p D h r N s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
      let R := centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry g) →
      ∀ P G : ℝ, 0 ≤ P → 0 ≤ G →
      rowNorm μ p ≤ ENNReal.ofReal P →
      (∀ i, ∫ j, ‖g i j‖^2 ∂μ ≤ G^2) →
      midRawL2 (D.F N) s (fun X : Config N => -midRetainedTerm p R X) ≤
        Real.sqrt 240 * (C*(K+1)*(shellJ B c+1:ℕ)*P + G*C₂*c^(-(1:ℝ)/2+d)/Real.sqrt N) := by
  obtain ⟨M,hM,HM⟩ := cut_mix_retained_first_row D hm
  obtain ⟨E,hE,HE⟩ := cut_mix_centered_derivative_rows D hm hα2
  obtain ⟨F,hF,HF⟩ := cut_mix_centered_derivative_uniform D hm
  obtain ⟨S,hS,HS⟩ := cut_mix_retained_second_row D hm hd hd' (by linarith)
  refine ⟨3*(M+E),by positivity,Real.sqrt S,Real.sqrt_nonneg _,?_⟩
  intro N hN s hs K L r h c B ν hr hrh hh1 hc hcB hB1 hν hν1 p g R μ hGm P G hP hG hProw hg
  have hN₁ : 1 ≤ N := by omega
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := L.prob
  obtain ⟨hpd,hpm,hgm,P₀,hP₀,hpb,hgb,hgc⟩ :=
    cut_mix_primitive_fixed D hm ha hN hr hrh hh1 hs hGm
  obtain ⟨hRm,hRb,hRc,hRrow⟩ := HM N hN₁ s hs c B ν hc hcB hν
  have hRdm : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => R (q.1.1,v) q.2) q.1.2) := by
    have H := cut_mix_centered_time_derivative_measurable D hm hN₁ hs (L := 1) zero_le_one le_rfl hc hcB hν
    have H' := H.comp (measurable_const.prodMk measurable_id :
      Measurable (fun q : Phase × Phase => ((0:ℝ),q)))
    change Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos =>
      centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+clamp01 1 0) s (q.1.1,v) q.2) q.1.2) at H'
    have he : clamp01 1 0 = 0 := by norm_num [clamp01]
    simpa only [R,he,add_zero] using H'
  have hRd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos => R (x,v) k) := by
    intro v
    simpa only [R,add_zero] using (cut_mix_centered_derivative D hm hN₁ hs (u := 0)
      le_rfl zero_le_one hc hcB hν x v k).differentiableAt
  let Q := 2*c^(-D.α)+F*(c^(-(1+D.α))+ν⁻¹*c^(-D.α))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hRdb (i k : Phase) : ‖fderiv ℝ (fun v : Pos => R (i.1,v) k) i.2‖ ≤ Q := by
    have H' := HF N hN₁ s hs 0 le_rfl zero_le_one c B ν hc hcB hν i.1 i.2 k
    simp only [add_zero] at H'
    exact H'.trans (le_add_of_nonneg_left (by positivity))
  have hP2 := cut_mix_primitive_L2_real μ p hpm hP₀ hP hpb hProw
  let J : ℝ := (shellJ B c+1:ℕ)
  have hJ : 1 ≤ J := by dsimp [J]; exact_mod_cast Nat.succ_pos _
  have hDr (k : Phase) : Integrable (fun i => ‖fderiv ℝ (fun v : Pos => R (i.1,v) k) i.2‖) μ ∧
      (∫ i, ‖fderiv ℝ (fun v : Pos => R (i.1,v) k) i.2‖ ∂μ) ≤ E*J := by
    have H := HE N hN₁ s hs 0 le_rfl zero_le_one c B ν d hc hcB hB1 hν hd hda k
    simp only [zero_mul,zero_add,add_zero] at H
    refine ⟨H.2.1,H.2.2.2.trans ?_⟩
    have h1 := pow_le_one₀ hν.le hν1 (n := 2)
    have h2 : B^(1+d) ≤ 1 := Real.rpow_le_one (hc.le.trans hcB) hB1 (by linarith)
    exact mul_le_of_le_one_right (by positivity) ((mul_le_mul h1 h2 (Real.rpow_nonneg (hc.le.trans hcB) _) zero_le_one).trans_eq (one_mul 1))
  let V := 3*(M+E)*(K+1)*J
  have hV : 0 ≤ V := by have := L.nonneg; dsimp [V]; positivity
  have hW (k : Phase) : (∫ i, |midVelocityTransfer (D.F N) s (fun z => R z k) i| ∂μ) ≤ V := by
    refine (cut_nine_velocity_transfer_row L R hRm hRdm M (E*J) hRrow hDr k).2.trans ?_
    calc
      _ ≤ 3*(K+1)*(M*J+E*J) := by
        have := L.nonneg
        gcongr
        exact le_mul_of_one_le_right hM hJ
      _ = V := by dsimp [V]; ring
  have hProj := cut_nine_vector_i_projection_of_rows L p R hpd hRd hpm hRm hgm hRdm hP₀ hQ hP hV
    hpb (fun i k => (hRb i k).trans (le_add_of_nonneg_right (by positivity))) hgb hRdb hP2 hW
  have hR2 (i : Phase) : (∫ k,‖R i k‖^2 ∂μ) ≤ (Real.sqrt S*c^(-(1:ℝ)/2+d))^2 := by
    have he (k : Phase) : R i k =
        midAnnulusRaw D.α D.χ c B ν i k - midAnnulusMean D.α D.χ c B ν (D.F N) s i := by
      unfold R centredKernel
      rw [mid_N2_raw_eq,cut_mix_N2_mean_eq D hm hN₁ hs' hs' hc hcB hν,
        D.frame.characteristics.identity s hs',D.frame.characteristics.identity s hs']
    simp_rw [he]
    refine (HS N hN₁ s hs' c B ν hc (hcB.trans hB1) hcB hν i).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hS,← Real.rpow_natCast (c^(-(1:ℝ)/2+d)) 2,← Real.rpow_mul hc.le]
    congr 2
    norm_num
    ring
  have hgce (i : Phase) (a : Pos) : (∫ j,g i j a ∂μ) = 0 := by
    have hi : Integrable (g i) μ := (integrable_const P₀).mono'
      (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hgb i))
    have H := (ContinuousLinearMap.apply ℝ ℝ a).integral_comp_comm hi
    change (∫ j,g i j a ∂μ) = (∫ j,g i j ∂μ) a at H
    rw [H,hgc i]
    rfl
  have HT := mid_T_norm_of_rows hN₁ g R hgm hRm hP₀ (by positivity : 0 ≤ 2*c^(-D.α)) hG
    (by positivity : 0 ≤ Real.sqrt S*c^(-(1:ℝ)/2+d)) (mul_nonneg hV hP)
    hgb hRb hgce hRc hg hR2 hProj
  unfold midRetainedTerm midRawL2
  simp only [neg_pow_two]
  refine (Real.sqrt_le_sqrt HT).trans_eq ?_
  have hsum : 0 ≤ V*P+G*Real.sqrt S*c^(-(1:ℝ)/2+d)/Real.sqrt N := by dsimp [V]; positivity
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq]
  · dsimp [V,J]
    ring
  · convert hsum using 1 <;> ring
end RieszChaos.ProofsB
