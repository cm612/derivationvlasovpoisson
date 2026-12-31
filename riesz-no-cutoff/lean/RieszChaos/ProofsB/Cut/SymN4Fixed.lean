module
public import RieszChaos.ProofsB.Mid.MidL1Assembly

public import RieszChaos.ProofsB.Cut.MixJetShiftedProjection
public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Mid.MidActualIProjection
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Cut.MixJetImpulseCentring
public import RieszChaos.ProofsB.Cut.MixJetCommonShift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 500000 in
private theorem cut_sym_N4_p_row (μ : Measure Phase) [IsProbabilityMeasure μ]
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
set_option maxHeartbeats 750000 in
theorem cut_sym_N4_fixed (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤0) :
    ∃ H C E : ℝ,0<H ∧ H≤1 ∧ 0≤C ∧ 0≤E ∧
    ∀ {N : ℕ},2≤N→∀ {s : ℝ},s∈Icc 0 D.T→
      ∀ {r h c B ν L : ℝ}, 0 < r → r ≤ h → h ≤ 1 → 0 < c → c ≤ B → B ≤ L →
      4*B ≤ 1 → 0 < ν → ν ≤ 1 → 0 < L → L ≤ H →
      let p := cut_sym_p D R₀ N r h s
      let g := midPrimitiveG p
      let A := n2A 2 D.g D.χ B c ν L s D.flow.Φ
      let μ := vlasovMeasure D.g s
      ∀ P G M₂ M₁ Q A₀ C₀ C₂ E₀ : ℝ,
        0≤P→0≤G→0≤M₂→0≤M₁→0≤Q→0≤A₀→0≤C₂→0≤E₀→
        rowNorm μ p ≤ ENNReal.ofReal P →
        Measurable (Function.uncurry g) →
        (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) →
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2) →
        (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q) →
        (∀ i,(∫ j,‖g i j‖^2 ∂μ)≤G^2) →
        (∀ i : Phase,(∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ)≤M₂^2) →
        (∀ j : Phase,(∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ)≤ENNReal.ofReal M₁) →
        Measurable (Function.uncurry A) → (∀ i k,‖A i k‖≤A₀) →
        let M := midCenteredMajorant 2 D.flow.Φ s L B c d C₀
        Measurable (Function.uncurry M) → (∀ i k,0≤M i k) →
        (∀ i,Integrable (fun k=>M i k^2) μ ∧
          (∫ k,M i k^2 ∂μ)≤C₂*L*(shellJ B c:ℝ)^2*B^(2*d)) →
        (∀ lam∈Icc (0:ℝ) 1,
          let δ : Phase×Phase→Pos := fun q=>(lam/(N:ℝ)) • A q.1 q.2
          let Tshift (q : Phase×Phase) := ((q.1.1,q.1.2+δ q),(q.2.1,q.2.2+δ q))
          (∀ F : Phase×Phase→ℝ≥0∞,Measurable F→
            (∫⁻ q,F (Tshift q) ∂(μ.prod μ))≤ENNReal.ofReal E₀*(∫⁻ q,F q ∂(μ.prod μ))) ∧
          (∀ w : ℝ→ℝ,(∀ u∈Icc 0 L,|w u|≤1)→∀ q : Phase×Phase,
            ‖∫ u in (0:ℝ)..L,w u • centredKernel 2 D.g D.χ B c ν D.flow.Φ (s+u) s q.1 q.2‖≤
              M (Tshift q).1 (Tshift q).2)) →
        ∀ w : ℝ→ℝ, Measurable w → (∀ u∈Icc 0 L,|w u|≤1) →
        (w = (fun u => 1-u/L) ∨ w = (fun _ => 1)) →
        ∀ U₀ ≥ 0,
        let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel 2 D.g D.χ B c ν D.flow.Φ (s+u) s i k
        (∀ i k,‖U i k‖≤U₀) →
        let R := (C+C₂)*L*(shellJ B c:ℝ)^2*B^(2*d)
        let I := E*(shellJ B c+1:ℕ)*L^2*B^d*P
        ∀ lam∈Icc (0:ℝ) 1,
        midRawL2 D.g s (fun X : Config N =>
          ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
            g ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (U (X i) (X k)))) ≤
          Real.sqrt 720*(G*Real.sqrt R/Real.sqrt N+I+R*M₂/N+Real.sqrt N*(E₀*R*M₁/N)) := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hd' : d ≤ 2-(2:ℝ) := by simpa using hdα
  obtain ⟨E,hE,HI⟩ := mid_actual_i_projection hα le_rfl hsy.base hsy.frame D.hχ
  obtain ⟨C,hC,H,hH,hH1,HA⟩ := mid_impulse_second_row hα le_rfl hsy.base hsy.frame
  refine ⟨H,C^2,E,hH,hH1,sq_nonneg _,hE,?_⟩
  intro N hN s hs r h c B ν L hr hrh hh1 hc hcB hBL hB4 hν hν1 hL hLH p g A μ
    P G M₂ M₁ Q A₀ C₀ C₂ E₀ hP hG hM₂ hM₁ hQ hA₀ hC₂ hE₀ hp hgm hgd hDgm hDb hG2 hD2 hD1
    hAm hAb M hMm hM0 hM2 Hshift w hwm hwb hwcase U₀ hU₀ U hUb R I lam hlam
  have hn0 : 0<N := by omega
  have hL1 := hLH.trans hH1
  let _ : IsProbabilityMeasure μ := hsy.base.isProbabilityMeasure_vlasovMeasure hsy.frame (profileTimeInterval_subset hs)
  obtain ⟨hpd,hpm,_,_,⟨P₀,hP₀,hpb,hgb⟩,hgc,_⟩ := hfixed N r h s hr (hr.trans_le hrh) hh1 hs
  have hB := hc.trans_le hcB
  have hR : 0≤R := by unfold R; positivity
  have hI : 0≤I := by unfold I; positivity
  let w₀ : ℝ→ℝ := fun u=>1-u/L
  have hw₀ : Measurable w₀ := (continuous_const.sub (continuous_id.div_const L)).measurable
  have hw₀b (u : ℝ) (hu : u∈Icc 0 L) : |w₀ u|≤1 := by
    have h0 := div_nonneg hu.1 hL.le
    have h1 := (div_le_one hL).mpr hu.2
    dsimp [w₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hR' : C^2*L*(shellJ B c:ℝ)^2*B^(2*d)≤R := by
    unfold R
    gcongr <;> try positivity
    exact le_add_of_nonneg_right hC₂
  have hRA := HA s hs L hL hLH c B ν d hc hcB hB4 hν hd hdhalf hd' D.χ D.hχ w₀ hw₀ hw₀b
  have hRU := HA s hs L hL hLH c B ν d hc hcB hB4 hν hd hdhalf hd' D.χ D.hχ w hwm hwb
  have hprojection :=
    HI s hs L hL hL1 c B ν d hc hcB hBL (by linarith) hν hν1 hd hdhalf hd'
      p hpd hpm hgm P₀ P hP₀ hP hpb hgb (cut_sym_N4_p_row μ p hpm hP₀ hP hpb hp)
  have hUp : (∫ q : Phase × Phase,midProjI μ (fun i j k => g i j (U i k)) q.1 q.2^2
      ∂(μ.prod μ)) ≤ I^2 := by
    rcases hwcase with he | he
    · have hUe : U = A := by simp only [U,he,A]; rfl
      rw [hUe]
      exact hprojection.1
    · have hUe : U = n2LU 2 D.g D.χ B c ν L s D.flow.Φ := by
        simp only [U,he,one_smul]; rfl
      rw [hUe]
      exact hprojection.2
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ
    hs hL hL1 hc hcB hν w hwm hwb
  have hUc := mid_impulse_center_exact (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ
    hs hL hL1 hc hcB hν w hwm hwb
  have hRpow : (C*Real.sqrt L*(shellJ B c:ℝ)*B^d)^2 = C^2*L*(shellJ B c:ℝ)^2*B^(2*d) := by
    have he : (B^d)^2 = B^(2*d) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]
      congr 1
      ring
    simp only [mul_pow,he,Real.sq_sqrt hL.le]
  let B₀ := P₀+A₀+U₀
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  have hMr (i : Phase) : (∫⁻ k,ENNReal.ofReal (M i k^2) ∂μ)≤ENNReal.ofReal R := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hM2 i).1 (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal ((hM2 i).2.trans (by
      unfold R
      gcongr <;> try positivity
      exact le_add_of_nonneg_left (sq_nonneg C)))
  have H := cut_mix_shifted_projection (μ:=μ) hn0 g A U hgm hAm hUm hgd hDgm
    hQ hB₀ (hE₀) hR hG hI hM₂ hM₁
    (fun i j=>(hgb i j).trans (by unfold B₀; linarith))
    (fun i k=>(hAb i k).trans (by unfold B₀; linarith))
    (fun i k=>(hUb i k).trans (by unfold B₀; linarith)) hDb hG2 hD2 hD1 hgc hUc
    (fun k=>((hRA k).2.2.2.trans_eq hRpow).trans hR') (fun i=>((hRA i).2.2.1.trans_eq hRpow).trans hR')
    (fun k=>((hRU k).2.2.2.trans_eq hRpow).trans hR') (fun i=>((hRU i).2.2.1.trans_eq hRpow).trans hR') hUp
    (Function.uncurry M) hMm (fun q=>hM0 _ _) hMr
    (by intro t ht; refine ⟨?_,?_⟩
        · intro F hF
          simpa using (Hshift t ht).1 F hF
        · intro q
          exact ⟨(Hshift t ht).2 w₀ hw₀b q,(Hshift t ht).2 w hwb q⟩)
    lam hlam
  unfold midRawL2 productLaw
  refine (Real.sqrt_le_sqrt H).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]

end RieszChaos.ProofsB
