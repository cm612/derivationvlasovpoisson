module

public import RieszChaos.ProofsB.Mid.MidChordLIntegral
public import RieszChaos.ProofsB.Mid.MidCommonWeightRow
public import RieszChaos.ProofsB.Mid.MidCLMChord

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Double projection of the actual-shaped A/N gradient difference.
Use the chord, the common translation with measure cost E, and the
first Hessian row in i for fixed j. The shifted impulse product is
bounded by the same physical M² envelope. No second row in i needed. -/
theorem mid_shifted_difference_double_of_majorant {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (A U : Phase→Phase→Pos)
    (hgd : ∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hgm : Measurable (Function.uncurry g))
    (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {N : ℕ} (hN : 0<N) {C B E R P : ℝ} (hC : 0≤C) (hB : 0≤B) (hE : 0≤E) (hR : 0≤R) (hP : 0≤P)
    (hgb : ∀ i j,‖g i j‖≤B) (hUb : ∀ i k,‖U i k‖≤B)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (hDr : ∀ j : Phase,∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal P)
    (M : Phase×Phase→ℝ) (hMm : Measurable M) (hM0 : ∀ q,0≤M q)
    (hMrow : ∀ i,∫⁻ k,ENNReal.ofReal (M (i,k)^2) ∂μ≤ENNReal.ofReal R)
    (hcost : ∀ l∈Icc (0:ℝ) 1,∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
      (∫⁻ q,H ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)) ∂(μ.prod μ))
        ≤ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ)))
    (hmajor : ∀ l∈Icc (0:ℝ) 1,∀ q : Phase×Phase,
      ‖A q.1 q.2‖*‖U q.1 q.2‖≤(M ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2)))^2) :
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    (∫ j,midProjIK μ V j^2 ∂μ)≤(E*R*P/N)^2 := by
  intro V
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  let δ (i k : Phase) := (N:ℝ)⁻¹ • A i k
  have hδ : Measurable (Function.uncurry δ) := by
    change Measurable (fun q : Phase×Phase=>(N:ℝ)⁻¹ • A q.1 q.2)
    exact (measurable_const (a:=((N:ℝ)⁻¹))).smul hAm
  have hshift : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+δ q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add (hδ.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hgm1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+δ q.1 q.2.2) q.2.1) :=
    hgm.comp (hshift.prodMk measurable_snd.fst)
  have hgm0 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.1) :=
    hgm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hU' : Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.2) :=
    hUm.comp (measurable_fst.prodMk measurable_snd.snd)
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hgm1.sub hgm0).prodMk hU')
  have hVb (i j k : Phase) : |V i j k|≤2*B*B := by
    rw [←Real.norm_eq_abs]
    change ‖(g (i.1,i.2+δ i k) j-g i j) (U i k)‖≤_
    exact ((g (i.1,i.2+δ i k) j-g i j).le_opNorm (U i k)).trans
      (mul_le_mul ((norm_sub_le _ _).trans (by linarith [hgb (i.1,i.2+δ i k) j,hgb i j])) (hUb i k) (norm_nonneg _) (by positivity))
  apply mid_double_projection_of_abs_integral V hVm (by positivity : 0≤2*B*B) (by positivity : 0≤E*R*P/N) hVb
  intro j
  let W (q : Phase×Phase) := (N:ℝ)⁻¹*(‖A q.1 q.2‖*‖U q.1 q.2‖)
  let D (l : ℝ) (q : Phase×Phase) := ‖fderiv ℝ (fun v : Pos=>g (q.1.1,v) j) (q.1.2+l•δ q.1 q.2)‖
  have hWm : Measurable W := measurable_const.mul (hAm.norm.mul hUm.norm)
  have hDm : Measurable (Function.uncurry D) := by
    have hm : Measurable (fun q : ℝ×(Phase×Phase)=>(q.2.1.1,q.2.1.2+q.1•δ q.2.1 q.2.2)) :=
      measurable_snd.fst.fst.prodMk (measurable_snd.fst.snd.add (measurable_fst.smul (hδ.comp measurable_snd)))
    exact (hDgm.comp (hm.prodMk measurable_const)).norm
  have hW0 (q : Phase×Phase) : 0≤W q := by unfold W; positivity
  have hD0 (l : ℝ) (q : Phase×Phase) : 0≤D l q := by unfold D; exact norm_nonneg (fderiv ℝ (fun v : Pos=>g (q.1.1,v) j) (q.1.2+l•δ q.1 q.2))
  have hD' (l : ℝ) (q : Phase×Phase) : D l q≤C := hDb (q.1.1,q.1.2+l•δ q.1 q.2) j
  have hVD (q : Phase×Phase) : |V q.1 j q.2|≤W q*(∫ l in (0:ℝ)..1,D l q) := by
    rw [←Real.norm_eq_abs]
    change ‖(g (q.1.1,q.1.2+δ q.1 q.2) j-g q.1 j) (U q.1 q.2)‖≤_
    refine ((g (q.1.1,q.1.2+δ q.1 q.2) j-g q.1 j).le_opNorm (U q.1 q.2)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mid_clm_chord_norm_le (fun v=>g (q.1.1,v) j) (hgd q.1.1 j) q.1.2 (δ q.1 q.2)) (norm_nonneg _)).trans_eq ?_
    have he : ‖δ q.1 q.2‖=(N:ℝ)⁻¹*‖A q.1 q.2‖ := by unfold δ; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN')]
    change ‖δ q.1 q.2‖*(∫ l in (0:ℝ)..1,D l q)*‖U q.1 q.2‖=_
    rw [he]
    unfold W
    ring
  have hper (l : ℝ) (hl : l∈Ioc 0 1) :
      (∫⁻ q,ENNReal.ofReal (W q*D l q) ∂(μ.prod μ))≤ENNReal.ofReal (E*R*P/N) := by
    let Tshift (q : Phase×Phase) := ((q.1.1,q.1.2+(l/(N:ℝ))•A q.1 q.2),(q.2.1,q.2.2+(l/(N:ℝ))•A q.1 q.2))
    let a (q : Phase×Phase) := ENNReal.ofReal ((N:ℝ)⁻¹*M q^2)
    let b (i : Phase) := ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖
    have ha : Measurable a := (measurable_const.mul (hMm.pow_const 2)).ennreal_ofReal
    have hb : Measurable b := ((hDgm.comp (measurable_id.prodMk measurable_const)).norm).ennreal_ofReal
    have hrowA (i : Phase) : (∫⁻ k,a (i,k) ∂μ)≤ENNReal.ofReal ((N:ℝ)⁻¹*R) := by
      unfold a
      simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN'.le)]
      have hm : Measurable (fun k : Phase=>ENNReal.ofReal (M (i,k)^2)) :=
        ((hMm.comp ((measurable_const (a:=i)).prodMk measurable_id)).pow_const 2).ennreal_ofReal
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_of_nonneg_left (hMrow i) bot_le
    have hdom (q : Phase×Phase) : ENNReal.ofReal (W q*D l q)≤a (Tshift q)*b (Tshift q).1 := by
      have he : l•δ q.1 q.2=(l/(N:ℝ))•A q.1 q.2 := by unfold δ; rw [smul_smul,div_eq_mul_inv]
      have hDe : ENNReal.ofReal (D l q)=b (Tshift q).1 := by unfold D b Tshift; rw [he]
      rw [ENNReal.ofReal_mul (hW0 q),hDe]
      apply mul_le_mul_of_nonneg_right _ bot_le
      unfold W a
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmajor l ⟨hl.1.le,hl.2⟩ q) (inv_nonneg.mpr hN'.le))
    have H := mid_common_weight_row Tshift (ENNReal.ofReal E) (hcost l ⟨hl.1.le,hl.2⟩) a b ha hb
      (ENNReal.ofReal ((N:ℝ)⁻¹*R)) (ENNReal.ofReal P) hrowA (hDr j) (fun q=>ENNReal.ofReal (W q*D l q)) hdom
    refine H.trans_eq ?_
    rw [←ENNReal.ofReal_mul hE,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact (lintegral_mono (fun q=>ENNReal.ofReal_le_ofReal (hVD q))).trans
    (mid_chord_lintegral_bound W D hWm hDm hW0 hD0 hC hD' _ hper)

end RieszChaos.ProofsB
