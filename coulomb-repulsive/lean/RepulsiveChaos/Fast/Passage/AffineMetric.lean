module
public import RepulsiveChaos.Fast.Passage.AffineGap
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def excursionFrameWeight {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (e : ℝ × ℝ) : ℝ :=
  min (frameChi a H e.1 b i) (frameChi a H e.2 b i)

theorem excursionFrameWeight_nn {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (e : ℝ × ℝ) :
  0 ≤ excursionFrameWeight a H b i e := le_min (velocityWeight_nonneg _) (velocityWeight_nonneg _)

/-- One-frame P7.9, using valid smooth tests and the common small-c geometry. -/
theorem affine_frame_metric_bound (d : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
      (hσ : p.sigma ≤ 1/2) (P : CoordinateProj d) (H s rho c : ℝ), 0 < c → c ≤ 1 → FastGeometryAt c K →
      speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (b : Frame) (φ : Space (d+1) → ℝ), AdmissibleTest φ →
      (∀ τ ∈ Icc 0 (H*s), ∀ i,frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e → fastExteriorGood a H c i j e →
        excursionFrameWeight a H b i e*(∫ u in Icc 0 1,‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖) ≤
          C*(excursionFrameWeight a H b i e*(impactParameter a H i j e+excursionDirection a H i j e+metricKappa p)+
            (e.2-e.1)*(∫ τ in Icc e.1 e.2,
            frameChi a H τ b i*metricKinetic p a P H τ b φ i+frameChi a H τ b j*metricKinetic p a P H τ b φ j)) := by
  obtain ⟨C₁,hC₁,hgap⟩ := gap_sup_real (d:=d+1) (by omega)
  let C := 32+16*C₁*Real.exp (6*ProfileFamily.Cg+2*K)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n p a ha hσ P H s rho c hc hc1 hgeom hH hs hrho b φ hφ hball i j e hij he hf hg
  have hHp := StressChord.speedScale_pos hH
  have hHs : 0 ≤ H*s := mul_nonneg hHp.le hs.1
  have heI := retained_time_mem he
  have he1 : e.1 ∈ Icc e.1 e.2 := ⟨le_rfl,he.1.2.1.le⟩
  have he2 : e.2 ∈ Icc e.1 e.2 := ⟨he.1.2.1.le,le_rfl⟩
  have hlen : 0 < e.2-e.1 := sub_pos.mpr he.1.2.1
  have hvel (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :=
    (hgeom p a ha hσ H s rho hH hs hrho i j e hij he hf hg τ hτ).1
  obtain ⟨t,ht,hrt,_⟩ := impact_geometry_checked a H hHp s rho K hK hrho p ha hs i j e hij he hvel
  let Z (l : Fin n) (τ : ℝ) := frameZ a P H τ b l
  let M := frameCenter a P H b
  let R := metricRadius p
  let κ := metricKappa p
  let B := impactParameter a H i j e
  let S := excursionDirection a H i j e
  let w := excursionFrameWeight a H b i e
  let E (l : Fin n) (τ : ℝ) := metricKinetic p a P H τ b φ l
  have hw : 0 ≤ w := excursionFrameWeight_nn a H b i e
  have hB : 0 ≤ B := (norm_nonneg _).trans hrt
  have hS : 0 ≤ S := crossNorm_nonneg _ _
  have ⟨hκ,hκR⟩ := frameKappa_le_radius p ha.valid
  obtain ⟨ξ,hξ⟩ := (supportSlopes_compact hφ.1 (Z i t)).1
  have hξb := (supportSlopes_compact hφ.1 (Z i t)).2.2 hξ
  have hZl (l : Fin n) (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :
    Z l τ ∈ Metric.closedBall M R := hball τ (heI hτ) l
  have hdist : ‖Z j t-Z i t‖ ≤ B := by
    rw [norm_sub_rev]
    unfold Z
    rw [StressChord.frameZ_sub_eq]
    exact ((StressChord.projection_norms P _ 0).2.1).trans hrt
  have hgap0 := slope_gap_at_min hφ.1 M (hZl i t ht) (hZl j t ht) hξ
  have h0 : supportGap φ M ξ (Z i t) R=0 := hgap0.1
  have h1 : supportGap φ M ξ (Z j t) R ≤ 2*B := hgap0.2.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
  have hEi (l : Fin n) : IntegrableOn (E l) (Icc e.1 e.2) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ.1 l).integrableOn_Icc).mono_set heI
  have hEn (l : Fin n) (τ : ℝ) : 0 ≤ E l τ := metricKinetic_nn p a P H τ b φ hφ.1 l
  have hbound (l : Fin n) (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :
      supportGap φ M ξ (Z l τ) R ≤ 2*(κ+supportGap φ M ξ (Z l t) R)+
        2*C₁*(e.2-e.1)*(∫ u in Icc e.1 e.2,E l u) := by
    obtain ⟨hHInt,hrepr⟩ := frameZ_integral_repr p a ha P H s hHp hs b l
    exact hgap φ hφ.1 M R κ (H*s) hκ hκR hHs (Z l) (fun u => frameH a P H u b l) hHInt
      (fun u hu => hball u hu l) hrepr ξ hξb e.1 e.2 he.1.1 he.1.2.1.le he.1.2.2.1 (hEi l) t ht τ hτ
  have hframe := affine_frame_le p a P H s rho b φ hφ i j hij e he hrho (Z i t) ξ hξ M R (hZl i t ht)
  have hframe' : (∫ u in Icc 0 1,‖excursionVector a P H e.2 b φ i j u-excursionVector a P H e.1 b φ i j u‖) ≤
      32*(B+S+κ)+16*C₁*(e.2-e.1)*((∫ u in Icc e.1 e.2,E i u)+(∫ u in Icc e.1 e.2,E j u)) := by
    change _ ≤ 4*(S+((supportGap φ M ξ (Z i e.1) R+supportGap φ M ξ (Z j e.1) R)+
      (supportGap φ M ξ (Z i e.2) R+supportGap φ M ξ (Z j e.2) R))) at hframe
    linarith [hbound i e.1 he1,hbound i e.2 he2,hbound j e.1 he1,hbound j e.2 he2]
  let A (l : Fin n) (τ : ℝ) := frameChi a H τ b l*E l τ
  have hAI (l : Fin n) : IntegrableOn (A l) (Icc e.1 e.2) :=
    ((weightedKinetic_cont p a ha P H s hH hs b φ hφ.1 l).integrableOn_Icc).mono_set heI
  have hAn (l : Fin n) (τ : ℝ) : 0 ≤ A l τ := mul_nonneg (velocityWeight_nonneg _) (hEn l τ)
  have hweight (l : Fin n) (hl : l=i ∨ l=j) :
      w*(∫ u in Icc e.1 e.2,E l u) ≤ Real.exp (6*ProfileFamily.Cg+2*K)*(∫ u in Icc e.1 e.2,A l u) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply setIntegral_mono_on ((hEi l).const_mul w) ((hAI l).const_mul _) measurableSet_Icc
    intro u hu
    have hh := frameChi_compare_on_good p a ha hσ H s rho c K hK hc hc1 hgeom hH hs hrho i j e hij he hf hg b u hu
    have hwl : w ≤ Real.exp (6*ProfileFamily.Cg+2*K)*frameChi a H u b l := by rcases hl with rfl|rfl; exact hh.1; exact hh.2
    unfold A
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hwl (hEn l u)
  have hAI_sum : 0 ≤ (∫ u in Icc e.1 e.2,A i u)+(∫ u in Icc e.1 e.2,A j u) :=
    add_nonneg (integral_nonneg (hAn i)) (integral_nonneg (hAn j))
  change w*_ ≤ C*(w*(B+S+κ)+(e.2-e.1)*∫ τ in Icc e.1 e.2,A i τ+A j τ)
  rw [integral_add (hAI i) (hAI j)]
  calc
    _ ≤ w*(32*(B+S+κ)+16*C₁*(e.2-e.1)*((∫ u in Icc e.1 e.2,E i u)+(∫ u in Icc e.1 e.2,E j u))) :=
      mul_le_mul_of_nonneg_left hframe' hw
    _ = 32*(w*(B+S+κ))+16*C₁*(e.2-e.1)*(w*(∫ u in Icc e.1 e.2,E i u)+w*(∫ u in Icc e.1 e.2,E j u)) := by ring
    _ ≤ 32*(w*(B+S+κ))+16*C₁*(e.2-e.1)*(Real.exp (6*ProfileFamily.Cg+2*K)*((∫ u in Icc e.1 e.2,A i u)+(∫ u in Icc e.1 e.2,A j u))) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left
      · rw [mul_add]
        exact add_le_add (hweight i (Or.inl rfl)) (hweight j (Or.inr rfl))
      · positivity
    _ ≤ _ := by
      dsimp [C]
      have hbase : 0 ≤ w*(B+S+κ) := by positivity
      nlinarith [mul_nonneg hlen.le hAI_sum,mul_nonneg (show 0 ≤ 16*C₁*Real.exp (6*ProfileFamily.Cg+2*K) by positivity) hbase]

end RepulsiveChaos
