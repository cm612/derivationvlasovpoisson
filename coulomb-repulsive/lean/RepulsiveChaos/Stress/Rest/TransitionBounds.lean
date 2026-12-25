module
public import RepulsiveChaos.Stress.Rest.FrozenFTC
public import RepulsiveChaos.Stress.Rest.AffineVariation
public import RepulsiveChaos.Stress.Rest.FrozenBudget
public import RepulsiveChaos.Stress.Rest.FastEnds
public import RepulsiveChaos.Stress.Rest.ShellDerivative

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

noncomputable def shellD {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H : ℝ)
    (c : FrameTests d) (i j : Fin n) (t : ℝ) : ℝ :=
  if 1/4 ≤ scaledR a H t i j ∧ scaledR a H t i j ≤ 1 then
    ∑ b ∈ c.frames, |ciDeriv p a P H t (c.test b) b i j| else 0

theorem shellD_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (c : FrameTests d) (i j : Fin n) (t : ℝ) : 0 ≤ shellD p a P H c i j t := by
  unfold shellD; split
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · exact le_rfl

theorem shellD_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    IntegrableOn (shellD p a P H c i j) (Icc 0 (H*s)) volume := by
  obtain ⟨r,hr,heq,_,_⟩ := scaledR_c1_extension p a ha hH hs hij
  let D₀ := fun t => ∑ b ∈ c.frames, |ciDeriv p a P H t (c.test b) b i j|
  have hD₀ : IntegrableOn D₀ (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun b hb => (correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij).1.abs)
  have hm : MeasurableSet {t | 1/4 ≤ r t ∧ r t ≤ 1} :=
    (measurableSet_le measurable_const hr.continuous.measurable).inter
      (measurableSet_le hr.continuous.measurable measurable_const)
  refine (hD₀.indicator hm).congr_fun (fun t ht => ?_) measurableSet_Icc
  unfold shellD
  rw [← heq t ht]
  by_cases h : 1/4 ≤ r t ∧ r t ≤ 1
  · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | 1/4 ≤ r t ∧ r t ≤ 1} from h),if_pos h]
  · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | 1/4 ≤ r t ∧ r t ≤ 1} from h),if_neg h]

theorem shallow_interval_abs_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) (hρ : rho ∈ Icc (1/2:ℝ) 1)
    (e : ℝ × ℝ) (he : CompleteExcursion (fun t => scaledR a H t i j) (H*s) rho e)
    (hne : ¬DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e) :
    |ciSum a P H e.2 c i j-ciSum a P H e.1 c i j| ≤ ∫ t in Ioo e.1 e.2,shellD p a P H c i j t := by
  have hsub : Ioo e.1 e.2 ⊆ Icc 0 (H*s) := Ioo_subset_Icc_self.trans (Icc_subset_Icc he.1 he.2.2.1)
  unfold ciSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ c.frames, |correctionIntegrand a P H e.2 c b i j -
        correctionIntegrand a P H e.1 c b i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ c.frames, ∫ t in Ioo e.1 e.2, |ciDeriv p a P H t (c.test b) b i j| := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hi,hftc⟩ := correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij
      rw [hftc e.1 e.2 he.1 he.2.1.le he.2.2.1,integral_Icc_eq_integral_Ioo,← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volume.restrict (Ioo e.1 e.2)) (f := fun t => ciDeriv p a P H t (c.test b) b i j)
    _ = _ := by
      have hI (b : Frame) (hb : b ∈ c.frames) : IntegrableOn
          (fun t => |ciDeriv p a P H t (c.test b) b i j|) (Ioo e.1 e.2) := by
        have hi : IntegrableOn (fun t => |ciDeriv p a P H t (c.test b) b i j|) (Icc 0 (H*s)) :=
          (correctionIntegrand_ftc p a ha hH hs P c hc b hb i j hij).1.abs
        exact hi.mono_set hsub
      rw [← integral_finsetSum _ hI]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      unfold shellD
      rw [if_pos (shallow_band hρ he hne ht)]

theorem shallow_finset_abs_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) (hρ : rho ∈ Icc (1/2:ℝ) 1)
    (es : Finset (ℝ × ℝ))
    (hes : ∀ e ∈ es, CompleteExcursion (fun t => scaledR a H t i j) (H*s) rho e ∧
      ¬DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e) :
    ∑ e ∈ es, |ciSum a P H e.2 c i j-ciSum a P H e.1 c i j| ≤
      ∫ t in Icc 0 (H*s),shellD p a P H c i j t := by
  have hsub (e : ℝ × ℝ) (he : e ∈ es) : Ioo e.1 e.2 ⊆ Icc 0 (H*s) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (hes e he).1.1 (hes e he).1.2.2.1)
  have hpair : Set.Pairwise (↑es : Set (ℝ × ℝ)) (fun e f => Disjoint (Ioo e.1 e.2) (Ioo f.1 f.2)) := by
    intro e he f hf hne
    exact complete_interiors_disjoint (hes e he).1 (hes f hf).1 hne
  have hUnion : (⋃ e ∈ es,Ioo e.1 e.2) ⊆ Icc 0 (H*s) := by
    intro t ht
    simp only [mem_iUnion] at ht
    obtain ⟨e,he,ht⟩ := ht
    exact hsub e he ht
  have hD := shellD_integrable p a ha hH hs P c hc i j hij
  calc
    _ ≤ ∑ e ∈ es,∫ t in Ioo e.1 e.2,shellD p a P H c i j t :=
      Finset.sum_le_sum (fun e he => shallow_interval_abs_le p a ha hH hs P c hc i j hij hρ e (hes e he).1 (hes e he).2)
    _ = ∫ t in ⋃ e ∈ es,Ioo e.1 e.2,shellD p a P H c i j t :=
      (integral_biUnion_finset es (fun _ _ => measurableSet_Ioo) hpair (fun e he => hD.mono_set (hsub e he))).symm
    _ ≤ _ := setIntegral_mono_set hD (Eventually.of_forall (shellD_nonneg p a P H c i j)) (Eventually.of_forall hUnion)

/-- The frozen majorant dominates both terms, and is integrable on a retained excursion. -/
theorem frozenMajorant_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H t : ℝ) {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) :
    0 ≤ frozenMajorant p a P H t φ b i j := by
  unfold frozenMajorant
  have hind : 0 ≤ ind11 a H t i j := by unfold ind11; split <;> norm_num
  apply add_nonneg (mul_nonneg (mul_nonneg hind (by unfold accelSum; positivity)) (thetaW_nonneg a H b i j t))
  exact mul_nonneg (stressPsi_facts.2.1 _).1 (integral_nonneg (fun u =>
    mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex hφ.1.1 hφ.2.1 _ _)))

theorem frozenMajorant_integrable_retained {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n)
    (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e) (hρ : rho ≤ 1) :
    IntegrableOn (fun t => frozenMajorant p a P H t φ b i j) (Icc e.1 e.2) volume := by
  have hell : 0 < ell p H := by
    unfold ell
    exact div_pos ha.valid.2.2.2.2.2.2.2.1 (sq_pos_of_pos (speedScale_pos hH))
  let R := fun t => remA p a P H t φ b i j + remB p a H t b i j
  have hR : IntegrableOn R (Icc 0 (H*s)) volume :=
    (remA_integrable p a ha hH hs P b i j hφ).add (remB_integrable p a ha hH hs b i j)
  have hRe : IntegrableOn R (Icc e.1 e.2) volume :=
    hR.mono_set (Icc_subset_Icc he.1.1 he.1.2.2.1)
  have hscaled : IntegrableOn (fun t => (ell p H)⁻¹*R t) (Icc e.1 e.2) volume := hRe.const_mul _
  refine hscaled.congr_fun (fun t ht => ?_) measurableSet_Icc
  change (ell p H)⁻¹*(remA p a P H t φ b i j+remB p a H t b i j) = _
  rw [← frozen_majorant_level_eq p a P H t φ b i j ((retained_radius_bound he ht).trans hρ)]
  field_simp [hell.ne']

theorem accelTheta_integrable_retained {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    (b : Frame) (i j : Fin n) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e) (hρ : rho ≤ 1) :
    IntegrableOn (fun t => ind11 a H t i j*accelSum p a H t i j*thetaW a H b i j t) (Icc e.1 e.2) volume := by
  have hell : 0 < ell p H := by
    unfold ell
    exact div_pos ha.valid.2.2.2.2.2.2.2.1 (sq_pos_of_pos (speedScale_pos hH))
  have hR : IntegrableOn (fun t => remB p a H t b i j) (Icc 0 (H*s)) volume :=
    remB_integrable p a ha hH hs b i j
  have hRe : IntegrableOn (fun t => remB p a H t b i j) (Icc e.1 e.2) volume := hR.mono_set (Icc_subset_Icc he.1.1 he.1.2.2.1)
  have hscaled : IntegrableOn (fun t => (ell p H)⁻¹*remB p a H t b i j) (Icc e.1 e.2) volume := hRe.const_mul _
  refine hscaled.congr_fun (fun t ht => ?_) measurableSet_Icc
  change (ell p H)⁻¹*remB p a H t b i j = _
  unfold remB
  rw [stressMu_eq_one_of_le ((retained_radius_bound he ht).trans hρ)]
  field_simp [hell.ne']

set_option maxHeartbeats 1000000 in
theorem retained_endpoint_variation :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s rho : ℝ}, speedScale p H → s ∈ Icc 0 p.T → rho ≤ 1 → ∀ (P : CoordinateProj d) (c : FrameTests d), c.Valid →
      ∀ (i j : Fin n), i ≠ j → ∀ e : ℝ × ℝ, retainedExcursion a H s rho i j e →
      ENNReal.ofReal |ciSum a P H e.2 c i j-ciSum a P H e.1 c i j| ≤
        ENNReal.ofReal C * (ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e) +
          ∑ b ∈ c.frames, ∫⁻ t in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H t (c.test b) b i j)) := by
  obtain ⟨C₁,hC₁,hB1⟩ := retained_i1_variation
  obtain ⟨C₂,hC₂,hB2⟩ := retained_i2_variation
  obtain ⟨C₃,hC₃,hB3⟩ := i1CoreDeriv_le
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  intro n d p a ha H s rho hH hs hρ P c hc i j hij e he
  let R := fun b => ∫ t in Icc e.1 e.2,frozenMajorant p a P H t (c.test b) b i j
  have hR0 (b : Frame) (hb : b ∈ c.frames) : 0 ≤ R b :=
    integral_nonneg (fun t => frozenMajorant_nonneg p a P H t (hc b hb) b i j)
  have hRI (b : Frame) (hb : b ∈ c.frames) :
      IntegrableOn (fun t => frozenMajorant p a P H t (c.test b) b i j) (Icc e.1 e.2) :=
    frozenMajorant_integrable_retained p a ha hH hs P (hc b hb) b i j e he hρ
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have he1 : e.1 ∈ Icc 0 (H*s) := ⟨he.1.1,he.1.2.1.le.trans he.1.2.2.1⟩
  have hn : ‖scaledN a H e.1 i j‖ = 1 :=
    norm_relN_eq_one a (e.1/H) i j (ha.distinct _ (map_time_mem hH1 hs he1) i j hij).ne'
  have hI1 (b : Frame) (hb : b ∈ c.frames) :
      (∫ t in Icc e.1 e.2, |i1CoreDeriv p a P H t (c.test b) b i j (scaledN a H e.1 i j)|) ≤ C₃*R b := by
    obtain ⟨hAC,hd⟩ := i1Core_ac_deriv p a ha P hH hs (hc b hb) b i j (scaledN a H e.1 i j)
    have hi : IntegrableOn (fun t => |i1CoreDeriv p a P H t (c.test b) b i j (scaledN a H e.1 i j)|)
        (Icc 0 (H*s)) volume := (ac_ftc_subinterval (mul_nonneg (speedScale_pos hH).le hs.1) hAC hd).1.abs
    unfold R
    rw [← integral_const_mul]
    exact integral_mono_ae (hi.mono_set (Icc_subset_Icc he.1.1 he.1.2.2.1)) ((hRI b hb).const_mul C₃)
      (Eventually.of_forall (fun t => hB3 p a P H t (c.test b) (hc b hb) b i j _ hn))
  have hI2 (b : Frame) (hb : b ∈ c.frames) :
      (∫ t in Icc e.1 e.2, ind11 a H t i j*accelSum p a H t i j*thetaW a H b i j t) ≤ R b := by
    apply integral_mono_ae (accelTheta_integrable_retained p a ha hH hs P b i j e he hρ) (hRI b hb)
    exact Eventually.of_forall (fun t => by
      unfold frozenMajorant
      exact le_add_of_nonneg_right (mul_nonneg (stressPsi_facts.2.1 _).1 (integral_nonneg (fun u =>
        mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _)))))
  have h1 := hB1 p a ha hH hs P c hc i j hij e he
  have h2 := hB2 p a ha hH hs P c hc i j hij e he
  have h3 := Finset.sum_le_sum hI1
  rw [← Finset.mul_sum] at h3
  have h4 := Finset.sum_le_sum hI2
  have hD : 0 ≤ excursionDirection a H i j e := Real.sqrt_nonneg _
  have hA : 0 ≤ excursionAffine a P H c i j e :=
    Finset.sum_nonneg (fun b hb => mul_nonneg (le_min (velocityWeight_nonneg _) (velocityWeight_nonneg _))
      (integral_nonneg (fun u => norm_nonneg _)))
  have hRS : 0 ≤ ∑ b ∈ c.frames,R b := Finset.sum_nonneg hR0
  have hsum : |ciSum a P H e.2 c i j-ciSum a P H e.1 c i j| ≤
      (C₁+C₂+C₃)*(excursionDirection a H i j e+excursionAffine a P H c i j e+∑ b ∈ c.frames,R b) := by
    unfold ciSum
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ b ∈ c.frames, |correctionIntegrand a P H e.2 c b i j-correctionIntegrand a P H e.1 c b i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ b ∈ c.frames, |i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) -
          i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)|) +
          ∑ b ∈ c.frames, |i2Core a P H e.2 (c.test b) b i j-i2Core a P H e.1 (c.test b) b i j| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro b hb
        rw [correctionIntegrand_split_of_mem a P H e.2 c b i j hc hb,
          correctionIntegrand_split_of_mem a P H e.1 c b i j hc hb]
        rw [show (i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j) + i2Core a P H e.2 (c.test b) b i j) -
            (i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j) + i2Core a P H e.1 (c.test b) b i j) =
          (i1Core a P H e.2 (c.test b) b i j (scaledN a H e.2 i j)-i1Core a P H e.1 (c.test b) b i j (scaledN a H e.1 i j)) +
          (i2Core a P H e.2 (c.test b) b i j-i2Core a P H e.1 (c.test b) b i j) by ring]
        exact abs_add_le _ _
      _ ≤ _ := by
        have h2' := mul_le_mul_of_nonneg_left (add_le_add_left h4 (excursionAffine a P H c i j e)) hC₂.le
        nlinarith [h1,h2,h3,h2',mul_nonneg hC₁.le hA,mul_nonneg hC₁.le hRS,
          mul_nonneg hC₂.le hD,mul_nonneg hC₃.le hD,mul_nonneg hC₃.le hA]
  refine (ENNReal.ofReal_le_ofReal hsum).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (add_nonneg hD hA) hRS,
    ENNReal.ofReal_sum_of_nonneg hR0]
  congr 2
  apply Finset.sum_congr rfl
  intro b hb
  exact ofReal_integral_eq_lintegral_ofReal (hRI b hb)
    (Eventually.of_forall (fun t => frozenMajorant_nonneg p a P H t (hc b hb) b i j))

end RepulsiveChaos.StressRest
