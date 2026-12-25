module
public import RepulsiveChaos.Stress.Rest.RetainedSplit
public import RepulsiveChaos.Stress.Rest.Enumeration
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open StressChord

theorem retained_radius_bound {n : ℕ} {a : StressPaths n} {H s ρ : ℝ} {i j : Fin n} {e : ℝ × ℝ}
    (he : retainedExcursion a H s ρ i j e) {τ : ℝ} (hτ : τ ∈ Icc e.1 e.2) :
    scaledR a H τ i j ≤ ρ := by
  rcases eq_or_lt_of_le hτ.1 with hl|hl
  · rw [← hl]; exact he.1.2.2.2.1.le
  rcases eq_or_lt_of_le hτ.2 with hr|hr
  · rw [hr]; exact he.1.2.2.2.2.1.le
  exact (he.1.2.2.2.2.2.1 τ ⟨hl,hr⟩).le

theorem retained_lintegral_le {n : ℕ} (a : StressPaths n) {H s ρ : ℝ} (i j : Fin n)
    (es : Finset (ℝ × ℝ)) (hes : ∀ e, e ∈ es ↔ retainedExcursion a H s ρ i j e)
    (F : ℝ → ℝ≥0∞) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s ρ i j e then ∫⁻ t in Icc e.1 e.2,F t else 0) ≤
      ∫⁻ t in Icc 0 (H*s),F t := by
  rw [tsum_eq_sum (s := es)]
  swap
  · intro e he; rw [if_neg (fun hh => he ((hes e).mpr hh))]
  have hd : Set.PairwiseDisjoint (↑es : Set (ℝ × ℝ)) (fun e => Ioo e.1 e.2) := by
    intro e he f hf hne
    exact deep_excursion_disjoint ((hes e).mp he).1 ((hes f).mp hf).1 hne
  have hsub : (⋃ e ∈ es,Ioo e.1 e.2) ⊆ Icc 0 (H*s) := by
    intro t ht
    simp only [mem_iUnion] at ht
    obtain ⟨e,he,ht⟩ := ht
    have hh := ((hes e).mp he).1
    exact ⟨hh.1.trans ht.1.le,ht.2.le.trans hh.2.2.1⟩
  calc
    _ = ∑ e ∈ es,∫⁻ t in Ioo e.1 e.2,F t := by
      apply Finset.sum_congr rfl
      intro e he
      rw [if_pos ((hes e).mp he),restrict_Ioo_eq_restrict_Icc]
    _ = ∫⁻ t in ⋃ e ∈ es,Ioo e.1 e.2,F t :=
      (lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioo) F).symm
    _ ≤ _ := lintegral_mono_set hsub

theorem frozen_majorant_level_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (φ : Space (d+1) → ℝ) (b : Frame) (i j : Fin n) (hr : scaledR a H τ i j ≤ 1) :
    ell p H*frozenMajorant p a P H τ φ b i j =
      remA p a P H τ φ b i j + remB p a H τ b i j := by
  unfold frozenMajorant remA remB
  rw [stressMu_eq_one_of_le hr]
  ring

theorem remA_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (b : Frame)
    (i j : Fin n) {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) :
    IntegrableOn (fun τ => remA p a P H τ φ b i j) (Icc 0 (H*s)) volume := by
  let μ1 := volume.restrict (Icc (0:ℝ) (H*s))
  let μ2 := volume.restrict (Icc (0:ℝ) 1)
  have h : Integrable (fun q : ℝ × ℝ => pairWt a H b i j q.2 q.1 * chordK a P H q.1 b φ i j q.2) (μ1.prod μ2) := by
    unfold μ1 μ2
    rw [Measure.prod_restrict]
    exact (pairWt_chordK_continuousOn p a ha P hH hs b i j hφ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine Integrable.congr (h.integral_prod_left.const_mul (ell p H)) (Eventually.of_forall (fun τ => ?_))
  change ell p H*(∫ u in Icc (0:ℝ) 1, pairWt a H b i j u τ*chordK a P H τ b φ i j u) = _
  unfold remA pairWt
  change ell p H*(∫ u in Icc (0:ℝ) 1, (stressMu (scaledR a H τ i j)*stressPsi (scaledW a H τ i j)*chiU a H b i j u τ)*chordK a P H τ b φ i j u) = _
  simp_rw [mul_assoc,integral_const_mul]

theorem remB_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) :
    IntegrableOn (fun τ => remB p a H τ b i j) (Icc 0 (H*s)) volume := by
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  let M := fun τ => stressMu (scaledR a H τ i j)*accelSum p a H τ i j
  have hM : IntegrableOn M (Icc 0 (H*s)) volume := mu_accel_integrable p a ha hH hs i j
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hM
  have hw := ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
  have hθ := thetaW_cont p a ha hH hs b i j
  have hJ := hI.continuousOn_mul (by rw [uIcc_of_le ht]; exact hθ)
  have hh := ind_le_intervalIntegrable (c := (11:ℝ)) ht hw hJ
  have hK := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hh).const_mul (ell p H)
  refine Integrable.congr hK (Eventually.of_forall (fun t => ?_))
  change ell p H * ((if ‖scaledW a H t i j‖ ≤ 11 then 1 else 0) * (thetaW a H b i j t * M t)) = _
  unfold remB ind11 M
  ring


theorem frozen_level_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
      (∫⁻ ρ in Icc (1 / 2 : ℝ) 1, ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        if retainedExcursion a H s ρ i j e then
          ∑ b ∈ c.frames, ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) else 0) ≤
        ENNReal.ofReal (C * (p.lam * (budgetB p a s + p.k * budgetE a s) + chordBudgetU p a P H s c)) := by
  obtain ⟨C,hC,hB⟩ := remB_budget
  refine ⟨C+1,by linarith,?_⟩
  intro n d p a ha P H s hH hs c hc
  have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  let R := fun b i j τ => remA p a P H τ (c.test b) b i j + remB p a H τ b i j
  let J := fun b i j => ∫ τ in Icc 0 (H*s), R b i j τ
  have hR0 (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) (τ : ℝ) : 0 ≤ R b i j τ := by
    have hμ := (stressMu_pos_le_one (scaledR a H τ i j)).1.le
    have hψ := (stressPsi_facts.2.1 (scaledW a H τ i j)).1
    have hind : 0 ≤ ind11 a H τ i j := by unfold ind11; split <;> norm_num
    have hacc : 0 ≤ accelSum p a H τ i j := by unfold accelSum; positivity
    unfold R remA remB
    exact add_nonneg
      (mul_nonneg hell (mul_nonneg (mul_nonneg hμ hψ) (integral_nonneg (fun u =>
        mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _)))))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hell hμ) hind) hacc) (thetaW_nonneg a H b i j τ))
  have hRI (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) : IntegrableOn (R b i j) (Icc 0 (H*s)) volume :=
    (remA_integrable p a ha hH hs P b i j (hc b hb)).add (remB_integrable p a ha hH hs b i j)
  have hJ0 (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) : 0 ≤ J b i j := integral_nonneg (hR0 b hb i j)
  have hpair (ρ : ℝ) (hρ : ρ ∈ Icc (1/2:ℝ) 1) (i j : Fin n) (hij : i ≠ j) :
      ENNReal.ofReal (ell p H)*(∑' e : ℝ × ℝ, if retainedExcursion a H s ρ i j e then
        ∑ b ∈ c.frames,∫⁻ τ in Icc e.1 e.2,ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) else 0) ≤
        ∑ b ∈ c.frames,ENNReal.ofReal (J b i j) := by
    obtain ⟨count,pairs,_,_,henum⟩ := scaled_deep_enum p a ha hH hs i j hij
    obtain ⟨h1,h2,h3⟩ := henum ρ hρ
    let es := ((Finset.range (count ρ)).image (fun m => pairs m ρ)).filter (fun e => retainedExcursion a H s ρ i j e)
    have hes (e : ℝ × ℝ) : e ∈ es ↔ retainedExcursion a H s ρ i j e := by
      constructor
      · exact fun he => (Finset.mem_filter.mp he).2
      · intro he
        obtain ⟨m,hm,hme⟩ := h2 e he.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hm,hme⟩,he⟩
    rw [tsum_eq_sum (s:=es)]
    swap
    · intro e he; rw [if_neg (fun hh => he ((hes e).mpr hh))]
    have heq : (∑ e ∈ es, if retainedExcursion a H s ρ i j e then
        ∑ b ∈ c.frames,∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) else 0) =
        ∑ e ∈ es,∑ b ∈ c.frames,∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) := by
      exact Finset.sum_congr rfl (fun e he => if_pos ((hes e).mp he))
    rw [heq,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    rw [Finset.mul_sum]
    have heq' (e : ℝ × ℝ) (he : e ∈ es) : ENNReal.ofReal (ell p H)*
        (∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j)) =
        ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (R b i j τ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with τ ht
      rw [← ENNReal.ofReal_mul hell,frozen_majorant_level_eq p a P H τ (c.test b) b i j
        ((retained_radius_bound ((hes e).mp he) ht).trans hρ.2)]
    have hsum : (∑ e ∈ es,∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (R b i j τ)) =
        ∑' e : ℝ × ℝ, if retainedExcursion a H s ρ i j e then ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (R b i j τ) else 0 := by
      rw [tsum_eq_sum (s:=es)]
      · exact Finset.sum_congr rfl (fun e he => (if_pos ((hes e).mp he)).symm)
      · intro e he; rw [if_neg (fun hh => he ((hes e).mpr hh))]
    calc
      _ = ∑ e ∈ es,∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (R b i j τ) := Finset.sum_congr rfl heq'
      _ ≤ ∫⁻ τ in Icc 0 (H*s),ENNReal.ofReal (R b i j τ) := hsum ▸ retained_lintegral_le a i j es hes _
      _ = _ := (ofReal_integral_eq_lintegral_ofReal (hRI b hb i j) (Eventually.of_forall (hR0 b hb i j))).symm
  let total := ∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i, J b i j
  have htot0 : 0 ≤ total := Finset.sum_nonneg (fun b hb => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hJ0 b hb i j)))
  have hpt : ∀ᵐ ρ ∂volume.restrict (Icc (1/2:ℝ) 1),
      ENNReal.ofReal (ell p H)*∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        (if retainedExcursion a H s ρ i j e then
          ∑ b ∈ c.frames, ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H τ (c.test b) b i j) else 0) ≤
          ENNReal.ofReal total := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with ρ hρ
    simp_rw [Finset.mul_sum]
    unfold total
    rw [ENNReal.ofReal_sum_of_nonneg (fun b hb => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hJ0 b hb i j)))]
    have heq : (∑ b ∈ c.frames, ENNReal.ofReal (∑ i,∑ j ∈ Finset.Ioi i,J b i j)) =
        ∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (J b i j) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hJ0 b hb i j))]
      exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => hJ0 b hb i j))
    rw [heq]
    -- exchange the finite frame and pair sums explicitly
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j hj => hpair ρ hρ i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
  have htot : total ≤ (C+1)*(p.lam*(budgetB p a s+p.k*budgetE a s)+chordBudgetU p a P H s c) := by
    have hB' := (hB p a ha hH hs c).2
    have hsum : total = ∫ τ in Icc 0 (H*s),∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i,R b i j τ := by
      unfold total J
      rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hRI b hb i j)))]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hRI b hb i j))]
      exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hRI b hb i j)).symm)
    have hA0 (b : Frame) (hb : b ∈ c.frames) (i j : Fin n) (τ : ℝ) :
        0 ≤ remA p a P H τ (c.test b) b i j :=
      mul_nonneg hell (mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le (stressPsi_facts.2.1 _).1)
        (integral_nonneg (fun u => mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex (hc b hb).1.1 (hc b hb).2.1 _ _))))
    have hAI := integrable_finsetSum c.frames (fun b hb => integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ =>
      integrable_finsetSum (Finset.Ioi i) (fun j _ => remA_integrable p a ha hH hs P b i j (hc b hb))))
    have hBI := (hB p a ha hH hs c).1
    rw [hsum]
    unfold R
    simp_rw [Finset.sum_add_distrib]
    rw [integral_add hAI hBI]
    have hAeq : (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i,remA p a P H τ (c.test b) b i j) =
        chordBudgetU p a P H s c := by
      unfold remA chordBudgetU
      simp_rw [← Finset.mul_sum]
      rw [integral_const_mul]
      rfl
    rw [hAeq]
    have hU0 : 0 ≤ chordBudgetU p a P H s c := hAeq ▸ integral_nonneg (fun τ =>
      Finset.sum_nonneg (fun b hb => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hA0 b hb i j τ))))
    have hRhs0 : 0 ≤ p.lam*(budgetB p a s+p.k*budgetE a s) := by
      have hb := (budgets_continuous_nonneg p a ha).2.2.2.1 s hs
      have he := (budgets_continuous_nonneg p a ha).2.2.2.1
      unfold budgetE
      have he0 : 0 ≤ ∫ t in Icc 0 s,∑ i, ‖a.f t i‖ := integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => norm_nonneg _))
      exact mul_nonneg hlam (add_nonneg hb.2.2.1 (mul_nonneg (Nat.cast_nonneg _) he0))
    have hBnonneg : 0 ≤ C* (p.lam*(budgetB p a s+p.k*budgetE a s)) := mul_nonneg hC hRhs0
    nlinarith [mul_nonneg hC hU0]
  calc
    _ ≤ ∫⁻ ρ in Icc (1/2:ℝ) 1, ENNReal.ofReal total := lintegral_mono_ae hpt
    _ ≤ ENNReal.ofReal total := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      exact mul_le_of_le_one_right' (by norm_num)
    _ ≤ _ := ENNReal.ofReal_le_ofReal htot

end RepulsiveChaos.StressRest
