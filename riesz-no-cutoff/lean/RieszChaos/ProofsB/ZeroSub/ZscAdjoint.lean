module

public import RieszChaos.ProofsB.VarSup.ProcessAdjointModulus
public import RieszChaos.ProofsB.ZeroSub.ZsbRemove

/-! # Uniform time increments of the adjoint coordinate sums -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology BigOperators ProbabilityTheory

namespace RieszChaos.ProofsB

private theorem varSup_process_sum_sq {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : MemLp g 2 μ) (hmean : (∫ x, g x ∂μ) = 0) (n : ℕ) :
    Integrable (fun z : Config n => (∑ i, g (z i)) ^ 2) (productMeasure μ n) ∧
      (∫ z : Config n, (∑ i, g (z i)) ^ 2 ∂productMeasure μ n) = n * ∫ x, g x ^ 2 ∂μ := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hLp (i : Fin n) : MemLp (fun z : Config n => g (z i)) 2 ν :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hsum : MemLp (fun z : Config n => ∑ i, g (z i)) 2 ν :=
    memLp_finsetSum Finset.univ (fun i _ => hLp i)
  have hsumMean : (∫ z : Config n, ∑ i, g (z i) ∂ν) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hg.aestronglyMeasurable).trans hmean
  refine ⟨hsum.integrable_sq, ?_⟩
  have hvar := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => g) (fun _ => hg)
  simp only [variance_eq_integral hg.aemeasurable, hmean, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
  have he : (∑ i : Fin n, fun z : Config n => g (z i)) = fun z => ∑ i, g (z i) :=
    funext fun z => Finset.sum_apply z _ _
  rw [he] at hvar
  change variance (fun z : Config n => ∑ i, g (z i)) ν = _ at hvar
  rw [variance_eq_integral hsum.aemeasurable, hsumMean] at hvar
  simpa only [sub_zero, ν, productMeasure] using hvar

/-- Uniform second-moment control for increments of the normalized adjoint
empirical test, from its Lipschitz bound in the one-particle Hilbert space. -/
theorem zsc_adjoint_moment {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (φ : ProcessTest f T)
    (ψ : AdjointRepresentative D φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (s t : processTimeInterval T),
      Integrable (fun z : Config n => (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2)
        (initialProductLaw (f 0) n) ∧
      (∫ z : Config n, (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2
        ∂initialProductLaw (f 0) n) ≤ L * dist s t ^ 2 := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨L, hL₀, hL⟩ := RieszChaos.I1.adjointTestClass_lipschitz D hf.hT.le φ
  refine ⟨L^2, sq_nonneg _, fun n s t => ?_⟩
  let μ := vlasovMeasure f 0
  let x : Lp ℝ 2 μ := adjointTestClass D φ t - adjointTestClass D φ s
  let g (w : Phase) := ψ.ψ t w - ψ.ψ s w
  have he : g =ᵐ[μ] x := by
    filter_upwards [ψ.ae_eq t t.2, ψ.ae_eq s s.2,
      Lp.coeFn_sub (adjointTestClass D φ t) (adjointTestClass D φ s)] with w hwt hws hw
    change ψ.ψ t w - ψ.ψ s w = (adjointTestClass D φ t - adjointTestClass D φ s : Lp ℝ 2 μ) w
    rw [hw]
    exact congrArg₂ Sub.sub hwt hws
  have hg : MemLp g 2 μ := (Lp.memLp x).ae_eq he.symm
  have hmean : (∫ w, g w ∂μ) = 0 := by
    rw [integral_congr_ae he, ← integralCLM₂_apply]
    change integralCLM₂ μ (adjointTestClass D φ t - adjointTestClass D φ s) = 0
    rw [map_sub, varSup_adjoint_centred D φ t, varSup_adjoint_centred D φ s, sub_zero]
  have hsq : (∫ w, g w ^ 2 ∂μ) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw, RCLike.inner_apply]
    simp [sq]
  have hformula (z : Config n) :
      (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2 =
        (Real.sqrt n)⁻¹ ^ 2 * (∑ i, g (z i))^2 := by
    rw [varSupAdjointSample, varSupAdjointSample, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
  obtain ⟨hi, hint⟩ := varSup_process_sum_sq hg hmean n
  simp_rw [hformula]
  change Integrable _ (productMeasure μ n) ∧ (∫ z : Config n, _ ∂productMeasure μ n) ≤ _
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hint, hsq]
  by_cases hn : n = 0
  · simp [hn, mul_nonneg (sq_nonneg L) (sq_nonneg (dist s t))]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hscale : (Real.sqrt n)⁻¹ ^ 2 * n = 1 := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ hn']
    rw [← mul_assoc, hscale, one_mul, ← mul_pow]
    have hx : ‖x‖ ≤ L * dist s t := by
      rw [dist_comm s t]
      exact hL s s.2 t t.2
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2

private theorem zsc_adjoint_sample_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedData α T f} {φ : ProcessTest f T} (ψ : AdjointRepresentative D φ)
    {n : ℕ} (z : Config n) :
    Continuous (varSupAdjointSample ψ z) := by
  unfold varSupAdjointSample
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have hmap (i : Fin n) : Continuous (fun t : processTimeInterval T => (t.1, z i)) :=
    continuous_subtypeVal.prodMk continuous_const
  exact ψ.continuousOn.comp_continuous (hmap i) (fun t => ⟨t.2, mem_univ _⟩)

/-- The initial adjoint samples for a finite family of tests have a common
short-time modulus in probability, uniformly in the sample size. -/
theorem zsc_adjoint_modulus {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (D : LinearisedData α T f) {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative D (φ i))
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, initialProductLaw (f 0) n
      {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ∃ i,
        ε < |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s|} ≤ δ := by
  classical
  let μ (n : ℕ) := initialProductLaw (f 0) n
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  let E (i : Fin m) (n : ℕ) (r : ℝ) : Set (Config n) :=
    {z | ∃ s t, s ≤ t ∧ dist s t < r ∧
      ε < |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s|}
  have hsingle (i : Fin m) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∃ r : ℝ, 0 < r ∧ ∀ n, μ n (E i n r) ≤ d := by
    obtain ⟨L, hL, hmom⟩ := zsc_adjoint_moment hf D (φ i) (ψ i)
    exact varSup_process_modulus hf.hT (fun _ z => varSupAdjointSample (ψ i) z)
      (fun _ z => zsc_adjoint_sample_continuous (ψ i) z) hL hmom he hd'
  have hfinite (A : Finset (Fin m)) (d : ℝ≥0∞) (hd' : 0 < d) :
      ∃ r : ℝ, 0 < r ∧ ∀ n, μ n {z | ∃ i ∈ A, z ∈ E i n r} ≤ d := by
    induction A using Finset.induction_on generalizing d with
    | empty => exact ⟨1, zero_lt_one, fun n => by simp⟩
    | insert i A hi ih =>
      obtain ⟨r₁, hr₁, hb₁⟩ := hsingle i (d/2) (ENNReal.half_pos hd'.ne')
      obtain ⟨r₂, hr₂, hb₂⟩ := ih (d/2) (ENNReal.half_pos hd'.ne')
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun n => ?_⟩
      have hsub : {z | ∃ j ∈ insert i A, z ∈ E j n (min r₁ r₂)} ⊆
          E i n r₁ ∪ {z | ∃ j ∈ A, z ∈ E j n r₂} := by
        rintro z ⟨j, hj, s, t, hst, hr, hinc⟩
        rcases Finset.mem_insert.mp hj with rfl | hjA
        · exact Or.inl ⟨s,t,hst,hr.trans_le (min_le_left _ _),hinc⟩
        · exact Or.inr ⟨j,hjA,s,t,hst,hr.trans_le (min_le_right _ _),hinc⟩
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add (hb₁ n) (hb₂ n)).trans_eq (ENNReal.add_halves _)))
  obtain ⟨r, hr, hb⟩ := hfinite Finset.univ δ hd
  refine ⟨r, hr, fun n => (measure_mono ?_).trans (hb n)⟩
  rintro z ⟨s,t,hst,hdist,i,hi⟩
  exact ⟨i,Finset.mem_univ i,s,t,hst,hdist,hi⟩

/-- Since the adjoint coordinates use the reference frame and are centered
under the reference law, the whole short-time event transfers by product TV. -/
theorem zsc_adjoint_modulus_mixture {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (D : LinearisedData α T f) {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative D (φ i))
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ∃ i,
        ε < |varSupAdjointSample (ψ i) z t - varSupAdjointSample (ψ i) z s|} ≤ δ := by
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun _ => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨r, hr, hR⟩ := zsc_adjoint_modulus hf D ψ he (ENNReal.half_pos hd.ne')
  refine ⟨r, hr, ?_⟩
  have ht := ENNReal.tendsto_ofReal (zsb_initial_tv H)
  rw [ENNReal.ofReal_zero] at ht
  filter_upwards [ht.eventually_lt_const (ENNReal.half_pos hd.ne')] with n hn
  refine (zsb_outer_le _ (initialProductLaw (f 0) n) _).trans ?_
  rw [tvDistPaper_comm]
  exact (add_le_add (hR n) hn.le).trans_eq (ENNReal.add_halves _)

#print axioms varSup_process_sum_sq
#print axioms zsc_adjoint_sample_continuous
#print axioms zsc_adjoint_moment
#print axioms zsc_adjoint_modulus
#print axioms zsc_adjoint_modulus_mixture

end RieszChaos.ProofsB
