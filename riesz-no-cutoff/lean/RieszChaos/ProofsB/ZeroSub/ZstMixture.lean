module

public import RieszChaos.ProofsB.ZeroSub.ZstConvDensity
public import RieszChaos.ProofsB.ZeroSub.ZsbSliceMix
public import RieszChaos.ProofsB.ZeroSub.ZsbDensity
public import RieszChaos.ProofsB.FlatCentring

@[expose] public section

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zst_kernel_rows_schwartz {g : ℝ → Phase → ℝ} (h : UniformSchwartz T g) :
    ∀ s ∈ profileTimeInterval T, ZstKernelRows (vlasovMeasure g s) := by
  obtain ⟨C, hC, hd⟩ := fc_schwartz_decay_value h
  intro s hs
  apply zst_kernel_rows_decay (g s) (h.contDiff s hs).continuous.measurable
      (c := C * 2^8) (by positivity)
  intro z
  exact (Real.le_norm_self _).trans ((hd s hs z).trans
    ((mul_le_mul_of_nonneg_left (pr_jb_pow_bound z) hC).trans_eq (by ring)))

theorem zst_kernel_col_uniform {g : ℝ → Phase → ℝ} (h : UniformSchwartz T g)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ y : Pos,
      Integrable (fun x : Phase => ‖rieszKernel α (x.1 - y)‖) (vlasovMeasure g s) ∧
      (∫ x : Phase, ‖rieszKernel α (x.1 - y)‖ ∂vlasovMeasure g s) ≤ C := by
  obtain ⟨C, hC, hd⟩ := fc_schwartz_decay_value h
  obtain ⟨K, hK, hk⟩ := fc_jb_weighted_riesz_lintegral_bound hα
  refine ⟨C * K, by positivity, fun s hs y => ?_⟩
  have hm : Measurable (fun x : Phase => ‖rieszKernel α (x.1 - y)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub_const y)).norm
  have hb : (∫⁻ x : Phase, ENNReal.ofReal ‖rieszKernel α (x.1 - y)‖
        ∂vlasovMeasure g s) ≤ ENNReal.ofReal (C * K) := by
    unfold vlasovMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _
      (h.contDiff s hs).continuous.measurable.ennreal_ofReal hm.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ x : Phase, ENNReal.ofReal C *
          ENNReal.ofReal (japaneseBracket x ^ (-(8 : ℝ)) * ‖rieszKernel α (x.1 - y)‖) := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (g s x) * ENNReal.ofReal ‖rieszKernel α (x.1 - y)‖ ≤
          ENNReal.ofReal C * ENNReal.ofReal
            (japaneseBracket x ^ (-(8 : ℝ)) * ‖rieszKernel α (x.1 - y)‖)
        rw [mul_comm (ENNReal.ofReal (g s x)), ← ENNReal.ofReal_mul (norm_nonneg _),
          ← ENNReal.ofReal_mul hC]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ‖rieszKernel α (x.1 - y)‖ * (C * japaneseBracket x ^ (-(8 : ℝ))) :=
            mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hd s hs x)) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        have hmj : Measurable (fun z : Phase => japaneseBracket z) := by
          unfold japaneseBracket phaseNormSq
          fun_prop
        have hm' : Measurable (fun z : Phase => ENNReal.ofReal
          (japaneseBracket z ^ (-(8 : ℝ)) * ‖rieszKernel α (z.1 - y)‖)) :=
          ((hmj.pow_const _).mul hm).ennreal_ofReal
        rw [lintegral_const_mul _ hm', ENNReal.ofReal_mul hC]
        exact mul_le_mul' le_rfl (hk y)
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hC hK)] using be_integral_le_of_lintegral (fun _ => norm_nonneg _) hm.aestronglyMeasurable
    ENNReal.ofReal_ne_top hb

theorem zst_mixture_measure (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {g : Phase → ℝ} (hg : ZlgEnvelope f g) (n : ℕ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    vlasovMeasure (zsbF hα hf g n) s =
      ENNReal.ofReal (1 - zovEta n) • vlasovMeasure f s +
        ENNReal.ofReal (zovEta n) • vlasovMeasure (zlgG hα hf g) s := by
  have he := zovEta_nonneg n
  have he₁ : 0 ≤ 1 - zovEta n := by linarith [zovEta_le_half n]
  have hfm := (hf.schwartz.contDiff s hs).continuous.measurable.ennreal_ofReal
  have hgm := (zlgG_measurable hα hf hg hs).ennreal_ofReal
  have hfun : (fun z => ENNReal.ofReal (zsbF hα hf g n s z)) =
      ENNReal.ofReal (1 - zovEta n) • (fun z => ENNReal.ofReal (f s z)) +
        ENNReal.ofReal (zovEta n) • (fun z => ENNReal.ofReal (zlgG hα hf g s z)) := by
    funext z
    simp only [zsbF, zlgF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg he₁ (hf.nonnegative s hs _))
      (mul_nonneg he (zlgG_pos hα hf hg s _).le), ENNReal.ofReal_mul he₁, ENNReal.ofReal_mul he]
  simp only [vlasovMeasure]
  rw [hfun, withDensity_add_left (hfm.const_smul _), withDensity_smul _ hfm,
    withDensity_smul _ hgm]

/-- The centred force has zero mean in its second argument even though the
mixture is transported by the reference field. -/
theorem zst_force_row_zero {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : ZsbSlice α T g)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Phase) :
    Integrable (linearisedForceKernel α g s x) (vlasovMeasure g s) ∧
      (∫ y, linearisedForceKernel α g s x y ∂vlasovMeasure g s) = 0 := by
  haveI : IsProbabilityMeasure (vlasovMeasure g s) :=
    zer_oneParticle_isProb _ ⟨fun y => (h.positive s hs y).le, h.integrable s hs, h.mass s hs⟩
  obtain ⟨_, _, hrow⟩ := zst_kernel_rows_schwartz h.schwartz s hs α hα
  have hi : Integrable (fun y : Phase => rieszKernel α (x.1 - y.1)) (vlasovMeasure g s) := by
    refine (hrow x.1).1.mono' ((pr_rieszKernel_measurable α).comp
      (measurable_const.sub measurable_fst)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [be_K_norm_comm]
  refine ⟨hi.sub (integrable_const _), ?_⟩
  change (∫ y : Phase, rieszKernel α (x.1 - y.1) - rieszField α g s x.1
    ∂vlasovMeasure g s) = 0
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
    zsb_pr_vlasov_integral h hs]
  have hi' := (zsb_pr_vlasov_integrable h hs _).mp hi
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hi')]
  rw [rieszField, sub_eq_zero]
  congr 1
  funext u
  change (∫ v : Pos, g s (u, v) • rieszKernel α (x.1 - u)) = _
  rw [spatialDensity, integral_smul_const]

#print axioms zst_force_row_zero
#print axioms zst_kernel_rows_schwartz
#print axioms zst_kernel_col_uniform
#print axioms zst_mixture_measure

end RieszChaos.ProofsB
