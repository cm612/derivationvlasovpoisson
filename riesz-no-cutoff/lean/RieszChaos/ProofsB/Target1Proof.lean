module

public import RieszChaos.ProofsB.DerivExpansion
public import RieszChaos.ProofsB.ColourSum
public import RieszChaos.ProofsB.KernelLp
public import RieszChaos.Loss.PathLossFieldDefs

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + (-b)| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

lemma measurable_pair_eval_fin {N : ℕ}
    {F : Phase → Phase → ℝ} (hF : Measurable (Function.uncurry F)) (i j : Fin N) :
    Measurable (fun Z : Config N => F (Z i) (Z j)) := by
  have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h := hF.comp hpair
  change Measurable (fun Z : Config N => F (Z i) (Z j))
  exact h

lemma pl_vlasovMeasure_isProbabilityMeasure {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  have h1 : Integrable (f s) (volume : Measure Phase) := h.classical.integrable s hs
  have h2 : ∀ z : Phase, 0 ≤ f s z := fun z => (h.positive s hs z).le
  have h3 : (∫ z : Phase, f s z ∂(volume : Measure Phase)) = 1 :=
    pathLoss_integral_one_proof h hs
  haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure h1 h2 h3
  exact (show oneParticleMeasure (f s) = vlasovMeasure f s from rfl) ▸ inferInstance

lemma plPhysTest_fderiv_uniform_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A → ∀ z : Phase,
        ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ A * M := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun s hs a A hA z => ?_⟩
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have ha1 : ContDiff ℝ 1 (a s) := hA.2.1
  have hΦ1 : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsT
  have hdiff_a : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
    (ha1.differentiable one_ne_zero) _
  have hdiff_Φ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
    (hΦ1.differentiable one_ne_zero) z
  have hcomp : HasFDerivAt (plPhysTest Φ a s)
      ((fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)) z :=
    hdiff_a.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
  rw [show fderiv ℝ (plPhysTest Φ a s) z =
      (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) from
    hcomp.fderiv]
  calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
      ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ A * M := by
        have h1 : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
          have := hA.2.2 (Φ 0 s z)
          have ha0 : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
          linarith
        exact mul_le_mul h1 (hM s hsT z) (norm_nonneg _) hA.1

lemma plVelDeriv_norm_le {b : Phase → ℝ} {z : Phase} :
    ‖plVelDeriv b z‖ ≤ ‖fderiv ℝ b z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact norm_nonneg _
  intro w
  rw [plVelDeriv_apply]
  calc ‖fderiv ℝ b z ((0 : Pos), w)‖
      ≤ ‖fderiv ℝ b z‖ * ‖((0 : Pos), w)‖ := (fderiv ℝ b z).le_opNorm _
    _ = ‖fderiv ℝ b z‖ * ‖w‖ := by simp [Prod.norm_def]

lemma plPairH_abs_le {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : Phase, ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ A * M)
    (z z' : Phase) :
    |plPairH f (plPhysTest Φ a s) s z z'| ≤
      (A * M) * ‖rieszKernel 2 (position z - position z') -
        rieszField 2 f s (position z)‖ := by
  rw [plPairH]
  calc |plVelDeriv (plPhysTest Φ a s) z
        (rieszKernel 2 (position z - position z') - rieszField 2 f s (position z))|
      = ‖plVelDeriv (plPhysTest Φ a s) z
        (rieszKernel 2 (position z - position z') - rieszField 2 f s (position z))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖plVelDeriv (plPhysTest Φ a s) z‖ *
          ‖rieszKernel 2 (position z - position z') - rieszField 2 f s (position z)‖ :=
        (plVelDeriv (plPhysTest Φ a s) z).le_opNorm _
    _ ≤ ‖fderiv ℝ (plPhysTest Φ a s) z‖ *
          ‖rieszKernel 2 (position z - position z') - rieszField 2 f s (position z)‖ :=
        mul_le_mul_of_nonneg_right plVelDeriv_norm_le (norm_nonneg _)
    _ ≤ (A * M) *
          ‖rieszKernel 2 (position z - position z') - rieszField 2 f s (position z)‖ :=
        mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)


lemma phase_kernel_plus_const_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) (CE : ℝ)
    (hCE0 : 0 ≤ CE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun z : Phase =>
        (‖rieszKernel 2 (x - position z)‖ + CE) ^ p) (vlasovMeasure f s) ∧
      (∫ z : Phase, (‖rieszKernel 2 (x - position z)‖ + CE) ^ p
        ∂(vlasovMeasure f s)) ≤ C := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨Ck, hCk0, hCk⟩ := phase_rieszKernel_pow_integral_bound hbase hp0 hp3
  let C : ℝ := (2 : ℝ) ^ (p - 1) * (Ck + CE ^ p)
  have hC0 : 0 ≤ C := by
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    exact add_nonneg hCk0 (Real.rpow_nonneg hCE0 p)
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    pl_vlasovMeasure_isProbabilityMeasure hbase hs
  have hK_int_vol := (hCk s hs x).1
  have hK_int_mu : Integrable (fun z : Phase => ‖rieszKernel 2 (x - position z)‖ ^ p)
      (vlasovMeasure f s) := by
    rw [pl_vlasov_integrable hbase hs]
    have : (fun z : Phase => f s z • ‖rieszKernel 2 (x - position z)‖ ^ p)
        = fun z : Phase => f s z * ‖rieszKernel 2 (x - position z)‖ ^ p := by
      funext z; rw [smul_eq_mul]
    rw [this]
    exact hK_int_vol
  have hconst_int : Integrable (fun _ : Phase => CE ^ p) (vlasovMeasure f s) :=
    integrable_const _
  have hmajor_int : Integrable (fun z : Phase =>
      (2 : ℝ) ^ (p - 1) * (‖rieszKernel 2 (x - position z)‖ ^ p + CE ^ p))
      (vlasovMeasure f s) :=
    (hK_int_mu.add hconst_int).const_mul _
  have hmeas : Measurable (fun z : Phase =>
      (‖rieszKernel 2 (x - position z)‖ + CE) ^ p) := by
    have hsub : Measurable (fun z : Phase => x - position z) :=
      measurable_const.sub measurable_fst
    have hK := ((pr_rieszKernel_measurable 2).comp hsub).norm
    exact ((hK.add measurable_const).pow_const p)
  have hmono_fun : (fun z : Phase =>
      (‖rieszKernel 2 (x - position z)‖ + CE) ^ p) ≤
      fun z : Phase =>
        (2 : ℝ) ^ (p - 1) * (‖rieszKernel 2 (x - position z)‖ ^ p + CE ^ p) := by
    intro z
    have htwo := two_add_rpow_le (p := p) (x := ‖rieszKernel 2 (x - position z)‖) (y := CE)
      hp1 (norm_nonneg _) hCE0
    exact htwo
  have hint : Integrable (fun z : Phase =>
      (‖rieszKernel 2 (x - position z)‖ + CE) ^ p) (vlasovMeasure f s) := by
    refine Integrable.mono' hmajor_int hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
      (add_nonneg (norm_nonneg _) hCE0) _)]
    exact hmono_fun z
  refine ⟨hint, ?_⟩
  have hmono := integral_mono hint hmajor_int hmono_fun
  have hK_eval : (∫ z : Phase, ‖rieszKernel 2 (x - position z)‖ ^ p
      ∂(vlasovMeasure f s)) ≤ Ck := by
    rw [pl_vlasov_integral hbase hs]
    have : (fun z : Phase => f s z • ‖rieszKernel 2 (x - position z)‖ ^ p)
        = fun z : Phase => f s z * ‖rieszKernel 2 (x - position z)‖ ^ p := by
      funext z; rw [smul_eq_mul]
    rw [this]
    exact (hCk s hs x).2
  have hconst_eval : (∫ _z : Phase, CE ^ p ∂(vlasovMeasure f s)) = CE ^ p := by
    rw [integral_const]
    simp
  have hmajor_eval : (∫ z : Phase,
      (2 : ℝ) ^ (p - 1) * (‖rieszKernel 2 (x - position z)‖ ^ p + CE ^ p)
      ∂(vlasovMeasure f s)) ≤ C := by
    rw [integral_const_mul, integral_add hK_int_mu hconst_int, hconst_eval]
    have := hK_eval
    calc (2 : ℝ) ^ (p - 1) *
          ((∫ z : Phase, ‖rieszKernel 2 (x - position z)‖ ^ p
            ∂(vlasovMeasure f s)) + CE ^ p)
        ≤ (2 : ℝ) ^ (p - 1) * (Ck + CE ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) _)
      _ = C := rfl
  exact hmono.trans hmajor_eval


lemma force_kernel_prod_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      Integrable (fun q : Phase × Phase =>
        ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p)
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      (∫ q : Phase × Phase,
        ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := riesz_force_kernel_pow_integral_bound hbase hp1 hp3
  refine ⟨C, hC0, fun s hs => ?_⟩
  let μ : Measure Phase := vlasovMeasure f s
  haveI hprob : IsProbabilityMeasure μ := pl_vlasovMeasure_isProbabilityMeasure hbase hs
  let F : Phase × Phase → ℝ := fun q =>
    ‖rieszKernel 2 (position q.1 - position q.2) -
      rieszField 2 f s (position q.1)‖ ^ p
  have hpospos : Measurable (fun q : Phase × Phase => position q.1) :=
    measurable_fst.comp measurable_fst
  have hpospos2 : Measurable (fun q : Phase × Phase => position q.2) :=
    measurable_fst.comp measurable_snd
  have hK_meas : Measurable (fun q : Phase × Phase =>
      rieszKernel 2 (position q.1 - position q.2)) :=
    (pr_rieszKernel_measurable 2).comp (hpospos.sub hpospos2)
  have hE_meas : Measurable (fun q : Phase × Phase =>
      rieszField 2 f s (position q.1)) := by
    have hfield := pl_field_measurable hbase hs
    exact hfield.comp hpospos
  have hF_meas : Measurable F :=
    ((hK_meas.sub hE_meas).norm).pow_const p
  have hinner_all : ∀ z : Phase, Integrable (fun z' : Phase => F (z, z')) μ := by
    intro z
    simpa [F, μ] using (hC s hs (position z)).1
  have houter_meas : AEStronglyMeasurable (fun z : Phase =>
      ∫ z' : Phase, ‖F (z, z')‖ ∂μ) μ := by
    exact hF_meas.norm.aestronglyMeasurable.integral_prod_right'
  have houter_int : Integrable (fun z : Phase => ∫ z' : Phase, ‖F (z, z')‖ ∂μ) μ := by
    refine Integrable.mono' (integrable_const C) houter_meas ?_
    filter_upwards with z
    have hnonneg : 0 ≤ ∫ z' : Phase, ‖F (z, z')‖ ∂μ :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hFnn : ∀ z' : Phase, ‖F (z, z')‖ = F (z, z') := by
      intro z'
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc (∫ z' : Phase, ‖F (z, z')‖ ∂μ)
        = ∫ z' : Phase, F (z, z') ∂μ := by
          apply integral_congr_ae
          filter_upwards with z'
          exact hFnn z'
      _ ≤ C := by simpa [F, μ] using (hC s hs (position z)).2
  have hprod_int : Integrable F (μ.prod μ) := by
    exact (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hinner_all, houter_int⟩
  have hprod_int' : Integrable (fun q : Phase × Phase =>
      ‖rieszKernel 2 (position q.1 - position q.2) -
        rieszField 2 f s (position q.1)‖ ^ p)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    simpa [F, μ] using hprod_int
  refine ⟨hprod_int', ?_⟩
  have hval : (∫ q : Phase × Phase, F q ∂(μ.prod μ))
      = ∫ z : Phase, ∫ z' : Phase, F (z, z') ∂μ ∂μ := by
    rw [integral_prod F hprod_int]
  rw [show (∫ q : Phase × Phase,
        ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)))
      = ∫ q : Phase × Phase, F q ∂(μ.prod μ) from rfl]
  rw [hval]
  have hinner_fun_int : Integrable (fun z : Phase =>
      ∫ z' : Phase, F (z, z') ∂μ) μ := by
    have h := hprod_int.integral_prod_left
    simpa [F] using h
  have hmono := integral_mono hinner_fun_int (integrable_const C)
    (fun z => by simpa [F, μ] using (hC s hs (position z)).2)
  simpa using hmono

lemma plPairH_product_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a : ℝ → Phase → ℝ),
        IsBackwardTest 2 T f Φ a →
        ∀ (A : ℝ), IsCbOneBound (a s) A →
          let b : Phase → ℝ := plPhysTest Φ a s
          let H : Phase → Phase → ℝ := plPairH f b s
          let μ : Measure Phase := vlasovMeasure f s
          Integrable (fun q : Phase × Phase => |H q.1 q.2| ^ p) (μ.prod μ) ∧
          (∫ q : Phase × Phase, |H q.1 q.2| ^ p ∂(μ.prod μ)) ≤ C * A ^ p := by
  obtain ⟨M, hM0, hM⟩ := plPhysTest_fderiv_uniform_bound hbase hframe
  obtain ⟨CF, hCF0, hCF⟩ := force_kernel_prod_bound hbase hp1 hp3
  refine ⟨M ^ p * CF, mul_nonneg (Real.rpow_nonneg hM0 p) hCF0, ?_⟩
  intro s hs a ha A hA
  let b : Phase → ℝ := plPhysTest Φ a s
  let H : Phase → Phase → ℝ := plPairH f b s
  let μ : Measure Phase := vlasovMeasure f s
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hM_s := hM s hs a A hA
  let Kc : ℝ := (A * M) ^ p
  have hKc0 : 0 ≤ Kc := Real.rpow_nonneg (mul_nonneg hA.1 hM0) p
  constructor
  · -- integrability of |H|^p on the product
    have hF_int := (hCF s hsT).1
    have hmajor_int : Integrable (fun q : Phase × Phase =>
        Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p) (μ.prod μ) :=
      hF_int.const_mul Kc
    have hHpoint : ∀ q : Phase × Phase,
        ‖|H q.1 q.2| ^ p‖ ≤ Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p := by
      intro q
      have hH_abs : |H q.1 q.2| ≤ (A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ := by
        have h := plPairH_abs_le hbase hframe hs hA hM0 hM_s q.1 q.2
        simpa [H, b] using h
      have hHpow : |H q.1 q.2| ^ p ≤
          ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hH_abs (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
      have hmul : ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖) ^ p =
          Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖ ^ p := by
        rw [Real.mul_rpow (mul_nonneg hA.1 hM0) (norm_nonneg _)]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hHpow.trans_eq hmul
    have hH_meas : Measurable (fun q : Phase × Phase => |H q.1 q.2| ^ p) := by
      -- joint measurability of H
      have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hsT
      have hL_cont : Continuous (fun z : Phase => fderiv ℝ b z) :=
        hb_cd.continuous_fderiv one_ne_zero
      have hL_meas : Measurable (fun q : Phase × Phase => fderiv ℝ b q.1) :=
        hL_cont.measurable.comp measurable_fst
      have hpospos : Measurable (fun q : Phase × Phase => position q.1) :=
        measurable_fst.comp measurable_fst
      have hpospos2 : Measurable (fun q : Phase × Phase => position q.2) :=
        measurable_fst.comp measurable_snd
      have hK_meas : Measurable (fun q : Phase × Phase =>
          rieszKernel 2 (position q.1 - position q.2)) :=
        (pr_rieszKernel_measurable 2).comp (hpospos.sub hpospos2)
      have hE_meas : Measurable (fun q : Phase × Phase =>
          rieszField 2 f s (position q.1)) := by
        exact (pl_field_measurable hbase hsT).comp hpospos
      have hV_meas : Measurable (fun q : Phase × Phase =>
          (((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1))))) :=
        measurable_const.prodMk (hK_meas.sub hE_meas)
      have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Phase => r.1 r.2) :=
        continuous_fst.clm_apply continuous_snd
      have hH_uncurry : Measurable (Function.uncurry H) := by
        have hEq : Function.uncurry H = fun q : Phase × Phase =>
            (fderiv ℝ b q.1) ((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1))) := by
          funext q
          simp [Function.uncurry, H, plPairH, plVelDeriv_apply, b]
        rw [hEq]
        exact heval.measurable.comp (hL_meas.prodMk hV_meas)
      exact ((continuous_abs.measurable.comp hH_uncurry).pow_const p)
    refine Integrable.mono' hmajor_int hH_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hHpoint)
  · -- integral bound
    have hF_int := (hCF s hsT).1
    have hmajor_int : Integrable (fun q : Phase × Phase =>
        Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1)‖ ^ p) (μ.prod μ) :=
      hF_int.const_mul Kc
    have hH_meas : Measurable (fun q : Phase × Phase => |H q.1 q.2| ^ p) := by
      have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hsT
      have hL_cont : Continuous (fun z : Phase => fderiv ℝ b z) :=
        hb_cd.continuous_fderiv one_ne_zero
      have hL_meas : Measurable (fun q : Phase × Phase => fderiv ℝ b q.1) :=
        hL_cont.measurable.comp measurable_fst
      have hpospos : Measurable (fun q : Phase × Phase => position q.1) :=
        measurable_fst.comp measurable_fst
      have hpospos2 : Measurable (fun q : Phase × Phase => position q.2) :=
        measurable_fst.comp measurable_snd
      have hK_meas : Measurable (fun q : Phase × Phase =>
          rieszKernel 2 (position q.1 - position q.2)) :=
        (pr_rieszKernel_measurable 2).comp (hpospos.sub hpospos2)
      have hE_meas : Measurable (fun q : Phase × Phase =>
          rieszField 2 f s (position q.1)) :=
        (pl_field_measurable hbase hsT).comp hpospos
      have hV_meas : Measurable (fun q : Phase × Phase =>
          (((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1))))) :=
        measurable_const.prodMk (hK_meas.sub hE_meas)
      have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Phase => r.1 r.2) :=
        continuous_fst.clm_apply continuous_snd
      have hH_uncurry : Measurable (Function.uncurry H) := by
        have hEq : Function.uncurry H = fun q : Phase × Phase =>
            (fderiv ℝ b q.1) ((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1))) := by
          funext q
          simp [Function.uncurry, H, plPairH, plVelDeriv_apply, b]
        rw [hEq]
        exact heval.measurable.comp (hL_meas.prodMk hV_meas)
      exact ((continuous_abs.measurable.comp hH_uncurry).pow_const p)
    have hH_int : Integrable (fun q : Phase × Phase => |H q.1 q.2| ^ p)
        (μ.prod μ) := by
      have hHpoint : ∀ q : Phase × Phase,
          ‖|H q.1 q.2| ^ p‖ ≤ Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖ ^ p := by
        intro q
        have hH_abs : |H q.1 q.2| ≤ (A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖ := by
          have h := plPairH_abs_le hbase hframe hs hA hM0 hM_s q.1 q.2
          simpa [H, b] using h
        have hHpow : |H q.1 q.2| ^ p ≤
            ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hH_abs (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
        have hmul : ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖) ^ p =
            Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖ ^ p := by
          rw [Real.mul_rpow (mul_nonneg hA.1 hM0) (norm_nonneg _)]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact hHpow.trans_eq hmul
      exact Integrable.mono' hmajor_int hH_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hHpoint)
    refine le_trans (integral_mono hH_int hmajor_int
      (fun q : Phase × Phase => by
        have hH_abs : |H q.1 q.2| ≤ (A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖ := by
          have h := plPairH_abs_le hbase hframe hs hA hM0 hM_s q.1 q.2
          simpa [H, b] using h
        have hHpow : |H q.1 q.2| ^ p ≤
            ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hH_abs (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
        have hmul : ((A * M) * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖) ^ p =
            Kc * ‖rieszKernel 2 (position q.1 - position q.2) -
              rieszField 2 f s (position q.1)‖ ^ p := by
          rw [Real.mul_rpow (mul_nonneg hA.1 hM0) (norm_nonneg _)]
        exact hHpow.trans_eq hmul)) ?_
    rw [integral_const_mul]
    have hI := (hCF s hsT).2
    calc Kc * (∫ q : Phase × Phase,
          ‖rieszKernel 2 (position q.1 - position q.2) -
            rieszField 2 f s (position q.1)‖ ^ p ∂(μ.prod μ))
        ≤ Kc * CF := mul_le_mul_of_nonneg_left hI hKc0
      _ = M ^ p * CF * A ^ p := by
          simp only [Kc]
          rw [Real.mul_rpow hA.1 hM0]
          ring


lemma plPairH_slice_bounds {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a : ℝ → Phase → ℝ),
        IsBackwardTest 2 T f Φ a →
        ∀ (A : ℝ), IsCbOneBound (a s) A →
          let b : Phase → ℝ := plPhysTest Φ a s
          let H : Phase → Phase → ℝ := plPairH f b s
          let μ : Measure Phase := vlasovMeasure f s
          (∀ z' : Phase, Integrable (fun z : Phase => |H z z'| ^ p) μ ∧
            (∫ z : Phase, |H z z'| ^ p ∂μ) ≤ C * A ^ p) ∧
          (∀ z : Phase, Integrable (fun z' : Phase => |H z z'| ^ p) μ ∧
            (∫ z' : Phase, |H z z'| ^ p ∂μ) ≤ C * A ^ p) := by
  obtain ⟨M, hM0, hM⟩ := plPhysTest_fderiv_uniform_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  obtain ⟨Cforce, hCforce0, hCforce⟩ := riesz_force_kernel_pow_integral_bound hbase hp1 hp3
  obtain ⟨Cplus, hCplus0, hCplus⟩ := phase_kernel_plus_const_bound (f := f) hbase hp1 hp3 CE hCE0
  refine ⟨M ^ p * (Cforce + Cplus), mul_nonneg (Real.rpow_nonneg hM0 p) (add_nonneg hCforce0 hCplus0), ?_⟩
  intro s hs a ha A hA
  let b : Phase → ℝ := plPhysTest Φ a s
  let H : Phase → Phase → ℝ := plPairH f b s
  let μ : Measure Phase := vlasovMeasure f s
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hM_s := hM s hs a A hA
  have hAM0 : 0 ≤ A * M := mul_nonneg hA.1 hM0
  constructor
  · -- first slice: fix z', integrate z
    intro z'
    let x' : Pos := position z'
    have hbound_z : ∀ z : Phase, |H z z'| ^ p ≤
        ((A * M) * (‖rieszKernel 2 (x' - position z)‖ + CE)) ^ p := by
      intro z
      have hH_abs : |H z z'| ≤ (A * M) * ‖rieszKernel 2 (position z - position z') -
          rieszField 2 f s (position z)‖ := by
        have h := plPairH_abs_le hbase hframe hs hA hM0 hM_s z z'
        simpa [H, b] using h
      have hforce_le : ‖rieszKernel 2 (position z - position z') -
          rieszField 2 f s (position z)‖ ≤
          ‖rieszKernel 2 (x' - position z)‖ + CE := by
        calc ‖rieszKernel 2 (position z - position z') - rieszField 2 f s (position z)‖
            ≤ ‖rieszKernel 2 (position z - position z')‖ +
                ‖rieszField 2 f s (position z)‖ := norm_sub_le _ _
          _ = ‖rieszKernel 2 (x' - position z)‖ + ‖rieszField 2 f s (position z)‖ := by
              congr 1
              rw [show position z - position z' = -(x' - position z) by
                dsimp [x']; abel, rieszKernel_neg, norm_neg]
          _ ≤ ‖rieszKernel 2 (x' - position z)‖ + CE := by
              gcongr; exact hCE s hsT (position z)
      have hle_mul : |H z z'| ≤ (A * M) *
          (‖rieszKernel 2 (x' - position z)‖ + CE) :=
        hH_abs.trans (mul_le_mul_of_nonneg_left hforce_le hAM0)
      exact Real.rpow_le_rpow (abs_nonneg _) hle_mul
        (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
    have hbase_new : Integrable (fun z : Phase =>
        (‖rieszKernel 2 (x' - position z)‖ + CE) ^ p) μ :=
      (hCplus s hsT x').1
    have hmajor_int : Integrable (fun z : Phase =>
        ((A * M) ^ p) * (‖rieszKernel 2 (x' - position z)‖ + CE) ^ p) μ :=
      hbase_new.const_mul _
    have hH_meas : Measurable (fun z : Phase => |H z z'| ^ p) := by
      have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hsT
      have hL_cont : Continuous (fun z : Phase => fderiv ℝ b z) :=
        hb_cd.continuous_fderiv one_ne_zero
      have hL_meas : Measurable (fun z : Phase => fderiv ℝ b z) :=
        hL_cont.measurable
      have hK_meas : Measurable (fun z : Phase =>
          rieszKernel 2 (position z - position z')) := by
        have hsub : Measurable (fun z : Phase => position z - position z') :=
          measurable_fst.sub measurable_const
        exact (pr_rieszKernel_measurable 2).comp hsub
      have hE_meas : Measurable (fun z : Phase =>
          rieszField 2 f s (position z)) :=
        (pl_field_measurable hbase hsT).comp measurable_fst
      have hV_meas : Measurable (fun z : Phase =>
          (((0 : Pos), (rieszKernel 2 (position z - position z') -
            rieszField 2 f s (position z))))) :=
        measurable_const.prodMk (hK_meas.sub hE_meas)
      have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Phase => r.1 r.2) :=
        continuous_fst.clm_apply continuous_snd
      have hH_meas_z : Measurable (fun z : Phase => H z z') := by
        have hEq : (fun z : Phase => H z z') = fun z : Phase =>
            (fderiv ℝ b z) ((0 : Pos), (rieszKernel 2 (position z - position z') -
              rieszField 2 f s (position z))) := by
          funext z
          simp [H, plPairH, plVelDeriv_apply, b]
        rw [hEq]
        exact heval.measurable.comp (hL_meas.prodMk hV_meas)
      exact (continuous_abs.measurable.comp hH_meas_z).pow_const p
    have hH_le_fun : (fun z : Phase => |H z z'| ^ p) ≤ fun z : Phase =>
        ((A * M) ^ p) * (‖rieszKernel 2 (x' - position z)‖ + CE) ^ p := by
      intro z
      have h := hbound_z z
      have hmul : ((A * M) * (‖rieszKernel 2 (x' - position z)‖ + CE)) ^ p =
          ((A * M) ^ p) * (‖rieszKernel 2 (x' - position z)‖ + CE) ^ p :=
        Real.mul_rpow hAM0 (add_nonneg (norm_nonneg _) hCE0)
      exact h.trans_eq hmul
    have hH_int : Integrable (fun z : Phase => |H z z'| ^ p) μ :=
      Integrable.mono' hmajor_int hH_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact hH_le_fun z)
    refine ⟨hH_int, ?_⟩
    have hmono := integral_mono hH_int hmajor_int hH_le_fun
    rw [integral_const_mul] at hmono
    have hI := (hCplus s hsT x').2
    have h1 : ((A * M) ^ p) * (∫ z : Phase,
          (‖rieszKernel 2 (x' - position z)‖ + CE) ^ p ∂μ) ≤
        ((A * M) ^ p) * Cplus :=
      mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hAM0 p)
    have h2 : ((A * M) ^ p) * Cplus ≤ M ^ p * (Cforce + Cplus) * A ^ p := by
      rw [Real.mul_rpow hA.1 hM0]
      have hnon : 0 ≤ M ^ p * Cforce * A ^ p :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 p) hCforce0) (Real.rpow_nonneg hA.1 p)
      calc A ^ p * M ^ p * Cplus = M ^ p * Cplus * A ^ p := by ring
        _ ≤ M ^ p * Cplus * A ^ p + M ^ p * Cforce * A ^ p := le_add_of_nonneg_right hnon
        _ = M ^ p * (Cforce + Cplus) * A ^ p := by ring
    exact hmono.trans (h1.trans h2)
  · -- second slice: fix z, integrate z'
    intro z
    let x : Pos := position z
    have hH_abs : ∀ z' : Phase, |H z z'| ≤
        (A * M) * ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖ := by
      intro z'
      have h := plPairH_abs_le hbase hframe hs hA hM0 hM_s z z'
      simpa [H, b, x] using h
    have hforce_int := (hCforce s hsT x).1
    have hmajor_int : Integrable (fun z' : Phase =>
        ((A * M) ^ p) * ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖ ^ p) μ :=
      hforce_int.const_mul _
    have hH_meas : Measurable (fun z' : Phase => |H z z'| ^ p) := by
      have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hsT
      have hL_cont : Continuous (fun w : Phase => fderiv ℝ b w) :=
        hb_cd.continuous_fderiv one_ne_zero
      have hL_meas : Measurable (fun z' : Phase => fderiv ℝ b z) := measurable_const
      have hK_meas : Measurable (fun z' : Phase =>
          rieszKernel 2 (position z - position z')) := by
        have hsub : Measurable (fun z' : Phase => position z - position z') :=
          measurable_const.sub measurable_fst
        exact (pr_rieszKernel_measurable 2).comp hsub
      have hE_meas : Measurable (fun z' : Phase =>
          rieszField 2 f s (position z)) := measurable_const
      have hV_meas : Measurable (fun z' : Phase =>
          (((0 : Pos), (rieszKernel 2 (position z - position z') -
            rieszField 2 f s (position z))))) :=
        measurable_const.prodMk (hK_meas.sub hE_meas)
      have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Phase => r.1 r.2) :=
        continuous_fst.clm_apply continuous_snd
      have hH_meas_z : Measurable (fun z' : Phase => H z z') := by
        have hEq : (fun z' : Phase => H z z') = fun z' : Phase =>
            (fderiv ℝ b z) ((0 : Pos), (rieszKernel 2 (position z - position z') -
              rieszField 2 f s (position z))) := by
          funext z'
          simp [H, plPairH, plVelDeriv_apply, b]
        rw [hEq]
        exact heval.measurable.comp (hL_meas.prodMk hV_meas)
      exact (continuous_abs.measurable.comp hH_meas_z).pow_const p
    have hH_le_fun : (fun z' : Phase => |H z z'| ^ p) ≤ fun z' : Phase =>
        ((A * M) ^ p) * ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖ ^ p := by
      intro z'
      have h := hH_abs z'
      have hpow := Real.rpow_le_rpow (abs_nonneg _) h
        (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
      have hmul : ((A * M) * ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖) ^ p =
          ((A * M) ^ p) * ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖ ^ p :=
        Real.mul_rpow hAM0 (norm_nonneg _)
      exact hpow.trans_eq hmul
    have hH_int : Integrable (fun z' : Phase => |H z z'| ^ p) μ :=
      Integrable.mono' hmajor_int hH_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact hH_le_fun z')
    refine ⟨hH_int, ?_⟩
    have hmono := integral_mono hH_int hmajor_int hH_le_fun
    rw [integral_const_mul] at hmono
    have hI := (hCforce s hsT x).2
    have h1 : ((A * M) ^ p) * (∫ z' : Phase,
          ‖rieszKernel 2 (x - position z') - rieszField 2 f s x‖ ^ p ∂μ) ≤
        ((A * M) ^ p) * Cforce :=
      mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hAM0 p)
    have h2 : ((A * M) ^ p) * Cforce ≤ M ^ p * (Cforce + Cplus) * A ^ p := by
      rw [Real.mul_rpow hA.1 hM0]
      have hnon : 0 ≤ M ^ p * Cplus * A ^ p :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hM0 p) hCplus0) (Real.rpow_nonneg hA.1 p)
      calc A ^ p * M ^ p * Cforce = M ^ p * Cforce * A ^ p := by ring
        _ ≤ M ^ p * Cforce * A ^ p + M ^ p * Cplus * A ^ p := le_add_of_nonneg_right hnon
        _ = M ^ p * (Cforce + Cplus) * A ^ p := by ring
    exact hmono.trans (h1.trans h2)


lemma plPairH_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (plPairH f (plPhysTest Φ a s) s)) := by
  let b : Phase → ℝ := plPhysTest Φ a s
  have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hs
  have hL_cont : Continuous (fun z : Phase => fderiv ℝ b z) :=
    hb_cd.continuous_fderiv one_ne_zero
  have hL_meas : Measurable (fun q : Phase × Phase => fderiv ℝ b q.1) :=
    hL_cont.measurable.comp measurable_fst
  have hpospos : Measurable (fun q : Phase × Phase => position q.1) :=
    measurable_fst.comp measurable_fst
  have hpospos2 : Measurable (fun q : Phase × Phase => position q.2) :=
    measurable_fst.comp measurable_snd
  have hK_meas : Measurable (fun q : Phase × Phase =>
      rieszKernel 2 (position q.1 - position q.2)) :=
    (pr_rieszKernel_measurable 2).comp (hpospos.sub hpospos2)
  have hE_meas : Measurable (fun q : Phase × Phase =>
      rieszField 2 f s (position q.1)) := by
    exact (pl_field_measurable hbase hs).comp hpospos
  have hV_meas : Measurable (fun q : Phase × Phase =>
      (((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
        rieszField 2 f s (position q.1))))) :=
    measurable_const.prodMk (hK_meas.sub hE_meas)
  have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Phase => r.1 r.2) :=
    continuous_fst.clm_apply continuous_snd
  have hEq : Function.uncurry (plPairH f b s) = fun q : Phase × Phase =>
      (fderiv ℝ b q.1) ((0 : Pos), (rieszKernel 2 (position q.1 - position q.2) -
        rieszField 2 f s (position q.1))) := by
    funext q
    simp [Function.uncurry, plPairH, plVelDeriv_apply, b]
  rw [hEq]
  exact heval.measurable.comp (hL_meas.prodMk hV_meas)

lemma plPairH_plain_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {a : ℝ → Phase → ℝ}
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {A : ℝ} (hA : IsCbOneBound (a s) A)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    let b : Phase → ℝ := plPhysTest Φ a s
    let H : Phase → Phase → ℝ := plPairH f b s
    let μ : Measure Phase := vlasovMeasure f s
    Integrable (Function.uncurry H) (μ.prod μ) := by
  intro b H μ
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  haveI hprob : IsProbabilityMeasure μ := pl_vlasovMeasure_isProbabilityMeasure hbase hsT
  obtain ⟨C, hC0, hC⟩ := plPairH_product_bound hbase hframe hp1 hp3
  have hHp_int : Integrable (fun q : Phase × Phase => |H q.1 q.2| ^ p) (μ.prod μ) :=
    (hC s hs a ha A hA).1
  have hH_meas : Measurable (Function.uncurry H) :=
    plPairH_measurable hbase hframe ha hsT
  exact integrable_of_integrable_abs_rpow (μ := μ.prod μ) hp1 hH_meas hHp_int

lemma plPairH_second_marginal_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (a : ℝ → Phase → ℝ),
        IsBackwardTest 2 T f Φ a →
        ∀ (A : ℝ), IsCbOneBound (a s) A →
          let b : Phase → ℝ := plPhysTest Φ a s
          let H : Phase → Phase → ℝ := plPairH f b s
          let μ : Measure Phase := vlasovMeasure f s
          let h2 : Phase → ℝ := fun z => ∫ y : Phase, H y z ∂μ
          (∀ z : Phase, |h2 z| ≤ C1 * A) ∧
          Integrable (fun z : Phase => |h2 z| ^ p) μ ∧
          (∫ z : Phase, |h2 z| ^ p ∂μ) ≤ C2 * A ^ p := by
  obtain ⟨Cb, hCb0, hCb⟩ := pl_bp_act_uniform_abs_bound hbase hframe
  refine ⟨Cb, Cb ^ p, hCb0, Real.rpow_nonneg hCb0 p, ?_⟩
  intro s hs a ha A hA
  let b : Phase → ℝ := plPhysTest Φ a s
  let H : Phase → Phase → ℝ := plPairH f b s
  let μ : Measure Phase := vlasovMeasure f s
  let h2 : Phase → ℝ := fun z => ∫ y : Phase, H y z ∂μ
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  haveI hprob : IsProbabilityMeasure μ := pl_vlasovMeasure_isProbabilityMeasure hbase hsT
  have hH_int : Integrable (Function.uncurry H) (μ.prod μ) :=
    plPairH_plain_integrable hbase hframe ha hs hA hp1 hp3
  have hh2_int : Integrable h2 μ := by
    have h := hH_int.integral_prod_right
    simpa [Function.uncurry, h2] using h
  have hpoint : ∀ z : Phase, |h2 z| ≤ Cb * A := by
    intro z
    have hEq := pl_pairH_second_marginal_eq hbase hframe ha hs z
    have h2z : h2 z = - bp_act f Φ s (a s) (Φ 0 s z) := by
      simpa [h2, H, b] using hEq
    rw [h2z, abs_neg]
    exact hCb s hs a A hA (Φ 0 s z)
  have hpow_point : ∀ z : Phase, |h2 z| ^ p ≤ (Cb * A) ^ p := by
    intro z
    exact Real.rpow_le_rpow (abs_nonneg _) (hpoint z)
      (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
  have hconst_int : Integrable (fun _ : Phase => (Cb * A) ^ p) μ := integrable_const _
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hh2_pow_int : Integrable (fun z : Phase => |h2 z| ^ p) μ := by
    refine Integrable.mono' hconst_int ?_ ?_
    · exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        hh2_int.aestronglyMeasurable.norm
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hpow_point z
  refine ⟨hpoint, hh2_pow_int, ?_⟩
  have hmono := integral_mono hh2_pow_int hconst_int hpow_point
  have hconst_eval : (∫ _z : Phase, (Cb * A) ^ p ∂μ) = (Cb * A) ^ p := by
    rw [integral_const]
    simp
  rw [hconst_eval] at hmono
  refine hmono.trans_eq ?_
  rw [Real.mul_rpow hCb0 hA.1]


lemma plPairH_h2_integral_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {a : ℝ → Phase → ℝ}
    (ha : IsBackwardTest 2 T f Φ a) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {A : ℝ} (hA : IsCbOneBound (a s) A)
    {p : ℝ} (hp1 : 1 ≤ p) (hp3 : 2 * p < 3) :
    let b : Phase → ℝ := plPhysTest Φ a s
    let H : Phase → Phase → ℝ := plPairH f b s
    let μ : Measure Phase := vlasovMeasure f s
    (∫ z : Phase, (∫ y : Phase, H y z ∂μ) ∂μ) = 0 := by
  intro b H μ
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have hH_int : Integrable (Function.uncurry H) (μ.prod μ) :=
    plPairH_plain_integrable hbase hframe ha hs hA hp1 hp3
  have hFub : (∫ z : Phase, ∫ y : Phase, H y z ∂μ ∂μ)
      = ∫ q : Phase × Phase, Function.uncurry H q ∂(μ.prod μ) := by
    have h := integral_prod_symm (Function.uncurry H) hH_int
    simpa [Function.uncurry] using h.symm
  rw [hFub]
  rw [integral_prod (Function.uncurry H) hH_int]
  have hinner' : ∀ x : Phase, (∫ y : Phase, H x y ∂μ) = 0 := by
    intro x
    have h := pl_pairH_first_marginal_zero hbase hframe ha hs x
    simpa [Function.uncurry, H, b, μ] using h
  simp [hinner']


lemma pairSumFin_eq_sum_erase {Ω : Type*} {N : ℕ} (h : Ω → Ω → ℝ) (Z : Fin N → Ω) :
    pairSumFin h Z = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j) := by
  unfold pairSumFin
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase (s := Finset.univ) (f := fun j : Fin N => if i = j then 0 else h (Z i) (Z j)) (a := i) ?_]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hj
    have hij : i ≠ j := fun h => hj.1 h.symm
    simp [hij]
  · simp

lemma pairSumFin_sub_marginal_eq {Ω : Type*} {N : ℕ} (h : Ω → Ω → ℝ) (g : Ω → ℝ)
    (Z : Fin N → Ω) :
    pairSumFin (fun z z' => h z z' - g z') Z =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)) -
        ((N : ℝ) - 1) * ∑ i : Fin N, g (Z i) := by
  rw [pairSumFin_eq_sum_erase]
  have hsplit : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (h (Z i) (Z j) - g (Z j))) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)) -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (Z j)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [show (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (h (Z i) (Z j) - g (Z j))) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (h (Z i) (Z j) - g (Z j)) from rfl]
  -- rewrite LHS summands
  have hleft : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (h (Z i) (Z j) - g (Z j))) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)) -
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g (Z j)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_sub_distrib]
  rw [hleft]
  congr 1
  have hinner : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i, g (Z j)) =
      (∑ j : Fin N, g (Z j)) - g (Z i) := by
    intro i
    exact Finset.sum_erase_eq_sub (s := Finset.univ) (f := fun j : Fin N => g (Z j))
      (a := i) (Finset.mem_univ i)
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ _i : Fin N, (∑ j : Fin N, g (Z j))) = (N : ℝ) * ∑ j : Fin N, g (Z j) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst]
  ring

end RieszChaos.ProofsB

namespace RieszChaos
open RieszChaos.ProofsB

theorem pathLoss_eq_field_m6 {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    (∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
            (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N =>
                pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) := by
  intro p hp43 hp32
  have hp1 : 1 ≤ p := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp3 : 2 * p < 3 := by linarith
  -- uniform constants depending only on p, profile, frame
  obtain ⟨Cprod, hCprod0, hCprod⟩ := plPairH_product_bound hbase hframe hp1 hp3
  obtain ⟨Cslice, hCslice0, hCslice⟩ := plPairH_slice_bounds hbase hframe hp1 hp3
  obtain ⟨C1h, C2h, hC1h0, hC2h0, hC2h⟩ := plPairH_second_marginal_bound hbase hframe hp1 hp3
  obtain ⟨Cbp, hCbp0, hCbp⟩ := pl_bp_act_uniform_abs_bound hbase hframe
  obtain ⟨Cre, hCre0, hCre⟩ := pl_field_residual_uniform_abs_bound hbase hframe
  let CK : ℝ := (2 : ℝ) ^ (p - 1) * (Cprod + C2h)
  have hCK0 : 0 ≤ CK :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg hCprod0 hC2h0)
  let CslK : ℝ := (2 : ℝ) ^ (p - 1) * (Cslice + C1h ^ p + C2h)
  have hCslK0 : 0 ≤ CslK := by
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    exact add_nonneg (add_nonneg hCslice0 (Real.rpow_nonneg hC1h0 p)) hC2h0
  let CA : ℝ := C1h + Cre
  have hCA0 : 0 ≤ CA := add_nonneg hC1h0 hCre0
  let Cpowe : ℝ := (2 : ℝ) ^ (p - 1) *
    (CA ^ p + (4 : ℝ) ^ (p + 1) * CK)
  have hCpowe0 : 0 ≤ Cpowe := by
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    exact add_nonneg (Real.rpow_nonneg hCA0 p)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCK0)
  refine ⟨Cpowe ^ (1 / p), Real.rpow_nonneg hCpowe0 _, ?_⟩
  intro N hN S hS s hsI a ha A hA
  have hNpos : 0 < N := hN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsT : s ∈ profileTimeInterval T := ⟨hsI.1, by linarith [hsI.2, hbase.hT]⟩
  let μ : Measure Phase := vlasovMeasure f s
  haveI hμprob : IsProbabilityMeasure μ := pl_vlasovMeasure_isProbabilityMeasure hbase hsT
  haveI hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    have h1 : oneParticleMeasure (f s) = μ := rfl
    unfold productLaw productMeasure
    rw [h1]
    infer_instance
  let b : Phase → ℝ := plPhysTest Φ a s
  let H : Phase → Phase → ℝ := plPairH f b s
  let h2 : Phase → ℝ := fun z => ∫ y : Phase, H y z ∂μ
  let KH : Phase → Phase → ℝ := fun z z' => H z z' - h2 z'
  let g3 : Phase → ℝ := fun z => plVelDeriv b z (rieszField 2 f s (position z))
  -- measurability of h2
  have h2_meas : Measurable h2 := by
    have hEq : h2 = fun z : Phase => - bp_act f Φ s (a s) (Φ 0 s z) := by
      funext z
      have hz := pl_pairH_second_marginal_eq hbase hframe ha hsI z
      simpa [h2, H, b, μ] using hz
    rw [hEq]
    obtain ⟨Cb2, hCb20, hCb2⟩ := bp_act_isCbOneBound_uniform hbase hframe
    have hg0 : ContDiff ℝ 1 (a s) := hA.2.1
    have hgval : ∀ z : Phase, |a s z| ≤ A := by
      intro z
      have h := hA.2.2 z
      have h0 : 0 ≤ ‖fderiv ℝ (a s) z‖ := norm_nonneg _
      linarith
    have hgd : ∀ z : Phase, ‖fderiv ℝ (a s) z‖ ≤ A := by
      intro z
      have h := hA.2.2 z
      have h0 : 0 ≤ |a s z| := abs_nonneg _
      linarith
    have hbp_cd : ContDiff ℝ 1 (bp_act f Φ s (a s)) :=
      (hCb2 s hsT (a s) A hg0 hgval hgd).2.1
    have hΦcont : Continuous (fun z : Phase => Φ 0 s z) := by
      have hc := hframe.characteristics.contDiffOn_backward.continuousOn
      have hmap : ContinuousOn (fun z : Phase => (s, z)) Set.univ :=
        continuousOn_const.prodMk continuousOn_id
      have hcomp := hc.comp hmap (fun z _ => ⟨hsT, Set.mem_univ _⟩)
      exact continuousOn_univ.mp hcomp
    exact (hbp_cd.continuous.measurable.comp hΦcont.measurable).neg
  -- measurability of H and KH
  have hH_meas : Measurable (Function.uncurry H) :=
    plPairH_measurable hbase hframe ha hsT
  have hKH_meas : Measurable (Function.uncurry KH) := by
    have hEq : Function.uncurry KH = fun q : Phase × Phase =>
        Function.uncurry H q - h2 q.2 := by
      funext q; simp [Function.uncurry, KH]
    rw [hEq]
    exact hH_meas.sub (h2_meas.comp measurable_snd)
  have hKH_meas_pair : Measurable (fun q : Phase × Phase => KH q.1 q.2) := hKH_meas
  have hKH_pow_meas : Measurable (fun q : Phase × Phase => |KH q.1 q.2| ^ p) :=
    (continuous_abs.measurable.comp hKH_meas).pow_const p
  -- data for H
  have hHprod := hCprod s hsI a ha A hA
  have hHslice := hCslice s hsI a ha A hA
  have hh2 := hC2h s hsI a ha A hA
  have hh2_abs : ∀ z : Phase, |h2 z| ≤ C1h * A := hh2.1
  have hh2_pow_int : Integrable (fun z : Phase => |h2 z| ^ p) μ := hh2.2.1
  have hh2_pow_bound : (∫ z : Phase, |h2 z| ^ p ∂μ) ≤ C2h * A ^ p := hh2.2.2
  have hh2_zero : (∫ z : Phase, h2 z ∂μ) = 0 :=
    plPairH_h2_integral_zero hbase hframe ha hsI hA hp1 hp3
  -- slice integrability and bounds for KH
  have hKH_slice_first : ∀ z' : Phase, Integrable (fun z : Phase => |KH z z'| ^ p) μ := by
    intro z'
    have hH_int := (hHslice.1 z').1
    have hh2p_int : Integrable (fun _ : Phase => |h2 z'| ^ p) μ := integrable_const _
    have hmajor : Integrable (fun z : Phase =>
        (2 : ℝ) ^ (p - 1) * (|H z z'| ^ p + |h2 z'| ^ p)) μ :=
      (hH_int.add hh2p_int).const_mul _
    have hKH_meas_z : Measurable (fun z : Phase => |KH z z'| ^ p) := by
      have hH_meas_z : Measurable (fun z : Phase => H z z') := by
        have hpair : Measurable (fun z : Phase => (z, z')) :=
          measurable_id.prodMk measurable_const
        simpa [Function.comp_def, Function.uncurry] using hH_meas.comp hpair
      exact ((continuous_abs.measurable.comp (hH_meas_z.sub measurable_const)).pow_const p)
    refine Integrable.mono' hmajor hKH_meas_z.aestronglyMeasurable ?_
    filter_upwards with z
    have hle : |KH z z'| ≤ |H z z'| + |h2 z'| := by
      simp only [KH]
      exact abs_sub_le_abs_add_abs _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
    have htwo := two_add_rpow_le (p := p) (x := |H z z'|) (y := |h2 z'|) hp1 (abs_nonneg _) (abs_nonneg _)
    exact hpow.trans htwo
  have hKH_slice_second : ∀ z : Phase, Integrable (fun z' : Phase => |KH z z'| ^ p) μ := by
    intro z
    have hH_int := (hHslice.2 z).1
    have hmajor : Integrable (fun z' : Phase =>
        (2 : ℝ) ^ (p - 1) * (|H z z'| ^ p + |h2 z'| ^ p)) μ :=
      (hH_int.add hh2_pow_int).const_mul _
    have hKH_meas_z : Measurable (fun z' : Phase => |KH z z'| ^ p) := by
      have hH_meas_z : Measurable (fun z' : Phase => H z z') := by
        have hpair : Measurable (fun z' : Phase => (z, z')) :=
          measurable_const.prodMk measurable_id
        simpa [Function.comp_def, Function.uncurry] using hH_meas.comp hpair
      exact ((continuous_abs.measurable.comp (hH_meas_z.sub h2_meas)).pow_const p)
    refine Integrable.mono' hmajor hKH_meas_z.aestronglyMeasurable ?_
    filter_upwards with z'
    have hle : |KH z z'| ≤ |H z z'| + |h2 z'| := by
      simp only [KH]
      exact abs_sub_le_abs_add_abs _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
    have htwo := two_add_rpow_le (p := p) (x := |H z z'|) (y := |h2 z'|) hp1 (abs_nonneg _) (abs_nonneg _)
    exact hpow.trans htwo
  have hKH_prod_int : Integrable (fun q : Phase × Phase => |KH q.1 q.2| ^ p) (μ.prod μ) := by
    have hH_int := hHprod.1
    have hh2_prod : Integrable (fun q : Phase × Phase => |h2 q.2| ^ p) (μ.prod μ) := by
      have h := hh2_pow_int.comp_snd μ
      simpa [Function.comp_def] using h
    have hmajor : Integrable (fun q : Phase × Phase =>
        (2 : ℝ) ^ (p - 1) * (|H q.1 q.2| ^ p + |h2 q.2| ^ p)) (μ.prod μ) :=
      (hH_int.add hh2_prod).const_mul _
    refine Integrable.mono' hmajor hKH_pow_meas.aestronglyMeasurable ?_
    filter_upwards with q
    have hle : |KH q.1 q.2| ≤ |H q.1 q.2| + |h2 q.2| := by
      simp only [KH]
      exact abs_sub_le_abs_add_abs _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
    have htwo := two_add_rpow_le (p := p) (x := |H q.1 q.2|) (y := |h2 q.2|)
      hp1 (abs_nonneg _) (abs_nonneg _)
    exact hpow.trans htwo
  have hKH_prod_bound : (∫ q : Phase × Phase, |KH q.1 q.2| ^ p ∂(μ.prod μ)) ≤ CK * A ^ p := by
    have hH_int := hHprod.1
    have hh2_prod : Integrable (fun q : Phase × Phase => |h2 q.2| ^ p) (μ.prod μ) := by
      have h := hh2_pow_int.comp_snd μ
      simpa [Function.comp_def] using h
    have hmajor : Integrable (fun q : Phase × Phase =>
        (2 : ℝ) ^ (p - 1) * (|H q.1 q.2| ^ p + |h2 q.2| ^ p)) (μ.prod μ) :=
      (hH_int.add hh2_prod).const_mul _
    have hpoint : ∀ q : Phase × Phase, |KH q.1 q.2| ^ p ≤
        (2 : ℝ) ^ (p - 1) * (|H q.1 q.2| ^ p + |h2 q.2| ^ p) := by
      intro q
      have hle : |KH q.1 q.2| ≤ |H q.1 q.2| + |h2 q.2| := by
        simp only [KH]
        exact abs_sub_le_abs_add_abs _ _
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      have htwo := two_add_rpow_le (p := p) (x := |H q.1 q.2|) (y := |h2 q.2|)
        hp1 (abs_nonneg _) (abs_nonneg _)
      exact hpow.trans htwo
    have hmono := integral_mono hKH_prod_int hmajor hpoint
    have hh2_prod_eval : (∫ q : Phase × Phase, |h2 q.2| ^ p ∂(μ.prod μ))
        = ∫ z : Phase, |h2 z| ^ p ∂μ := by
      rw [integral_fun_snd (μ := μ) (ν := μ) (f := fun z : Phase => |h2 z| ^ p)]
      simp
    rw [integral_const_mul, integral_add hH_int hh2_prod, hh2_prod_eval] at hmono
    have h1 := hHprod.2
    have h2b := hh2_pow_bound
    calc (∫ q : Phase × Phase, |KH q.1 q.2| ^ p ∂(μ.prod μ))
        ≤ (2 : ℝ) ^ (p - 1) * ((∫ q : Phase × Phase, |H q.1 q.2| ^ p ∂(μ.prod μ)) +
            ∫ z : Phase, |h2 z| ^ p ∂μ) := hmono
      _ ≤ (2 : ℝ) ^ (p - 1) * (Cprod * A ^ p + C2h * A ^ p) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          exact add_le_add h1 h2b
      _ = CK * A ^ p := by
          simp only [CK]; ring
  -- centring of KH
  have hKH_cent_first : ∀ z : Phase, (∫ z' : Phase, KH z z' ∂μ) = 0 := by
    intro z
    have hH_slice_int : Integrable (fun z' : Phase => H z z') μ := by
      have hpair_meas : Measurable (fun z' : Phase => H z z') := by
        have hpair : Measurable (fun z' : Phase => (z, z')) :=
          measurable_const.prodMk measurable_id
        simpa [Function.comp_def, Function.uncurry] using hH_meas.comp hpair
      exact integrable_of_integrable_abs_rpow hp1 hpair_meas (hHslice.2 z).1
    have hh2_int : Integrable h2 μ := by
      have h := hh2_pow_int
      -- h2 is integrable from hh2_pow_int via |h2| <= 1 + |h2|^p
      refine Integrable.mono' (g := fun z => 1 + |h2 z| ^ p)
        ((integrable_const 1).add hh2_pow_int) ?_ ?_
      · exact h2_meas.aestronglyMeasurable
      · filter_upwards with w
        rw [Real.norm_eq_abs]
        have h0 : 0 ≤ |h2 w| := abs_nonneg _
        by_cases hle1 : |h2 w| ≤ 1
        · linarith [Real.rpow_nonneg h0 p]
        · have hge1 : 1 ≤ |h2 w| := le_of_not_ge hle1
          have hpw : |h2 w| ≤ |h2 w| ^ p := by
            simpa using Real.self_le_rpow_of_one_le hge1 hp1
          linarith
    have h1 := integral_sub hH_slice_int hh2_int
    simp only [KH]
    rw [integral_sub hH_slice_int hh2_int]
    have hH0 := pl_pairH_first_marginal_zero hbase hframe ha hsI z
    have hH0' : (∫ z' : Phase, H z z' ∂μ) = 0 := by simpa [H, b, μ] using hH0
    rw [hH0', hh2_zero]
    simp
  have hKH_cent_second : ∀ z' : Phase, (∫ z : Phase, KH z z' ∂μ) = 0 := by
    intro z'
    have hH_slice_int : Integrable (fun z : Phase => H z z') μ := by
      have hpair_meas : Measurable (fun z : Phase => H z z') := by
        have hpair : Measurable (fun z : Phase => (z, z')) :=
          measurable_id.prodMk measurable_const
        simpa [Function.comp_def, Function.uncurry] using hH_meas.comp hpair
      exact integrable_of_integrable_abs_rpow hp1 hpair_meas (hHslice.1 z').1
    have hconst_int : Integrable (fun _ : Phase => h2 z') μ := integrable_const _
    simp only [KH]
    rw [integral_sub hH_slice_int hconst_int]
    have hh2_def : (∫ z : Phase, H z z' ∂μ) = h2 z' := rfl
    rw [hh2_def, integral_const]
    simp
  -- apply pair_sum_bound_fin to KH
  have hPair := pair_sum_bound_fin (μ := μ) (p := p) (h := KH) hp1 hp2
    hKH_meas hKH_cent_second hKH_cent_first hKH_slice_first hKH_slice_second hKH_prod_int N
  -- decomposition in terms of centered pair sum
  let G1 : Config N → ℝ := fun Z =>
    - (N : ℝ) ^ (-(3 / 2 : ℝ)) * (∑ i : Fin N, h2 (Z i))
      - (N : ℝ) ^ (-(3 / 2 : ℝ)) * (∑ i : Fin N, g3 (Z i))
  let G2 : Config N → ℝ := fun Z =>
    (N : ℝ) ^ (-(3 / 2 : ℝ)) * pairSumFin KH Z
  have hae : (fun Z : Config N =>
        pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
      =ᵐ[productLaw f s N] fun Z => G1 Z + G2 Z := by
    filter_upwards [compl_mem_ae_iff.mpr (pl_productLaw_collisionSet_eq_zero hbase hsI N)]
      with Z hZnot
    have hZfree : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZnot
    have hcent := plTransportDeriv_eq_centered hbase hframe ha hS hZfree hsI hNpos
    have hLD : pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z =
        plTransportDeriv T S Φ a s Z := rfl
    rw [hLD, hcent]
    simp only [G1, G2, KH, b, H, h2, g3, μ]
    rw [pairSumFin_sub_marginal_eq (plPairH f (plPhysTest Φ a s) s)
      (fun z => ∫ y : Phase, plPairH f (plPhysTest Φ a s) s y z
        ∂(vlasovMeasure f s)) Z]
    ring
  -- pointwise bounds for G1
  have hh2_sum_bound : ∀ Z : Config N,
      |∑ i : Fin N, h2 (Z i)| ≤ (N : ℝ) * (C1h * A) := by
    intro Z
    calc |∑ i : Fin N, h2 (Z i)| ≤ ∑ i : Fin N, |h2 (Z i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (C1h * A) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hh2_abs (Z i)
      _ = (N : ℝ) * (C1h * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hg3_bound : ∀ Z : Config N,
      |∑ i : Fin N, g3 (Z i)| ≤ (N : ℝ) * (Cre * A) := by
    intro Z
    calc |∑ i : Fin N, g3 (Z i)| ≤ ∑ i : Fin N, |g3 (Z i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (Cre * A) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hCre s hsI a A hA (Z i)
      _ = (N : ℝ) * (Cre * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hG1_point : ∀ Z : Config N,
      |G1 Z| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * (CA * A) := by
    intro Z
    have hNneg : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hNposR.le _
    have hsumabs : |(∑ i : Fin N, h2 (Z i)) + (∑ i : Fin N, g3 (Z i))| ≤
        (N : ℝ) * ((C1h + Cre) * A) := by
      calc |(∑ i : Fin N, h2 (Z i)) + (∑ i : Fin N, g3 (Z i))|
          ≤ |∑ i : Fin N, h2 (Z i)| + |∑ i : Fin N, g3 (Z i)| := abs_add_le _ _
        _ ≤ (N : ℝ) * (C1h * A) + (N : ℝ) * (Cre * A) :=
            add_le_add (hh2_sum_bound Z) (hg3_bound Z)
        _ = (N : ℝ) * ((C1h + Cre) * A) := by ring
    calc |G1 Z|
        = (N : ℝ) ^ (-(3 / 2 : ℝ)) *
            |(∑ i : Fin N, h2 (Z i)) + (∑ i : Fin N, g3 (Z i))| := by
          have hEq : G1 Z = -((N : ℝ) ^ (-(3 / 2 : ℝ)) *
              ((∑ i : Fin N, h2 (Z i)) + (∑ i : Fin N, g3 (Z i)))) := by
            simp only [G1]
            ring
          rw [hEq, abs_neg, abs_mul, abs_of_nonneg hNneg]
      _ ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * ((C1h + Cre) * A)) :=
          mul_le_mul_of_nonneg_left hsumabs hNneg
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (CA * A) := by
          have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) =
              (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            calc (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)
                = (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (N : ℝ) ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hNposR _ _).symm
              _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
          rw [show (N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) * ((C1h + Cre) * A)) =
              ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)) * ((C1h + Cre) * A) by ring]
          rw [hpow]
  -- G1, G2, D measurability/integrability
  have hG1_meas : Measurable G1 := by
    have hsum1 : Measurable (fun Z : Config N => ∑ i : Fin N, h2 (Z i)) := by
      apply Finset.measurable_fun_sum
      intro i hi
      exact h2_meas.comp (measurable_pi_apply i)
    have hsum2 : Measurable (fun Z : Config N => ∑ i : Fin N, g3 (Z i)) := by
      apply Finset.measurable_fun_sum
      intro i hi
      -- g3 measurable
      have hg3_meas : Measurable g3 := by
        have hb_cd : ContDiff ℝ 1 b := plPhysTest_contDiff hframe ha hsT
        have hL_cont : Continuous (fun z : Phase => fderiv ℝ b z) :=
          hb_cd.continuous_fderiv one_ne_zero
        have hE_meas : Measurable (fun z : Phase =>
            rieszField 2 f s (position z)) :=
          (pl_field_measurable hbase hsT).comp measurable_fst
        have heval : Continuous (fun r : (Phase →L[ℝ] ℝ) × Pos => r.1 ((0 : Pos), r.2)) := by
          have hclm : Continuous (fun r : (Phase →L[ℝ] ℝ) × Pos =>
              (r.1.comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
            continuous_fst.clm_comp continuous_const
          exact hclm.clm_apply continuous_snd
        simp only [g3, plVelDeriv]
        exact heval.measurable.comp (hL_cont.measurable.comp measurable_id |>.prodMk hE_meas)
      exact hg3_meas.comp (measurable_pi_apply i)
    exact (measurable_const.mul hsum1).sub (measurable_const.mul hsum2)
  have hG2_meas : Measurable G2 := by
    have hpmeas : Measurable (fun Z : Config N => pairSumFin KH Z) := by
      apply Finset.measurable_fun_sum
      intro i hi
      apply Finset.measurable_fun_sum
      intro j hj
      by_cases hij : i = j
      · subst j; simp only [if_pos rfl]; exact measurable_const
      · simp only [if_neg hij]
        exact measurable_pair_eval_fin hKH_meas i j
    exact measurable_const.mul hpmeas
  -- G1^p integrable and bound
  let CAg : ℝ := CA * A
  have hCAg0 : 0 ≤ CAg := mul_nonneg hCA0 hA.1
  have hG1_pow_int : Integrable (fun Z : Config N => |G1 Z| ^ p) (productLaw f s N) := by
    have hconst_int : Integrable
        (fun _ : Config N => ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p) (productLaw f s N) :=
      integrable_const _
    refine Integrable.mono' hconst_int ?_ ?_
    · exact (((continuous_abs.measurable.comp hG1_meas).pow_const p).aestronglyMeasurable)
    · filter_upwards with Z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have hpow := Real.rpow_le_rpow (abs_nonneg _) (hG1_point Z) hp0.le
      have hmul : ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (CA * A)) ^ p =
          ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p := rfl
      exact hpow.trans_eq hmul
  have hG1_pow_bound : (∫ Z : Config N, |G1 Z| ^ p ∂(productLaw f s N))
      ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p := by
    have hconst_int : Integrable
        (fun _ : Config N => ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p) (productLaw f s N) :=
      integrable_const _
    have hpoint : ∀ Z : Config N, |G1 Z| ^ p ≤
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p := by
      intro Z
      have hpow := Real.rpow_le_rpow (abs_nonneg _) (hG1_point Z) hp0.le
      exact hpow
    have hmono := integral_mono hG1_pow_int hconst_int hpoint
    simpa [probReal_univ] using hmono
  -- G2^p integrable and bound
  have hG2_pow_int : Integrable (fun Z : Config N => |G2 Z| ^ p) (productLaw f s N) := by
    have hNneg : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hNposR.le _
    have hEq : (fun Z : Config N => |G2 Z| ^ p) =
        fun Z => ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p * |pairSumFin KH Z| ^ p := by
      funext Z
      simp only [G2]
      rw [abs_mul, abs_of_nonneg hNneg]
      rw [Real.mul_rpow hNneg (abs_nonneg (pairSumFin KH Z))]
    rw [hEq]
    exact hPair.1.const_mul _
  have hG2_pow_bound : (∫ Z : Config N, |G2 Z| ^ p ∂(productLaw f s N))
      ≤ ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p *
          ((4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * (CK * A ^ p)) := by
    have hNneg : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hNposR.le _
    have hEq : (fun Z : Config N => |G2 Z| ^ p) =
        fun Z => ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p * |pairSumFin KH Z| ^ p := by
      funext Z
      simp only [G2]
      rw [abs_mul, abs_of_nonneg hNneg]
      rw [Real.mul_rpow hNneg (abs_nonneg (pairSumFin KH Z))]
    rw [hEq, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hNneg p)
    have hPairB := hPair.2
    -- hPairB bound with CK*A^p instead of I_K
    calc (∫ Z : Config N, |pairSumFin KH Z| ^ p ∂(productLaw f s N))
        ≤ (4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 *
            (∫ q : Phase × Phase, |KH q.1 q.2| ^ p ∂(μ.prod μ)) := hPairB
      _ ≤ (4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * (CK * A ^ p) := by
          apply mul_le_mul_of_nonneg_left hKH_prod_bound
          exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)
  -- sum majorant and D
  have hSum_pow_int : Integrable (fun Z : Config N => |G1 Z + G2 Z| ^ p)
      (productLaw f s N) := by
    have hmajor : Integrable (fun Z : Config N =>
        (2 : ℝ) ^ (p - 1) * (|G1 Z| ^ p + |G2 Z| ^ p)) (productLaw f s N) :=
      (hG1_pow_int.add hG2_pow_int).const_mul _
    have hsum_meas : Measurable (fun Z : Config N => |G1 Z + G2 Z| ^ p) :=
      ((continuous_abs.measurable.comp (hG1_meas.add hG2_meas)).pow_const p)
    refine Integrable.mono' hmajor hsum_meas.aestronglyMeasurable ?_
    filter_upwards with Z
    have hle : |G1 Z + G2 Z| ≤ |G1 Z| + |G2 Z| := abs_add_le _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
    have htwo := two_add_rpow_le (p := p) (x := |G1 Z|) (y := |G2 Z|)
      hp1 (abs_nonneg _) (abs_nonneg _)
    exact hpow.trans htwo
  have hD_pow_int : Integrable (fun Z : Config N =>
      |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
      (productLaw f s N) := by
    have hcongr : (fun Z : Config N =>
        |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
        =ᵐ[productLaw f s N] fun Z => |G1 Z + G2 Z| ^ p := by
      filter_upwards [hae] with Z hZ
      rw [hZ]
    exact hSum_pow_int.congr hcongr.symm
  refine ⟨hD_pow_int, ?_⟩
  -- integral bound
  have hD_pow_bound : (∫ Z : Config N,
      |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p
      ∂(productLaw f s N))
      ≤ Cpowe * (N : ℝ) ^ (2 - 3 * p / 2) * A ^ p := by
    have hcongr : (∫ Z : Config N,
        |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p
        ∂(productLaw f s N))
        = ∫ Z : Config N, |G1 Z + G2 Z| ^ p ∂(productLaw f s N) := by
      apply integral_congr_ae
      filter_upwards [hae] with Z hZ
      rw [hZ]
    rw [hcongr]
    have hsum_bound : (∫ Z : Config N, |G1 Z + G2 Z| ^ p ∂(productLaw f s N))
        ≤ (2 : ℝ) ^ (p - 1) *
            ((∫ Z : Config N, |G1 Z| ^ p ∂(productLaw f s N)) +
             (∫ Z : Config N, |G2 Z| ^ p ∂(productLaw f s N))) := by
      have hmajor : Integrable (fun Z : Config N =>
          (2 : ℝ) ^ (p - 1) * (|G1 Z| ^ p + |G2 Z| ^ p)) (productLaw f s N) :=
        (hG1_pow_int.add hG2_pow_int).const_mul _
      have hpoint : ∀ Z : Config N, |G1 Z + G2 Z| ^ p ≤
          (2 : ℝ) ^ (p - 1) * (|G1 Z| ^ p + |G2 Z| ^ p) := by
        intro Z
        have hle : |G1 Z + G2 Z| ≤ |G1 Z| + |G2 Z| := abs_add_le _ _
        have hpow := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
        have htwo := two_add_rpow_le (p := p) (x := |G1 Z|) (y := |G2 Z|)
          hp1 (abs_nonneg _) (abs_nonneg _)
        exact hpow.trans htwo
      have hmono := integral_mono hSum_pow_int hmajor hpoint
      rw [integral_const_mul, integral_add hG1_pow_int hG2_pow_int] at hmono
      exact hmono
    have hG1s : ((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p ≤
        (N : ℝ) ^ (2 - 3 * p / 2) * CA ^ p * A ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hNposR.le _) hCAg0]
      have hpowN : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p ≤ (N : ℝ) ^ (2 - 3 * p / 2) := by
        rw [← Real.rpow_mul hNposR.le]
        have hexp : -(1 / 2 : ℝ) * p ≤ 2 - 3 * p / 2 := by linarith [show p ≤ 2 from hp2]
        exact Real.rpow_le_rpow_of_exponent_le hN1R hexp
      have hCAgp : CAg ^ p = CA ^ p * A ^ p := by
        simp only [CAg]; rw [Real.mul_rpow hCA0 hA.1]
      rw [hCAgp]
      have hnonnegN : 0 ≤ (N : ℝ) ^ (2 - 3 * p / 2) := Real.rpow_nonneg hNposR.le _
      have hnonnegCA : 0 ≤ CA ^ p := Real.rpow_nonneg hCA0 p
      have hnonnegA : 0 ≤ A ^ p := Real.rpow_nonneg hA.1 p
      calc ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p * (CA ^ p * A ^ p)
          = (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ p) * (CA ^ p * A ^ p) := rfl
        _ ≤ (N : ℝ) ^ (2 - 3 * p / 2) * (CA ^ p * A ^ p) :=
            mul_le_mul_of_nonneg_right hpowN (mul_nonneg hnonnegCA hnonnegA)
        _ = (N : ℝ) ^ (2 - 3 * p / 2) * CA ^ p * A ^ p := by ring
    have hG2s : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p *
          ((4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * (CK * A ^ p)) =
        (4 : ℝ) ^ (p + 1) * CK * (N : ℝ) ^ (2 - 3 * p / 2) * A ^ p := by
      have hpowN : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p = (N : ℝ) ^ (-(3 / 2 : ℝ) * p) := by
        rw [← Real.rpow_mul hNposR.le]
      rw [hpowN]
      have hN2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) :=
        (Real.rpow_natCast (N : ℝ) 2).symm
      have hprod : (N : ℝ) ^ (-(3 / 2 : ℝ) * p) * (N : ℝ) ^ (2 : ℝ) =
          (N : ℝ) ^ (2 - 3 * p / 2) := by
        rw [← Real.rpow_add hNposR]
        congr 1
        ring
      rw [hN2, show (N : ℝ) ^ (-(3 / 2 : ℝ) * p) *
            ((4 : ℝ) ^ (p + 1) * (N : ℝ) ^ (2 : ℝ) * (CK * A ^ p)) =
          ((N : ℝ) ^ (-(3 / 2 : ℝ) * p) * (N : ℝ) ^ (2 : ℝ)) *
            ((4 : ℝ) ^ (p + 1) * (CK * A ^ p)) by ring]
      rw [hprod]
      ring
    calc (∫ Z : Config N, |G1 Z + G2 Z| ^ p ∂(productLaw f s N))
        ≤ (2 : ℝ) ^ (p - 1) *
            ((∫ Z : Config N, |G1 Z| ^ p ∂(productLaw f s N)) +
             (∫ Z : Config N, |G2 Z| ^ p ∂(productLaw f s N))) := hsum_bound
      _ ≤ (2 : ℝ) ^ (p - 1) *
            (((N : ℝ) ^ (-(1 / 2 : ℝ)) * CAg) ^ p +
             ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ p *
               ((4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * (CK * A ^ p))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          exact add_le_add hG1_pow_bound hG2_pow_bound
      _ ≤ (2 : ℝ) ^ (p - 1) *
            ((N : ℝ) ^ (2 - 3 * p / 2) * CA ^ p * A ^ p +
             (4 : ℝ) ^ (p + 1) * CK * (N : ℝ) ^ (2 - 3 * p / 2) * A ^ p) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
          exact add_le_add hG1s (le_of_eq hG2s)
      _ = Cpowe * (N : ℝ) ^ (2 - 3 * p / 2) * A ^ p := by
          simp only [Cpowe]
          ring
  -- take 1/p-th powers
  have hAp : 0 ≤ A := hA.1
  have hNexp_nonneg : 0 ≤ (N : ℝ) ^ (2 / p - 3 / 2) := Real.rpow_nonneg hNposR.le _
  have hNexp_pow : ((N : ℝ) ^ (2 / p - 3 / 2)) ^ p = (N : ℝ) ^ (2 - 3 * p / 2) := by
    rw [← Real.rpow_mul hNposR.le]
    congr 1
    field_simp [ne_of_gt hp0]
  have hrootN : ((N : ℝ) ^ (2 - 3 * p / 2)) ^ (1 / p) = (N : ℝ) ^ (2 / p - 3 / 2) := by
    rw [← Real.rpow_mul hNposR.le]
    congr 1
    field_simp [ne_of_gt hp0]
  have hA_pow_root : (A ^ p) ^ (1 / p) = A := by
    rw [← Real.rpow_mul hAp]
    have : p * (1 / p) = 1 := by field_simp [ne_of_gt hp0]
    rw [this, Real.rpow_one]
  have hCpow_root : (Cpowe ^ (1 / p)) ^ p = Cpowe := by
    rw [← Real.rpow_mul hCpowe0]
    have : (1 / p) * p = 1 := by field_simp [ne_of_gt hp0]
    rw [this, Real.rpow_one]
  have hroot_bound : (∫ Z : Config N,
      |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p
      ∂(productLaw f s N)) ^ (1 / p)
      ≤ Cpowe ^ (1 / p) * (N : ℝ) ^ (2 / p - 3 / 2) * A := by
    have hnonneg_int : 0 ≤ (∫ Z : Config N,
        |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p
        ∂(productLaw f s N)) :=
      integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) p
    have hpow_le := Real.rpow_le_rpow hnonneg_int hD_pow_bound (by positivity : 0 ≤ 1 / p)
    have hrhs : (Cpowe * (N : ℝ) ^ (2 - 3 * p / 2) * A ^ p) ^ (1 / p) =
        Cpowe ^ (1 / p) * (N : ℝ) ^ (2 / p - 3 / 2) * A := by
      rw [Real.mul_rpow (mul_nonneg hCpowe0 (Real.rpow_nonneg hNposR.le _))
          (Real.rpow_nonneg hAp p)]
      rw [Real.mul_rpow hCpowe0 (Real.rpow_nonneg hNposR.le _)]
      rw [hrootN, hA_pow_root]
    rw [hrhs] at hpow_le
    exact hpow_le
  simpa [configLpNorm] using hroot_bound

end RieszChaos