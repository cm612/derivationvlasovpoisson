module

public import RieszChaos.Proofs.Mass
public import RieszChaos.Setting.PathLossProfile

/-!
# Mass conservation at the finite-order `PathLossProfile` level

This file ports the mass-conservation proof of `RieszChaos/Proofs/Mass.lean`
from `BaseProfile` (all-order Schwartz) to the finite-order
`PathLossProfile` (rapid decay through derivative order two).  The only
analytic inputs used are `rapid_decay_two` at `n = 0, 1`, the classical
Vlasov equation, and the bounded-Lipschitz field.  It closes the frozen
open node `RieszChaos.pathLoss_integral_one` with the term
`RieszChaos.ProofsB.pathLoss_integral_one_proof`.
-/

@[expose] public section

open MeasureTheory Topology Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Decay of the derivative `‖Df_t(z)‖ ≤ C ⟨z⟩^{-8}` at the
`PathLossProfile` level (uses only `rapid_decay_two` at order `1`). -/
theorem pl_decay_fderiv {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 1 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 8 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Decay of the value `‖f_t(z)‖ ≤ C ⟨z⟩^{-8}` at the `PathLossProfile`
level (uses only `rapid_decay_two` at order `0`). -/
theorem pl_decay_value {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤ ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- The Riesz field as a phase function is continuous (Lipschitz bound). -/
theorem pl_field_continuous {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous fun z : Phase => rieszField 2 f t (position z) := by
  obtain ⟨L, _, hL⟩ := h.field_boundedLipschitz.lipschitz
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  have hd : Continuous fun z : Phase => phaseDist z z0 := by
    unfold phaseDist phaseNorm phaseNormSq
    fun_prop
  have h0 : phaseDist z0 z0 = 0 := by simp [phaseDist, phaseNorm, phaseNormSq]
  have hlim : Filter.Tendsto (fun z : Phase => L * phaseDist z z0) (nhds z0) (nhds 0) := by
    have := (hd.const_mul L).tendsto z0
    simpa [h0] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hlim
  exact hL t ht z z0

/-- `c · f_t` is integrable for a continuous coefficient with linear growth
bound, at the `PathLossProfile` level. -/
theorem pl_int_coeff_value {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {c : Phase → ℝ} (hc : Continuous c)
    {K : ℝ} (hK0 : 0 ≤ K) (hcb : ∀ z : Phase, ‖c z‖ ≤ K * japaneseBracket z) :
    Integrable fun z => c z * f t z := by
  obtain ⟨CF, hCF0, hCF⟩ := pl_decay_value h
  have hfc : Continuous (f t) := (h.contDiff_two t ht).continuous
  refine pr_integrable_of_decay (K := K * CF) (hc.mul hfc) (fun z => ?_)
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by positivity) (pr_jb_ge z)
  rw [norm_mul]
  calc ‖c z‖ * ‖f t z‖ ≤ (K * japaneseBracket z) * (CF * japaneseBracket z ^ (-(8 : ℝ))) :=
        mul_le_mul (hcb z) (hCF t ht z) (norm_nonneg _) (by positivity)
    _ = K * CF * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = K * CF * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- `c · ∂_dir f_t` is integrable for `‖dir‖ ≤ 1`, at the
`PathLossProfile` level. -/
theorem pl_int_coeff_fderiv {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {c : Phase → ℝ} (hc : Continuous c)
    {K : ℝ} (hK0 : 0 ≤ K) (hcb : ∀ z : Phase, ‖c z‖ ≤ K * japaneseBracket z)
    {dir : Phase} (hdir : ‖dir‖ ≤ 1) :
    Integrable fun z => c z * fderiv ℝ (f t) z dir := by
  obtain ⟨CD, hCD0, hCD⟩ := pl_decay_fderiv h
  have hfd : Continuous fun z => fderiv ℝ (f t) z :=
    (h.contDiff_two t ht).continuous_fderiv (by norm_num)
  refine pr_integrable_of_decay (K := K * CD) (hc.mul (hfd.clm_apply continuous_const))
    (fun z => ?_)
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by positivity) (pr_jb_ge z)
  rw [norm_mul]
  have hL : ‖fderiv ℝ (f t) z dir‖ ≤ ‖fderiv ℝ (f t) z‖ := by
    calc ‖fderiv ℝ (f t) z dir‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖dir‖ :=
          (fderiv ℝ (f t) z).le_opNorm dir
      _ ≤ ‖fderiv ℝ (f t) z‖ * 1 := mul_le_mul_of_nonneg_left hdir (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) z‖ := mul_one _
  calc ‖c z‖ * ‖fderiv ℝ (f t) z dir‖ ≤ (K * japaneseBracket z) * (CD * japaneseBracket z ^ (-(8 : ℝ))) :=
        mul_le_mul (hcb z) (hL.trans (hCD t ht z)) (norm_nonneg _) (by positivity)
    _ = K * CD * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = K * CD * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- The core centring identity `∫ Df_t(z)(v, E_t(x)) dz = 0` at the
`PathLossProfile` level. -/
theorem pl_core_identity {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ z : Phase, fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z)) = 0 := by
  have hF : Differentiable ℝ (f t) := (h.contDiff_two t ht).differentiable (by norm_num)
  obtain ⟨CE, hCE0, hCE⟩ := h.field_boundedLipschitz.bounded
  have hEc : Continuous fun z : Phase => rieszField 2 f t (position z) :=
    pl_field_continuous h ht
  have hEb : ∀ z : Phase, ‖rieszField 2 f t (position z)‖ ≤ CE * japaneseBracket z := by
    intro z
    have h1 := hCE t ht z
    have h2 := pr_jb_one_le z
    nlinarith
  have hvc : ∀ i : Fin 3, Continuous fun z : Phase => velocity z i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd
  have hEcj : ∀ j : Fin 3, Continuous fun z : Phase => rieszField 2 f t (position z) j :=
    fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hEc
  have hdir1 : ∀ i : Fin 3, ‖((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 := by
    intro i; rw [Prod.norm_def]; simp
  have hdir2 : ∀ j : Fin 3, ‖((0 : EuclideanSpace ℝ (Fin 3)), (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 := by
    intro j; rw [Prod.norm_def]; simp
  have hA : ∀ i : Fin 3, Integrable fun z : Phase =>
      velocity z i * fderiv ℝ (f t) z ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0) :=
    fun i => pl_int_coeff_fderiv h ht (hvc i) (by norm_num) (fun z => pr_norm_velocity_le z i) (hdir1 i)
  have hB : ∀ j : Fin 3, Integrable fun z : Phase =>
      rieszField 2 f t (position z) j *
        fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :=
    fun j => pl_int_coeff_fderiv h ht (hEcj j) hCE0
      (fun z => (PiLp.norm_apply_le _ _).trans (hEb z)) (hdir2 j)
  have hsplit : (fun z : Phase => fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z))) =
      fun z => (∑ i : Fin 3, velocity z i * fderiv ℝ (f t) z
          ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0))
        + ∑ j : Fin 3, rieszField 2 f t (position z) j *
          fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    funext z
    exact pr_split_drift (fderiv ℝ (f t) z) (velocity z) (rieszField 2 f t (position z))
  have hzA : ∀ i : Fin 3, ∫ z : Phase, velocity z i * fderiv ℝ (f t) z
      ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0) = 0 := fun i =>
    pr_integral_coeff_lineDeriv hF (c := fun z : Phase => velocity z i)
      (fun z s => by simp [velocity])
      (pl_int_coeff_value h ht (hvc i) (by norm_num) (fun z => pr_norm_velocity_le z i))
      (hA i)
  have hzB : ∀ j : Fin 3, ∫ z : Phase, rieszField 2 f t (position z) j *
      fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) = 0 :=
    fun j => pr_integral_coeff_lineDeriv hF (c := fun z : Phase => rieszField 2 f t (position z) j)
      (fun z s => by simp [position])
      (pl_int_coeff_value h ht (hEcj j) hCE0
        (fun z => (PiLp.norm_apply_le _ _).trans (hEb z)))
      (hB j)
  rw [hsplit, integral_add (integrable_finsetSum _ fun i _ => hA i)
      (integrable_finsetSum _ fun j _ => hB j),
    integral_finsetSum _ (fun i _ => hA i), integral_finsetSum _ (fun j _ => hB j)]
  simp only [hzA, hzB, Finset.sum_const_zero, add_zero]

/-- The Vlasov drift is bounded by `K ⟨z⟩^{-7}` uniformly at the
`PathLossProfile` level. -/
theorem pl_drift_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖-(fderiv ℝ (f s) z (velocity z, rieszField 2 f s (position z)))‖ ≤
        K * japaneseBracket z ^ (-(7 : ℝ)) := by
  obtain ⟨CD, hCD0, hCD⟩ := pl_decay_fderiv h
  obtain ⟨CE, hCE0, hCE⟩ := h.field_boundedLipschitz.bounded
  refine ⟨CD * (2 + CE), by positivity, fun s hs z => ?_⟩
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by linarith [pr_jb_one_le z]) le_rfl
  have hb1 := pr_jb_one_le z
  have hz2 : ‖z‖ ≤ 2 * japaneseBracket z := by
    have := pr_jb_ge z; linarith [norm_nonneg z]
  have hvE : ‖(velocity z, rieszField 2 f s (position z))‖ ≤ 2 * japaneseBracket z + CE := by
    rw [Prod.norm_def]
    apply max_le
    · have : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
      linarith
    · have := hCE s hs z
      linarith
  rw [norm_neg]
  have hL : ‖fderiv ℝ (f s) z (velocity z, rieszField 2 f s (position z))‖ ≤
      ‖fderiv ℝ (f s) z‖ * (2 * japaneseBracket z + CE) :=
    ((fderiv ℝ (f s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hvE (norm_nonneg _))
  have hD := hCD s hs z
  calc ‖fderiv ℝ (f s) z (velocity z, rieszField 2 f s (position z))‖
      ≤ (CD * japaneseBracket z ^ (-(8 : ℝ))) * (2 * japaneseBracket z + CE) :=
        hL.trans (mul_le_mul hD le_rfl (by linarith) (by positivity))
    _ ≤ (CD * japaneseBracket z ^ (-(8 : ℝ))) * ((2 + CE) * japaneseBracket z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = CD * (2 + CE) * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = CD * (2 + CE) * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- The time derivative of the density at interior times, from the Vlasov
equation at the `PathLossProfile` level:
`∂_t f_t(z) = -Df_t(z) (v, E_t(x))`. -/
theorem pl_hasDerivAt_time {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (T + 1)) (z : Phase) :
    HasDerivAt (fun s => f s z)
      (-(fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z)))) t := by
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hF
  have hS : (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) ∈ 𝓝 (t, z) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hC : ContDiffAt ℝ 1 F (t, z) := h.classical.contDiffOn.contDiffAt hS
  have hFd : HasFDerivAt F (fderiv ℝ F (t, z)) (t, z) :=
    (hC.differentiableAt one_ne_zero).hasFDerivAt
  have heq := h.classical.equation t (Set.Ioo_subset_Icc_self ht) z
  rw [fderivWithin_of_mem_nhds hS] at heq
  have hsum : (1, (velocity z, rieszField 2 f t (position z))) =
      ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (velocity z, rieszField 2 f t (position z))) := by
    simp
  rw [hsum, map_add] at heq
  have hpath : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × Phase)) ((1 : ℝ), (0 : Phase)) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)
  have hdt : HasDerivAt (F ∘ fun s : ℝ => ((s, z) : ℝ × Phase)) (fderiv ℝ F (t, z) (1, 0)) t :=
    hFd.comp_hasDerivAt t hpath
  have hz := hFd.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have hdzw : ∀ w : Phase, fderiv ℝ (f t) z w = fderiv ℝ F (t, z) (0, w) := by
    intro w
    have e : fderiv ℝ (f t) z = fderiv ℝ (F ∘ fun w' : Phase => ((t, w') : ℝ × Phase)) z := rfl
    rw [e, hz.fderiv]
    simp
  have hd2 : HasDerivAt (fun s => F (s, z)) (fderiv ℝ F (t, z) (1, 0)) t := hdt
  rw [show fderiv ℝ F (t, z) (1, 0) =
      -(fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z))) from by
    rw [hdzw]
    exact eq_neg_of_add_eq_zero_left heq] at hd2
  exact hd2

/-- Time derivative of the mass at interior times vanishes at the
`PathLossProfile` level. -/
theorem pl_mass_hasDerivAt {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (T + 1)) :
    HasDerivAt (fun s => ∫ z : Phase, f s z) 0 t := by
  obtain ⟨K, hK0, hK⟩ := pl_drift_bound h
  have hIcc : t ∈ profileTimeInterval T := Set.Ioo_subset_Icc_self ht
  have hbI : Integrable (fun z : Phase => K * japaneseBracket z ^ (-(7 : ℝ))) :=
    (pr_jb_rpow_integrable (r := 7) (by norm_num)).const_mul K
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Phase)) (F := fun s z => f s z)
    (F' := fun s z => -(fderiv ℝ (f s) z (velocity z, rieszField 2 f s (position z))))
    (x₀ := t) (s := Set.Ioo 0 (T + 1)) (bound := fun z => K * japaneseBracket z ^ (-(7 : ℝ)))
    (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
      (h.contDiff_two s (Set.Ioo_subset_Icc_self hs)).continuous.aestronglyMeasurable)
    (h.classical.integrable t hIcc)
    ((((h.contDiff_two t hIcc).continuous_fderiv (by norm_num)).clm_apply
      ((continuous_snd).prodMk (pl_field_continuous h hIcc))).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z s hs => hK s (Set.Ioo_subset_Icc_self hs) z)
    hbI
    (Filter.Eventually.of_forall fun z s hs => pl_hasDerivAt_time h hs z)
  have hz : ∫ z : Phase, -(fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z))) = 0 := by
    rw [integral_neg, pl_core_identity h hIcc, neg_zero]
  have := hmain.2
  rw [hz] at this
  exact this

/-- Continuity of the mass `s ↦ ∫ f_s` on `[0, T+1]` at the
`PathLossProfile` level (dominated convergence). -/
theorem pl_mass_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ContinuousOn (fun s => ∫ z : Phase, f s z) (profileTimeInterval T) := by
  obtain ⟨C, hC0, hC⟩ := pl_decay_value h
  have hbI : Integrable (fun z : Phase => C * japaneseBracket z ^ (-(8 : ℝ))) :=
    (pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul C
  refine continuousOn_of_dominated (bound := fun z => C * japaneseBracket z ^ (-(8 : ℝ)))
    (fun s hs => (h.contDiff_two s hs).continuous.aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun z => hC s hs z) hbI
    (Filter.Eventually.of_forall fun z => ?_)
  exact h.classical.contDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun s hs => ⟨hs, Set.mem_univ z⟩)

/-- Mass conservation at the `PathLossProfile` level (exact frozen node
`RieszChaos.pathLoss_integral_one`): `∫ f_t dz = 1` for all
`t ∈ [0, T+1]`. -/
theorem pathLoss_integral_one_proof {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (∫ z : Phase, f t z ∂(volume : Measure Phase)) = 1 := by
  have hT := hbase.hT
  have hpos : (0 : ℝ) < T + 1 := by linarith
  have hcont := pl_mass_continuousOn hbase
  have hconst : Set.EqOn (fun s => ∫ z : Phase, f s z)
      (fun _ => ∫ z : Phase, f ((T + 1) / 2) z) (Set.Ioo 0 (T + 1)) := by
    intro x hx
    have hmid : (T + 1) / 2 ∈ Set.Ioo 0 (T + 1) := ⟨by linarith, by linarith⟩
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun y hy => (pl_mass_hasDerivAt hbase hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (pl_mass_hasDerivAt hbase hy).deriv) hx hmid
  have hEq : Set.EqOn (fun s => ∫ z : Phase, f s z)
      (fun _ => ∫ z : Phase, f ((T + 1) / 2) z) (profileTimeInterval T) := by
    refine Set.EqOn.of_subset_closure hconst hcont continuousOn_const
      Set.Ioo_subset_Icc_self ?_
    rw [closure_Ioo hpos.ne]
    exact fun x hx => hx
  have h1 : ∫ z : Phase, f t z = ∫ z : Phase, f ((T + 1) / 2) z := hEq ht
  have h0 : ∫ z : Phase, f 0 z = ∫ z : Phase, f ((T + 1) / 2) z :=
    hEq (show (0 : ℝ) ∈ profileTimeInterval T from ⟨le_rfl, by linarith⟩)
  rw [h1, ← h0, hbase.initial_mass_one]

end RieszChaos.ProofsB
