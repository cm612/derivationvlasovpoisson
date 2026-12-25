module

public import RieszChaos.ProofsB.RowIntegrability
public import RieszChaos.ProofsB.KernelBridge
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Joint continuity in `(t, x)` of the physical back-vector `H_{t,a_t}`

Auxiliary regularity for the repaired reduction of
`exists_backwardTest_terminal` (see `NOTE_norm_continuity_obstruction.md`):

* `m6_slice_fderiv_joint_continuousOn`: `(t,z) ↦ fderiv (f_t) z` is jointly
  continuous on `profileTimeInterval T × Phase` for `PathLossProfile T f`.
* `m6_velocityScore_joint_continuousOn`: `(t,z) ↦ velocityScore (f t) z` is
  jointly continuous on the same cylinder.
* `plBackVec_joint`: the velocity average
  `∫ v, (a t (Φ 0 t (x,v)) * f t (x,v)) • velocityScore (f t) (x,v)`
  is jointly continuous in `(t,x)` for every family `a` that is jointly
  continuous in `(t,z)` and uniformly bounded.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The product cylinder `[0, T+1] × Phase` has the unique-differentiability
property. -/
lemma m6_uniqueDiffOn_profileCylinder (hT : 0 < T) :
    UniqueDiffOn ℝ ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
  have h0 : (0 : ℝ) < T + 1 := by linarith
  have hS : UniqueDiffOn ℝ (profileTimeInterval T) := by
    unfold profileTimeInterval
    exact uniqueDiffOn_Icc h0
  have hU : UniqueDiffOn ℝ (Set.univ : Set Phase) := uniqueDiffOn_univ
  exact hS.prod hU

/-- The phase derivative of the time slice `f_t` is jointly continuous in
`(t, z)` under `PathLossProfile`. -/
theorem m6_slice_fderiv_joint_continuousOn (h : PathLossProfile T f) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hFdef
  have hFc : ContDiffOn ℝ 1 F (S ×ˢ (Set.univ : Set Phase)) := h.classical.contDiffOn
  have hUd : UniqueDiffOn ℝ (S ×ˢ (Set.univ : Set Phase)) :=
    m6_uniqueDiffOn_profileCylinder h.hT
  have hLc : ContinuousOn (fun p : ℝ × Phase => fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p)
      (S ×ˢ (Set.univ : Set Phase)) :=
    hFc.continuousOn_fderivWithin hUd (by norm_num)
  have hmain : ContinuousOn
      (fun p : ℝ × Phase => (fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase))
      (S ×ˢ (Set.univ : Set Phase)) := by
    refine ContinuousOn.clm_comp ?_ continuousOn_const
    exact hLc
  refine hmain.congr (fun p hp => ?_)
  have hFd : HasFDerivWithinAt F
      (fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p) (S ×ˢ (Set.univ : Set Phase)) p := by
    have hcw : ContDiffWithinAt ℝ 1 F (S ×ˢ (Set.univ : Set Phase)) p :=
      hFc.contDiffWithinAt hp
    exact (hcw.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hγ : HasFDerivWithinAt (fun z : Phase => (p.1, z))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (Set.univ : Set Phase) p.2 :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
  have hmaps : Set.MapsTo (fun z : Phase => (p.1, z)) (Set.univ : Set Phase)
      (S ×ˢ (Set.univ : Set Phase)) := by
    intro z hz
    exact ⟨hp.1, Set.mem_univ z⟩
  have hcomp := hFd.comp p.2 hγ hmaps
  have hcomp' : HasFDerivAt (fun z : Phase => F (p.1, z))
      ((fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) p.2 := by
    simpa [Function.comp_def] using hcomp.hasFDerivAt (Filter.univ_mem)
  have hslice : (fun z : Phase => F (p.1, z)) = f p.1 := rfl
  rw [hslice] at hcomp'
  exact hcomp'.fderiv

/-- Joint continuity of the velocity score under `PathLossProfile`. -/
theorem m6_velocityScore_joint_continuousOn (h : PathLossProfile T f) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hfcont : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    h.classical.contDiffOn.continuousOn
  have hpos : ∀ p : ℝ × Phase, p ∈ profileTimeInterval T ×ˢ (Set.univ : Set Phase) →
      0 < f p.1 p.2 := fun p hp => h.positive p.1 hp.1 p.2
  have hinv : ContinuousOn (fun p : ℝ × Phase => (f p.1 p.2)⁻¹)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hfcont.inv₀ (fun p hp => (hpos p hp).ne')
  have hfd : ContinuousOn
      (fun p : ℝ × Phase => (fderiv ℝ (f p.1) p.2).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    refine ContinuousOn.clm_comp (m6_slice_fderiv_joint_continuousOn h) continuousOn_const
  have hdual : ContinuousOn
      (fun p : ℝ × Phase => (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f p.1) p.2).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hfd
  refine (hinv.smul hdual).congr (fun p hp => ?_)
  exact pl_velocityScore_formula h hp.1 p.2

lemma m6_iteratedFDeriv_decay (h : PathLossProfile T f) (n : ℕ) (hn : n ≤ 2) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C * (1 + phaseNormSq z) ^ (-(k : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two n hn (2 * k)
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hpos : (0 : ℝ) < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have hpow : japaneseBracket z ^ (2 * k) = (1 + phaseNormSq z) ^ k := by
    rw [pow_mul, japaneseBracket_sq]
  have hle : (1 + phaseNormSq z) ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C := by
    rw [← hpow]
    exact hC t ht z
  have hdiv : ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C / (1 + phaseNormSq z) ^ k := by
    rw [le_div_iff₀ (pow_pos hpos k)]
    simpa [mul_comm] using hle
  have hrw : C / (1 + phaseNormSq z) ^ k = C * (1 + phaseNormSq z) ^ (-(k : ℝ)) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show -(k : ℝ) = -((k : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hdiv.trans_eq hrw

lemma m6_f_value_decay (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * (1 + phaseNormSq z) ^ (-(4 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := m6_iteratedFDeriv_decay h 0 (by norm_num) 4
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  rw [norm_iteratedFDeriv_zero] at h
  simpa [show -((4 : ℕ) : ℝ) = (-4 : ℝ) by norm_num] using h

/-- The physical back-vector
`H_{t,a}(x) = ∫ v, a(Φ 0 t (x,v)) f_t(x,v) • ψ_t(x,v) dv` of a moving bounded
family `a(t, ·)` is jointly continuous in `(t, x)`. -/
theorem m6_backVec_joint_continuousOn
    (h : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {a : ℝ → Phase → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hacont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (habd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, |a t z| ≤ B) :
    ContinuousOn (fun p : ℝ × Pos =>
      ∫ v : Pos, (a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
        velocityScore f p.1 (p.2, v) ∂(volume : Measure Pos))
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  set P : Set (ℝ × Pos) := S ×ˢ (Set.univ : Set Pos) with hPdef
  -- joint continuity of the phase map `(t,x,v) ↦ (t, Φ 0 t (x,v))`
  have hΦc : ContinuousOn (fun q : ℝ × Phase => Φ 0 q.1 q.2) (S ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward.continuousOn
  have hcont_map : Continuous fun r : (ℝ × Pos) × Pos => (r.1.1, (r.1.2, r.2)) := by fun_prop
  have hΦcomp : ContinuousOn (fun r : (ℝ × Pos) × Pos => Φ 0 r.1.1 (r.1.2, r.2))
      (P ×ˢ (Set.univ : Set Pos)) := by
    refine hΦc.comp hcont_map.continuousOn ?_
    intro r hr
    exact ⟨hr.1.1, Set.mem_univ _⟩
  have hmap : ContinuousOn (fun r : (ℝ × Pos) × Pos => (r.1.1, Φ 0 r.1.1 (r.1.2, r.2)))
      (P ×ˢ (Set.univ : Set Pos)) :=
    (by fun_prop : Continuous fun r : (ℝ × Pos) × Pos => r.1.1).continuousOn.prodMk hΦcomp
  have hucomp : ContinuousOn (fun r : (ℝ × Pos) × Pos => a r.1.1 (Φ 0 r.1.1 (r.1.2, r.2)))
      (P ×ˢ (Set.univ : Set Pos)) := by
    refine hacont.comp hmap ?_
    intro r hr
    exact ⟨hr.1.1, Set.mem_univ _⟩
  have hfcomp : ContinuousOn (fun r : (ℝ × Pos) × Pos => f r.1.1 (r.1.2, r.2))
      (P ×ˢ (Set.univ : Set Pos)) := by
    refine h.classical.contDiffOn.continuousOn.comp hcont_map.continuousOn ?_
    intro r hr
    exact ⟨hr.1.1, Set.mem_univ _⟩
  have hψcomp : ContinuousOn (fun r : (ℝ × Pos) × Pos => velocityScore f r.1.1 (r.1.2, r.2))
      (P ×ˢ (Set.univ : Set Pos)) := by
    refine (m6_velocityScore_joint_continuousOn h).comp hcont_map.continuousOn ?_
    intro r hr
    exact ⟨hr.1.1, Set.mem_univ _⟩
  have hint : ContinuousOn (fun r : (ℝ × Pos) × Pos =>
      (a r.1.1 (Φ 0 r.1.1 (r.1.2, r.2)) * f r.1.1 (r.1.2, r.2)) •
        velocityScore f r.1.1 (r.1.2, r.2)) (P ×ˢ (Set.univ : Set Pos)) :=
    (hucomp.mul hfcomp).smul hψcomp
  -- bounds
  obtain ⟨Cf, hCf0, hCf⟩ := m6_f_value_decay h
  obtain ⟨Cψ, hCψ0, hCψ⟩ := pl_velocityScore_bounded h
  have hfr : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hint_bound : Integrable (fun v : Pos => (B * Cf * Cψ * 16) * (1 + ‖v‖) ^ (-(8 : ℝ)))
      (volume : Measure Pos) := by
    have hv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(8 : ℝ))) (volume : Measure Pos) :=
      integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 8) (by rw [hfr]; norm_num)
    exact hv.const_mul _
  have hnonneg : 0 ≤ B * Cf * Cψ * 16 := by positivity
  have hbound : ∀ p ∈ P, ∀ᵐ v : Pos ∂(volume : Measure Pos),
      ‖(a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
        velocityScore f p.1 (p.2, v)‖ ≤
        (B * Cf * Cψ * 16) * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
    intro p hp
    refine Filter.Eventually.of_forall fun v => ?_
    have ht : p.1 ∈ S := hp.1
    have hdec := hCf p.1 ht (p.2, v)
    have hψb := hCψ p.1 ht (p.2, v)
    have hab : |a p.1 (Φ 0 p.1 (p.2, v))| ≤ B :=
      habd p.1 ht (Φ 0 p.1 (p.2, v))
    have hbracket : (1 + phaseNormSq (p.2, v)) ^ (-4 : ℝ) ≤ 16 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
      have h1 : (1 : ℝ) + ‖v‖ ^ 2 ≤ 1 + phaseNormSq (p.2, v) := by
        unfold phaseNormSq
        nlinarith [sq_nonneg ‖p.2‖]
      have hp1 : 0 < 1 + phaseNormSq (p.2, v) := by linarith [phaseNormSq_nonneg (p.2, v)]
      have hvp : 0 < 1 + ‖v‖ ^ 2 := by positivity
      have hmono : (1 + phaseNormSq (p.2, v)) ^ (-4 : ℝ) ≤ (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hvp h1 (by norm_num)
      have h4 : (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) ≤ 16 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
        have hbase : (1 + ‖v‖) ^ 2 / 2 ≤ (1 + ‖v‖ ^ 2) := by
          nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
        calc (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
            ≤ ((1 + ‖v‖) ^ 2 / 2) ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
          _ = 16 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
              rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
              have h2 : ((1 + ‖v‖) ^ (2 : ℕ)) ^ (-4 : ℝ) * (2 : ℝ) ^ (4 : ℝ) =
                  16 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
                rw [← Real.rpow_natCast (1 + ‖v‖) 2, ← Real.rpow_mul (by positivity)]
                norm_num
                ring
              simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
      exact hmono.trans h4
    calc ‖(a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
          velocityScore f p.1 (p.2, v)‖
        = ‖a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)‖ * ‖velocityScore f p.1 (p.2, v)‖ :=
          norm_smul _ _
      _ ≤ (B * (Cf * (1 + phaseNormSq (p.2, v)) ^ (-4 : ℝ))) * Cψ := by
          refine mul_le_mul ?_ hψb (norm_nonneg _) ?_
          · rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul hab hdec (norm_nonneg _) hB
          · exact mul_nonneg hB (mul_nonneg hCf0
              (Real.rpow_nonneg (by linarith [phaseNormSq_nonneg (p.2, v)]) _))
      _ = (B * Cf * Cψ) * (1 + phaseNormSq (p.2, v)) ^ (-4 : ℝ) := by ring
      _ ≤ (B * Cf * Cψ) * (16 * (1 + ‖v‖) ^ (-(8 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left hbracket (mul_nonneg (mul_nonneg hB hCf0) hCψ0)
      _ = (B * Cf * Cψ * 16) * (1 + ‖v‖) ^ (-(8 : ℝ)) := by ring
  have hmeas : ∀ p ∈ P, AEStronglyMeasurable (fun v : Pos =>
      (a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
        velocityScore f p.1 (p.2, v)) (volume : Measure Pos) := by
    intro p hp
    have hcontv : ContinuousOn (fun v : Pos =>
        (a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
          velocityScore f p.1 (p.2, v)) (Set.univ : Set Pos) := by
      refine hint.comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro v _
      exact ⟨hp, Set.mem_univ v⟩
    rw [continuousOn_univ] at hcontv
    exact hcontv.aestronglyMeasurable
  have hae : ∀ᵐ v : Pos ∂(volume : Measure Pos),
      ContinuousOn (fun p : ℝ × Pos =>
        (a p.1 (Φ 0 p.1 (p.2, v)) * f p.1 (p.2, v)) •
          velocityScore f p.1 (p.2, v)) P := by
    refine Filter.Eventually.of_forall fun v => ?_
    refine hint.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro p hp
    exact ⟨hp, Set.mem_univ v⟩
  exact continuousOn_of_dominated (μ := (volume : Measure Pos)) hmeas hbound hint_bound hae

end RieszChaos.ProofsB
