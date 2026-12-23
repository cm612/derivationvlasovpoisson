module

public import RepulsiveChaos.Infra.Convex.Defs
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The finite-site dual: the maximum of the affine scores, and minimization
over the offsets modulo their common translation. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable def siteMax {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ) (v : Space d) : ℝ :=
  sSup (range (fun i : Fin n => inner ℝ (z i) v - b i))

theorem score_le_siteMax {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ)
    (v : Space d) (i : Fin n) : inner ℝ (z i) v - b i ≤ siteMax z b v :=
  le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem siteMax_le {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ)
    (v : Space d) {r : ℝ} (hr : ∀ i, inner ℝ (z i) v - b i ≤ r) :
    siteMax z b v ≤ r :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact hr i)

theorem siteMax_attained {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ)
    (v : Space d) : ∃ i, inner ℝ (z i) v - b i = siteMax z b v := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => inner ℝ (z i) v - b i) Finset.univ_nonempty
  exact ⟨i,(score_le_siteMax z b v i).antisymm (siteMax_le z b v (fun j => hi j (Finset.mem_univ j)))⟩

theorem siteMax_continuous {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ) :
    Continuous (siteMax z b) := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  have hf : ∀ v, siteMax z b v = Finset.univ.sup' hne (fun i => inner ℝ (z i) v - b i) := by
    intro v
    refine le_antisymm (siteMax_le z b v (fun i => Finset.le_sup' (fun j : Fin n => inner ℝ (z j) v - b j) (Finset.mem_univ i))) ?_
    exact Finset.sup'_le _ _ (fun i _ => score_le_siteMax _ _ _ i)
  change Continuous (fun v => siteMax z b v)
  simp_rw [hf]
  apply Continuous.finset_sup'_apply
  intro i _
  have hz : Continuous (fun _ : Space d => z i) := continuous_const
  exact (hz.inner continuous_id).sub continuous_const

theorem siteMax_integrable {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ) :
    IntegrableOn (siteMax z b) (Metric.closedBall (0 : Space d) 1) volume :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (siteMax_continuous z b).continuousOn

theorem siteMax_sub_const {d n : ℕ} [NeZero n] (z : Fin n → Space d) (b : Fin n → ℝ)
    (t : ℝ) (v : Space d) :
    siteMax z (fun i => b i - t) v = siteMax z b v + t := by
  obtain ⟨i, hi⟩ := siteMax_attained z b v
  refine le_antisymm (siteMax_le _ _ _ (fun j => by linarith [score_le_siteMax z b v j])) ?_
  have hj := score_le_siteMax z (fun i => b i-t) v i
  linarith

theorem siteMax_offset_norm {d n : ℕ} [NeZero n] (z : Fin n → Space d)
    (b c : Fin n → ℝ) (v : Space d) : ‖siteMax z b v - siteMax z c v‖ ≤ ‖b-c‖ := by
  have h (b c : Fin n → ℝ) : siteMax z b v ≤ siteMax z c v + ‖b-c‖ := by
    apply siteMax_le
    intro i
    have habs : |b i - c i| ≤ ‖b-c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (b-c) i
    linarith [score_le_siteMax z c v i, (abs_le.mp habs).1]
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [h c b, norm_sub_rev c b]
  · linarith [h b c]

private theorem ballMass_pos {d : ℕ} :
    0 < (volume (Metric.closedBall (0 : Space d) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos (volume : Measure (Space d)) (0 : Space d) zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem atomicDual_continuous {d n : ℕ} [NeZero n] (z : Fin n → Space d) (a : Fin n → ℝ) :
    Continuous (atomicDual z a) := by
  let S := Metric.closedBall (0 : Space d) 1
  let C := (volume S).toReal
  let u (b : Fin n → ℝ) := ∫ v in S, siteMax z b v
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  letI : IsFiniteMeasure ((volume : Measure (Space d)).restrict S) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hu : LipschitzWith C.toNNReal u := by
    apply lipschitzWith_iff_dist_le_mul.2
    intro b c
    have h := norm_integral_le_of_norm_le_const
      (μ := (volume : Measure (Space d)).restrict S) (f := fun v => siteMax z b v - siteMax z c v)
      (C := ‖b-c‖) (Eventually.of_forall (siteMax_offset_norm z b c))
    rw [integral_sub (siteMax_integrable z b) (siteMax_integrable z c),
      Measure.real_def, Measure.restrict_apply_univ, mul_comm ‖b-c‖] at h
    change ‖u b - u c‖ ≤ (C.toNNReal : ℝ) * ‖b-c‖
    rw [Real.coe_toNNReal C hC]
    exact h
  have hv : Continuous (fun b : Fin n → ℝ => ∑ i, a i * b i) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  exact (hu.continuous.div_const C).add hv

theorem atomicDual_sub_const {d n : ℕ} [NeZero n] (z : Fin n → Space d)
    (a b : Fin n → ℝ) (hm : ∑ i, a i = 1) (t : ℝ) :
    atomicDual z a (fun i => b i - t) = atomicDual z a b := by
  let S := Metric.closedBall (0 : Space d) 1
  let C := (volume S).toReal
  have hC : 0 < C := ballMass_pos
  unfold atomicDual
  change (∫ v in S, siteMax z (fun i => b i - t) v)/C + ∑ i, a i * (b i - t) =
    (∫ v in S, siteMax z b v)/C + ∑ i, a i * b i
  simp_rw [siteMax_sub_const]
  rw [integral_add (siteMax_integrable z b) (integrableOn_const measure_closedBall_lt_top.ne),
    setIntegral_const, smul_eq_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]
  change (_ + C * t)/C + _ = _
  field_simp
  <;> ring

/-- Existence of a minimizing offset vector for strictly positive atomic weights.
Common translations leave the objective invariant. -/
theorem atomicDual_minimizer {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hm : ∑ i, a i = 1) :
    ∃ b : Fin n → ℝ, ∀ b', atomicDual z a b ≤ atomicDual z a b' := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨i₀,_,hi₀⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let amin := a i₀
  have hamin : 0 < amin := ha _
  have hal (i : Fin n) : amin ≤ a i := hi₀ i (Finset.mem_univ _)
  let Z := ∑ i, ‖z i‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hz (i : Fin n) : ‖z i‖ ≤ Z :=
    Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ _)
  let D := atomicDual z a
  let R := (|D 0|+Z+1) / amin
  have hR : 0 < R := div_pos (by linarith [abs_nonneg (D 0)]) hamin
  let H : Set (Fin n → ℝ) :=
    (Set.univ.pi fun _ => Icc 0 R) ∩ ⋃ i, {b | b i = 0}
  have hH : IsCompact H :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const)
  have hzH : (0 : Fin n → ℝ) ∈ H := by
    refine ⟨?_, mem_iUnion.2 ⟨i₀,rfl⟩⟩
    intro i _
    exact ⟨le_rfl,hR.le⟩
  obtain ⟨b,hb,hmin⟩ := hH.exists_isMinOn ⟨0,hzH⟩ (atomicDual_continuous z a).continuousOn
  refine ⟨b, fun b' => ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ b' Finset.univ_nonempty
  let c (i : Fin n) := b' i - b' j
  have hc (i : Fin n) : 0 ≤ c i := sub_nonneg.2 (hj i (Finset.mem_univ _))
  have hcj : c j = 0 := sub_self _
  have he : D c = D b' := atomicDual_sub_const z a b' hm (b' j)
  by_cases hcr : ∀ i, c i ≤ R
  · have hcH : c ∈ H := ⟨fun i _ => ⟨hc i,hcr i⟩,mem_iUnion.2 ⟨j,hcj⟩⟩
    exact (hmin hcH).trans_eq he
  · push Not at hcr
    obtain ⟨i,hi⟩ := hcr
    have hv (v : Space d) (hv : v ∈ Metric.closedBall 0 1) : -Z ≤ siteMax z c v := by
      have hnorm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hinner := abs_real_inner_le_norm (z j) v
      have hlow : -Z ≤ inner ℝ (z j) v := by
        have hs := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (z j))
        linarith [(abs_le.mp hinner).1, hz j]
      have hscore := score_le_siteMax z c v j
      rw [hcj,sub_zero] at hscore
      exact hlow.trans hscore
    have hI : -(volume (Metric.closedBall (0 : Space d) 1)).toReal * Z ≤
        ∫ v in Metric.closedBall (0 : Space d) 1, siteMax z c v := by
      have h := integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne (C := -Z))
        (siteMax_integrable z c) (by
          filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with v hv'
          exact hv v hv')
      simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, mul_neg, neg_mul] using h
    have hS : amin * c i ≤ ∑ l, a l * c l :=
      (mul_le_mul_of_nonneg_right (hal i) (hc i)).trans
        (Finset.single_le_sum (fun l _ => mul_nonneg (ha l).le (hc l)) (Finset.mem_univ _))
    have hD : -Z + amin * c i ≤ D c := by
      unfold D atomicDual
      change _ ≤ (∫ v in Metric.closedBall (0 : Space d) 1, siteMax z c v) /
        (volume (Metric.closedBall (0 : Space d) 1)).toReal + _
      apply add_le_add _ hS
      exact (le_div_iff₀ ballMass_pos).2 (by linarith [hI])
    have hr : |D 0| + Z + 1 < c i * amin := (div_lt_iff₀ hamin).1 hi
    exact (hmin hzH).trans ((show D 0 ≤ D c by linarith [hD, hr, le_abs_self (D 0)]).trans_eq he)

end RepulsiveChaos.ConvexProof
