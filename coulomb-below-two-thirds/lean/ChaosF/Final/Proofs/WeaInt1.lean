module

public import ChaosF.Final.Proofs.WeaB5
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaC3
public import ChaosF.Final.Proofs.WeaRem

/-! # Job W3b, part 1: continuity and measurability along the flow (prefix `win_`)

The time-clamped data `win_cl T u = max 0 (min u T)` are continuous on all of `ℝ × Phase`, and agree with the
original data on `[0,T]`. Here: the clamped density, the velocity gradient, the current `J_u` (dominated convergence),
the kernel convolution `K * J_u` (measurable in `(u,x)`, bounded), and an interval integrability criterion. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Time clamped to `[0,T]`. -/
noncomputable def win_cl (T : ℝ) (u : ℝ) : ℝ := max 0 (min u T)

theorem win_cl_mem {T : ℝ} (hT : 0 < T) (u : ℝ) : win_cl T u ∈ Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

theorem win_cl_eq {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) : win_cl T u = u := by
  unfold win_cl
  rw [min_eq_left hu.2, max_eq_right hu.1]

theorem win_cl_cont (T : ℝ) : Continuous (win_cl T) := by
  unfold win_cl
  fun_prop

theorem win_cl_win {T pad : ℝ} (hT : 0 < T) (hpad : 0 < pad) (u : ℝ) :
    win_cl T u ∈ paddedWindow T pad := by
  obtain ⟨h1, h2⟩ := win_cl_mem hT u
  exact ⟨by linarith, by linarith⟩

/-- The clamped density is jointly continuous on `ℝ × Phase`. -/
theorem win_f_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hT : 0 < T) (hpad : 0 < pad) :
    Continuous (fun q : ℝ × Phase => f (win_cl T q.1) q.2) := by
  have h1 : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hm : Continuous (fun q : ℝ × Phase => (win_cl T q.1, q.2)) :=
    ((win_cl_cont T).comp continuous_fst).prodMk continuous_snd
  exact h1.comp_continuous hm (fun q => ⟨win_cl_win hT hpad q.1, mem_univ _⟩)

/-- The clamped velocity gradient is jointly continuous on `ℝ × Phase` (expansion in an orthonormal basis). -/
theorem win_vg_cont {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) :
    Continuous (fun q : ℝ × Phase => velocityGrad φ (win_cl T q.1) q.2) := by
  have hΦ : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hφ.time_C1.continuousOn_fderiv_of_isOpen (by unfold paddedWindow; exact isOpen_Ioo.prod isOpen_univ) (by norm_num)
  have hm : Continuous (fun q : ℝ × Phase => (win_cl T q.1, q.2)) :=
    ((win_cl_cont T).comp continuous_fst).prodMk continuous_snd
  set b := stdOrthonormalBasis ℝ Pos with hb
  have hk : ∀ k, Continuous (fun q : ℝ × Phase => inner ℝ (b k) (velocityGrad φ (win_cl T q.1) q.2)) := by
    intro k
    have hc : ContinuousOn (fun z : ℝ × Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) z (0, (0, b k)))
        (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      hΦ.clm_apply continuousOn_const
    have hc2 := hc.comp_continuous hm (fun q => ⟨win_cl_win hT hpad q.1, mem_univ _⟩)
    refine hc2.congr ?_
    intro q
    exact (wbt_inner_vel hφ (win_cl_win hT hpad q.1) q.2 (b k)).symm.trans (real_inner_comm _ _)
  have hsum : Continuous (fun q : ℝ × Phase => ∑ k, inner ℝ (b k) (velocityGrad φ (win_cl T q.1) q.2) • b k) :=
    continuous_finsetSum _ fun k _ => (hk k).smul continuous_const
  refine hsum.congr ?_
  intro q
  exact b.sum_repr' _

/-- The clamped current `J_u(x) = int f_u(x,v) grad_v phi_u(x,v) dv` is jointly continuous in `(u,x)`. -/
theorem win_J_cont {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) :
    Continuous (fun p : ℝ × Pos => testCurrent f φ (win_cl T p.1) p.2) := by
  have hc : 0 < c := hf.c_pos
  have hI : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hFc := win_f_cont hf hT hpad
  have hAc := win_vg_cont hφ hT hpad
  show Continuous (fun p : ℝ × Pos => ∫ v : Pos, f (win_cl T p.1) (p.2, v) • velocityGrad φ (win_cl T p.1) (p.2, v))
  refine continuous_of_dominated (bound := fun v : Pos => (C * K) * Real.exp (-(c * ‖v‖))) ?_ ?_
    (hI.const_mul _) ?_
  · intro p
    have h1 : Continuous fun v : Pos => f (win_cl T p.1) (p.2, v) :=
      hFc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h2 : Continuous fun v : Pos => velocityGrad φ (win_cl T p.1) (p.2, v) :=
      hAc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (h1.smul h2).aestronglyMeasurable
  · intro p
    refine Filter.Eventually.of_forall fun v => ?_
    have h1 := wc2b_f_bound hf (win_cl_win hT hpad p.1) p.2 v
    have h2 := wbt_vel_norm hφ (win_cl_win hT hpad p.1) (p.2, v)
    rw [norm_smul]
    have h0 : 0 ≤ C * Real.exp (-(c * ‖v‖)) := mul_nonneg hf.C_pos.le (Real.exp_pos _).le
    calc ‖f (win_cl T p.1) (p.2, v)‖ * ‖velocityGrad φ (win_cl T p.1) (p.2, v)‖
        ≤ (C * Real.exp (-(c * ‖v‖))) * K := mul_le_mul h1 h2 (norm_nonneg _) h0
      _ = (C * K) * Real.exp (-(c * ‖v‖)) := by ring
  · refine Filter.Eventually.of_forall fun v => ?_
    have hm2 : Continuous fun p : ℝ × Pos => ((p.1, (p.2, v)) : ℝ × Phase) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hF2 : Continuous fun p : ℝ × Pos => f (win_cl T p.1) (p.2, v) := hFc.comp hm2
    have hA2 : Continuous fun p : ℝ × Pos => velocityGrad φ (win_cl T p.1) (p.2, v) := hAc.comp hm2
    exact hF2.smul hA2

/-- The kernel convolution `K * J_u(x)` is measurable in `(u,x)` (the clamped time). -/
theorem win_KJ_meas {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) :
    Measurable (fun p : ℝ × Pos => kernelConvolution (testCurrent f φ (win_cl T p.1)) p.2) := by
  have hJc := win_J_cont hf hφ hT hpad
  have hG : Measurable (fun q : (ℝ × Pos) × Pos =>
      inner ℝ (CoulombCutoff.coulombKernel 1 (q.1.2 - q.2)) (testCurrent f φ (win_cl T q.1.1) q.2)) := by
    refine Measurable.inner (𝕜 := ℝ) ?_ ?_
    · exact wc2_K_meas.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    · exact hJc.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Uniform bound of the kernel convolution along the clamped current. -/
theorem win_KJ_bound {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ)
    (hT : 0 < T) (hpad : 0 < pad) (t : ℝ) (x : Pos) :
    |kernelConvolution (testCurrent f φ (win_cl T t)) x| ≤
      (K * C * (∫ v : Pos, Real.exp (-(c * ‖v‖)))) * (4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖))) := by
  have hc : 0 < c := hf.c_pos
  have hcl := win_cl_win hT hpad t
  have hJb : ∀ y : Pos, ‖testCurrent f φ (win_cl T t) y‖ ≤
      (K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)) :=
    fun y => wcb_J_bound hf hφ hcl y
  have hM : 0 ≤ K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
    mul_nonneg (mul_nonneg hφ.K_pos.le hf.C_pos.le) (integral_nonneg fun v => (Real.exp_pos _).le)
  have hkb : ∀ u : Pos, ‖CoulombCutoff.coulombKernel 1 u‖ ≤ ‖u‖ ^ (-2 : ℝ) := fun u => (wc2_coul_norm u).le
  have hJm := wc3_J_meas hf hφ hcl
  have h := (wc2_kint hc wc2_K_meas hkb hJm hM hJb x).2
  rw [← Real.norm_eq_abs]
  exact h

/-- A measurable function bounded uniformly on `ℝ` is interval integrable. -/
theorem win_ii {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M)) hg.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖g u‖ ≤ M
  rw [Real.norm_eq_abs]
  exact hM u

/-- Interval integrability transfers across a pointwise identity on `uIcc a b`. -/
theorem win_ii_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (h : ∀ u ∈ uIcc a b, f u = g u) : IntervalIntegrable g volume a b :=
  hf.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => h u (uIoc_subset_uIcc hu))

end ChaosF
