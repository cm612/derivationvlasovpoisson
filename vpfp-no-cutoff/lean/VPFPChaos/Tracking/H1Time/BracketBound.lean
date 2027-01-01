module

public import VPFPChaos.Tracking.H1Time.Measurability
public import VPFPChaos.Tracking.H1Time.BoundsTime

/-!
# H1 with a time-dependent drift: uniform bracket bound on a compact box

The product `w * bracket` is bounded on `[s, t] × K` uniformly in the time-dependent
drift, using the compact bound on `b u` and the `C²` regularity of `w`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Hierarchy VPFPChaos.Tracking.H1 VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Uniform bound on `w u z * trkH1_bracketT q σ b w (u, z)` over `u ∈ [s, t]` and
`z ∈ K`, for a compact `K`, under the uniform compact bound on the drift. -/
theorem trkH1_bracketT_mul_bound_box {T : ℝ} (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z)
    {s t : ℝ} (hs : 0 ≤ s) (htT : t ≤ T)
    {K : Set (Fin k → Phase)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc s t, ∀ z ∈ K,
      |w u z * trkH1_bracketT q σ b w (u, z)| ≤ M := by
  have hWq : ContDiff ℝ 2 (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw
  have hB : IsCompact (Icc s t ×ˢ K) := (isCompact_Icc (a := s) (b := t)).prod hK
  have hWq_cont : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw.continuous
  have hDer_cont : Continuous (fderiv ℝ (fun p : ℝ × (Fin k → Phase) => w p.1 p.2)) :=
    hw.continuous_fderiv (by norm_num)
  have hdw_cont : Continuous (fun p : ℝ × (Fin k → Phase) =>
      fderiv ℝ (fun r : ℝ => w r p.2) p.1 1) := by
    have e : (fun p : ℝ × (Fin k → Phase) => fderiv ℝ (fun r : ℝ => w r p.2) p.1 1)
        = fun p => fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p (1, 0) :=
      funext fun p => fderiv_slice_fst (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p.1 p.2
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact (continuous_joint_dw _ hw).comp (continuous_id)
  have hQ_cont : Continuous (fun p : ℝ × (Fin k → Phase) => ∑ i : Fin k,
      ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
        (p.2 i).2‖ ^ 2) :=
    continuous_joint_Q (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw (fun p => hw0 p.1 p.2)
  -- bounds on the compact box
  obtain ⟨Mw0, hMw0⟩ := hB.exists_bound_of_continuousOn hWq_cont.continuousOn
  have hMw0' : 0 ≤ max Mw0 0 := le_max_right _ _
  have hMw : ∀ p ∈ Icc s t ×ˢ K, |w p.1 p.2| ≤ max Mw0 0 := fun p hp => by
    have h := hMw0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨Md0, hMd0⟩ := hB.exists_bound_of_continuousOn hDer_cont.continuousOn
  have hMd0' : 0 ≤ max Md0 0 := le_max_right _ _
  have hMd : ∀ p ∈ Icc s t ×ˢ K,
      ‖fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p‖ ≤ max Md0 0 :=
    fun p hp => (hMd0 p hp).trans (le_max_left _ _)
  obtain ⟨Mdw0, hMdw0⟩ := hB.exists_bound_of_continuousOn hdw_cont.continuousOn
  have hMdw : ∀ p ∈ Icc s t ×ˢ K, |fderiv ℝ (fun r : ℝ => w r p.2) p.1 1| ≤ max Mdw0 0 := by
    intro p hp
    have h := hMdw0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨MQ0, hMQ0⟩ := hB.exists_bound_of_continuousOn hQ_cont.continuousOn
  have hMQ : ∀ p ∈ Icc s t ×ˢ K, |∑ i : Fin k,
      ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
        (p.2 i).2‖ ^ 2| ≤ max MQ0 0 := fun p hp => by
    have h := hMQ0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  -- bounds on `K` and on `b u`
  obtain ⟨MK0, hMK0⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  have hMK : ∀ z ∈ K, ‖z‖ ≤ max MK0 0 := by
    intro z hz
    have h := hMK0 z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨Mb0, hMb0⟩ := hbd K hK
  have hMb : ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ max Mb0 0 := fun u hu z hz =>
    (hMb0 u hu z hz).trans (le_max_left _ _)
  -- Laplacian bounds
  have hLap_cont : ∀ i : Fin k, Continuous (fun p : ℝ × (Fin k → Phase) =>
      ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
        p ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := fun i =>
    continuous_finsetSum _ fun j _ =>
      continuous_fderiv_fderiv_pair _ hWq _ _
  have hLap_bd : ∀ i : Fin k, ∃ ML : ℝ, 0 ≤ ML ∧ ∀ p ∈ Icc s t ×ˢ K,
      |∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
        p ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))| ≤ ML := by
    intro i
    obtain ⟨ML0, hML0⟩ := hB.exists_bound_of_continuousOn (hLap_cont i).continuousOn
    refine ⟨max ML0 0, le_max_right _ _, fun p hp => ?_⟩
    have h := hML0 p hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  choose ML hML0 hML using hLap_bd
  -- final constant
  set M : ℝ := max Mdw0 0 + ∑ i : Fin k,
      (max Md0 0 * (‖linX i‖ * max MK0 0)
        + max Md0 0 * (‖linV i‖ * max Mb0 0)
        + |σ| * ML i)
      + |(q : ℝ) / 2| * max Mw0 0 * max MQ0 0 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    refine add_nonneg (add_nonneg (le_max_right _ _) ?_) ?_
    · refine Finset.sum_nonneg fun i _ => ?_
      exact add_nonneg
        (add_nonneg (mul_nonneg (le_max_right _ _)
            (mul_nonneg (norm_nonneg _) (le_max_right _ _)))
          (mul_nonneg (le_max_right _ _)
            (mul_nonneg (norm_nonneg _) (le_max_right _ _))))
        (mul_nonneg (abs_nonneg _) (hML0 i))
    · positivity
  refine ⟨M, hM0, fun u hu z hz => ?_⟩
  have hu0 : u ∈ Icc (0 : ℝ) T := ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hp : (u, z) ∈ Icc s t ×ˢ K := ⟨hu, hz⟩
  have hzK : ‖z‖ ≤ max MK0 0 := hMK z hz
  -- pointwise identity
  have hmul : w u z * trkH1_bracketT q σ b w (u, z)
      = (fderiv ℝ (fun r : ℝ => w r z) u 1 + ∑ i : Fin k,
          (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
            + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))
        + ((q : ℝ) / 2) * w u z * ∑ i : Fin k,
            ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 := by
    unfold trkH1_bracketT
    have hwz : w u z ≠ 0 := (hw0 u z).ne'
    rw [mul_add, mul_div_cancel₀ _ hwz]
    ring
  -- termwise bounds
  have hterm : ∀ i : Fin k,
      |inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
          + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2| ≤
        max Md0 0 * (‖linX i‖ * max MK0 0)
          + max Md0 0 * (‖linV i‖ * max Mb0 0)
          + |σ| * ML i := by
    intro i
    have hslice := joint_slice_eq (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) hWq (b u) σ (u, z) i
    have hslice' : (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
          + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
          + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
        = fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) ((0 : ℝ), linX i (z i).2)
          + fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z)
              ((0 : ℝ), linV i (b u z i))
          + σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
              (u, z) ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
              ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := hslice
    rw [hslice']
    have hx : |fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z)
        ((0 : ℝ), linX i (z i).2)| ≤ max Md0 0 * (‖linX i‖ * max MK0 0) := by
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z))
        ((0 : ℝ), linX i (z i).2)
      have hz2 : ‖(z i).2‖ ≤ max MK0 0 := by
        have hb : ‖(z i).2‖ ≤ ‖z i‖ := norm_snd_le (z i)
        have hc : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        linarith
      have h2 : ‖((0 : ℝ), linX i (z i).2)‖ ≤ ‖linX i‖ * max MK0 0 := by
        rw [Prod.norm_def, norm_zero]
        exact max_le (by positivity)
          ((ContinuousLinearMap.le_opNorm (linX i) (z i).2).trans
            (mul_le_mul_of_nonneg_left hz2 (norm_nonneg _)))
      exact h1.trans (mul_le_mul (hMd (u, z) hp) h2 (norm_nonneg _) hMd0')
    have hbnd : |fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z)
        ((0 : ℝ), linV i (b u z i))| ≤ max Md0 0 * (‖linV i‖ * max Mb0 0) := by
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z))
        ((0 : ℝ), linV i (b u z i))
      have hbi : ‖b u z i‖ ≤ max Mb0 0 := by
        have h3 : ‖b u z i‖ ≤ ‖b u z‖ := norm_le_pi_norm (b u z) i
        linarith [hMb u hu0 z hz]
      have h2 : ‖((0 : ℝ), linV i (b u z i))‖ ≤ ‖linV i‖ * max Mb0 0 := by
        rw [Prod.norm_def, norm_zero]
        exact max_le (by positivity)
          ((ContinuousLinearMap.le_opNorm (linV i) (b u z i)).trans
            (mul_le_mul_of_nonneg_left hbi (norm_nonneg _)))
      exact h1.trans (mul_le_mul (hMd (u, z) hp) h2 (norm_nonneg _) hMd0')
    have hlap : |σ * ∑ j : Fin 3,
        fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
          (u, z) ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
          ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))| ≤ |σ| * ML i := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hML i (u, z) hp) (abs_nonneg σ)
    have htri1 := abs_add_le
      (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) ((0 : ℝ), linX i (z i).2))
      (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) ((0 : ℝ), linV i (b u z i)))
    have htri2 := abs_add_le
      (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) ((0 : ℝ), linX i (z i).2)
        + fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) ((0 : ℝ), linV i (b u z i)))
      (σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
          (u, z) ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
          ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
    linarith
  have hsum : |∑ i : Fin k,
      (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
        + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)| ≤
      ∑ i : Fin k,
        (max Md0 0 * (‖linX i‖ * max MK0 0)
          + max Md0 0 * (‖linV i‖ * max Mb0 0)
          + |σ| * ML i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
  have hQbd : |((q : ℝ) / 2) * w u z * ∑ i : Fin k,
      ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2| ≤
      |(q : ℝ) / 2| * max Mw0 0 * max MQ0 0 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hMw (u, z) hp) (abs_nonneg _))
      (hMQ (u, z) hp) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMw0')
  calc |w u z * trkH1_bracketT q σ b w (u, z)|
      = |(fderiv ℝ (fun r : ℝ => w r z) u 1 + ∑ i : Fin k,
          (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
            + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))
        + ((q : ℝ) / 2) * w u z * ∑ i : Fin k,
            ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2| := by
          rw [hmul]
    _ ≤ |fderiv ℝ (fun r : ℝ => w r z) u 1 + ∑ i : Fin k,
          (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
            + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)|
        + |((q : ℝ) / 2) * w u z * ∑ i : Fin k,
            ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2| :=
          abs_add_le _ _
    _ ≤ (max Mdw0 0 + ∑ i : Fin k,
          (max Md0 0 * (‖linX i‖ * max MK0 0)
            + max Md0 0 * (‖linV i‖ * max Mb0 0)
            + |σ| * ML i))
        + |(q : ℝ) / 2| * max Mw0 0 * max MQ0 0 := by
          refine add_le_add ?_ hQbd
          exact (abs_add_le _ _).trans (add_le_add (hMdw (u, z) hp) hsum)
    _ = M := by
          rw [hMdef]

end VPFPChaos.Tracking.H1Time
