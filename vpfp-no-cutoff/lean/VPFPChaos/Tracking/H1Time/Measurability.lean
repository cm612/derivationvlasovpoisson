module

public import VPFPChaos.Tracking.H1.Bounds

/-!
# H1 with a time-dependent drift: measurability and uniform bounds

Measurability in `(u, z)` of the objects built from the time-dependent drift
`b : ℝ → (Fin k → Phase) → Fin k → Pos`, and uniform bounds over `u ∈ [0, T]`
needed for the proof of `trkH1AllTime`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Hierarchy VPFPChaos.Tracking.H1 VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- Joint measurability of the time-dependent shifted generator kernel
`(u, z, y) ↦ genK σ (φ_δ(z - ·)) y (b u y)`. -/
theorem trkH1_genKernel_time_measurable (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    {φ : (Fin k → Phase) → ℝ} (hφ2 : ContDiff ℝ 2 φ) :
    Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      trkH1_genKernel σ (b q.1.1) φ q.1.2 q.2) := by
  have hD : Continuous (fderiv ℝ φ) := hφ2.continuous_fderiv (by norm_num)
  -- measurable Tfield (b u) y
  have hTmeas : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      Tfield (b q.1.1) q.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    have h1 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        (q.2 i).2) :=
      ((measurable_pi_apply i).comp measurable_snd).snd
    have h2 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        b q.1.1 q.2 i) := by
      have h0 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
          (q.1.1, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply i).comp (hbm.comp h0)
    exact h1.prodMk h2
  have hL : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      fderiv ℝ φ (q.1.2 - q.2)) :=
    hD.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hpair : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      (fderiv ℝ φ (q.1.2 - q.2), Tfield (b q.1.1) q.2)) := hL.prodMk hTmeas
  have hfirst : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      fderiv ℝ φ (q.1.2 - q.2) (Tfield (b q.1.1) q.2)) :=
    ContinuousLinearMap.measurable_apply₂.comp hpair
  have hcont : Continuous (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      σ * ∑ i : Fin k, ∑ j : Fin 3,
        fderiv ℝ (fun w => fderiv ℝ φ w (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
          (q.1.2 - q.2) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    refine continuous_finsetSum _ fun j _ => ?_
    have hχ : ContDiff ℝ 1 (fun w => fderiv ℝ φ w
        (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have heq : (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        trkH1_genKernel σ (b q.1.1) φ q.1.2 q.2)
      = fun q => - fderiv ℝ φ (q.1.2 - q.2) (Tfield (b q.1.1) q.2)
        + σ * ∑ i : Fin k, ∑ j : Fin 3,
            fderiv ℝ (fun w => fderiv ℝ φ w (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
              (q.1.2 - q.2) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    funext q
    unfold trkH1_genKernel
    rw [genK_shift σ hφ2 q.1.2 q.2 (b q.1.1 q.2)]
    rfl
  rw [heq]
  exact hfirst.neg.add hcont.measurable

/-- Joint measurability of `(u, y) ↦ Tfield (b u) y` on `(u, z, y)`. -/
theorem trkH1_Tfield_time_measurable
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2) :
    Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      Tfield (b q.1.1) q.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      (q.2 i).2) :=
    ((measurable_pi_apply i).comp measurable_snd).snd
  have h2 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      b q.1.1 q.2 i) := by
    have h0 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (measurable_pi_apply i).comp (hbm.comp h0)
  exact h1.prodMk h2

/-- Joint measurability of `(u, z, y) ↦ Tfield (b u) z`. -/
theorem trkH1_Tfield_time_measurable_fst
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2) :
    Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      Tfield (b q.1.1) q.1.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      (q.1.2 i).2) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).snd
  have h2 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      b q.1.1 q.1.2 i) := by
    have h0 : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        (q.1.1, q.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)
    exact (measurable_pi_apply i).comp (hbm.comp h0)
  exact h1.prodMk h2

/-- Joint measurability in `(u, z)` of the time-sliced `F_δ` when the drift depends on
time. -/
theorem trkH1_measurable_Fdel_time (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    (Wf : ℝ → (Fin k → Phase) → ℝ)
    (hWm : Measurable fun q : ℝ × (Fin k → Phase) => Wf q.1 q.2)
    (δ : ℝ) (hδ : 0 < δ)
    {J : ℝ → Fin k → (Fin k → Phase) → Pos}
    (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    {g : ℝ → (Fin k → Phase) → ℝ}
    (hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2) :
    Measurable (fun q : ℝ × (Fin k → Phase) =>
      Fdel σ (b q.1) (Wf q.1) δ hδ (g q.1) (J q.1) q.2) := by
  unfold Fdel
  refine Measurable.add ?_ ?_
  · let φ : (Fin k → Phase) → ℝ := mollifier (E := Fin k → Phase) δ hδ
    have hφ2 : ContDiff ℝ 2 φ := mollifier_contDiff 2 δ hδ
    have hφc : Continuous φ := hφ2.continuous
    have hgenm : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        trkH1_genKernel σ (b X.1.1) φ X.1.2 X.2) :=
      trkH1_genKernel_time_measurable σ b hbm hφ2
    have hWm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        Wf X.1.1 X.2) :=
      hWm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hφm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        φ (X.1.2 - X.2)) :=
      hφc.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    have hgm' : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        g X.1.1 X.2) :=
      hgm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hF : Measurable (fun X : ((ℝ × (Fin k → Phase)) × (Fin k → Phase)) =>
        (trkH1_genKernel σ (b X.1.1) φ X.1.2 X.2
          - Wf X.1.1 X.2 * φ (X.1.2 - X.2)) * g X.1.1 X.2) :=
      (hgenm.sub (hWm'.mul hφm')).mul hgm'
    exact measurable_integral_param hF
  · exact Finset.measurable_sum _ fun i _ => measurable_flux_param δ hδ i hJm

/-- Joint measurability in `(u, z)` of the commutator with the time-dependent transport
field `Tfield (b u)`. -/
theorem trkH1_measurable_commK_time (δ : ℝ) (hδ : 0 < δ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    {g : ℝ × (Fin k → Phase) → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × (Fin k → Phase) =>
      commK δ hδ (Tfield (b p.1)) (fun y => g (p.1, y)) p.2) := by
  unfold commK
  have hφ : Continuous (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ)) :=
    (mollifier_contDiff 1 δ hδ).continuous_fderiv (by norm_num)
  have hT1 := trkH1_Tfield_time_measurable (k := k) b hbm
  have hT2 := trkH1_Tfield_time_measurable_fst (k := k) b hbm
  have hL : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1.2 - q.2)) :=
    hφ.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hK : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1.2 - q.2)
        (Tfield (b q.1.1) q.2 - Tfield (b q.1.1) q.1.2)) :=
    ContinuousLinearMap.measurable_apply₂.comp (hL.prodMk (hT1.sub hT2))
  have hg' : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      g (q.1.1, q.2)) :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmul : Measurable (fun q : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      g (q.1.1, q.2) * fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1.2 - q.2)
        (Tfield (b q.1.1) q.2 - Tfield (b q.1.1) q.1.2)) :=
    hg'.mul hK
  exact measurable_integral_param hmul

/-- The energy bracket with a time-dependent drift `b`, evaluated at `p = (u, z)`. -/
noncomputable def trkH1_bracketT {k : ℕ} (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (p : ℝ × (Fin k → Phase)) : ℝ :=
  (fderiv ℝ (fun r : ℝ => w r p.2) p.1 1 + (∑ i : Fin k,
      (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
        + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
        + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)))
    / w p.1 p.2
    + ((q : ℝ) / 2) * ∑ i : Fin k,
        ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
          (p.2 i).2‖ ^ 2

/-- Joint measurability of the time-dependent energy bracket. -/
theorem trkH1_measurable_bracketT (q : ℕ) (σ : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos)
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ u z, 0 < w u z) :
    Measurable (trkH1_bracketT (k := k) q σ b w) := by
  have hWq : ContDiff ℝ 2 (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw
  have hdw : Measurable (fun p : ℝ × (Fin k → Phase) =>
      fderiv ℝ (fun r : ℝ => w r p.2) p.1 1) := by
    have e : (fun p : ℝ × (Fin k → Phase) => fderiv ℝ (fun r : ℝ => w r p.2) p.1 1)
        = fun p => fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p (1, 0) :=
      funext fun p => fderiv_slice_fst (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p.1 p.2
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact (continuous_joint_dw _ hw).measurable
  have hWder : Continuous (fderiv ℝ (fun p : ℝ × (Fin k → Phase) => w p.1 p.2)) :=
    hw.continuous_fderiv (by norm_num)
  have hSum : Measurable (fun p : ℝ × (Fin k → Phase) => ∑ i : Fin k,
      (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
        + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
        + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hslice := fun p : ℝ × (Fin k → Phase) =>
      joint_slice_eq (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) hWq (b p.1) σ p i
    have heq : (fun p : ℝ × (Fin k → Phase) =>
        (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
          + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
          + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2))
        = fun p : ℝ × (Fin k → Phase) =>
          fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p ((0 : ℝ), linX i (p.2 i).2)
          + fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p
              ((0 : ℝ), linV i (b p.1 p.2 i))
          + σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
              p ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
              ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
      funext p
      exact hslice p
    rw [heq]
    have hc1 : Measurable (fun p : ℝ × (Fin k → Phase) =>
        fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p ((0 : ℝ), linX i (p.2 i).2)) := by
      have hc : Continuous (fun p : ℝ × (Fin k → Phase) =>
          fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p ((0 : ℝ), linX i (p.2 i).2)) :=
        hWder.clm_apply (continuous_const.prodMk
          ((linX i).continuous.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))))
      exact hc.measurable
    have hc2 : Measurable (fun p : ℝ × (Fin k → Phase) =>
        fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p
          ((0 : ℝ), linV i (b p.1 p.2 i))) := by
      have hvec : Measurable (fun p : ℝ × (Fin k → Phase) => ((0 : ℝ), linV i (b p.1 p.2 i))) :=
        (measurable_const : Measurable fun _ : ℝ × (Fin k → Phase) => (0 : ℝ)).prodMk ((linV i).continuous.measurable.comp
          ((measurable_pi_apply i).comp hbm))
      exact ContinuousLinearMap.measurable_apply₂.comp (hWder.measurable.prodMk hvec)
    have hc3 : Continuous (fun p : ℝ × (Fin k → Phase) =>
        σ * ∑ j : Fin 3, fderiv ℝ (fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2))
            p ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
            ((0 : ℝ), linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_fderiv_fderiv_pair _ hWq _ _)
    exact (hc1.add hc2).add hc3.measurable
  have hQ : Measurable (fun p : ℝ × (Fin k → Phase) => ∑ i : Fin k,
      ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
        (p.2 i).2‖ ^ 2) :=
    (continuous_joint_Q _ hWq (fun p => hw0 p.1 p.2)).measurable
  have hwc : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw.continuous
  have hnum : Measurable (fun p : ℝ × (Fin k → Phase) =>
      fderiv ℝ (fun r : ℝ => w r p.2) p.1 1 + ∑ i : Fin k,
        (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
          + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
          + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)) :=
    hdw.add hSum
  have hdiv : Measurable (fun p : ℝ × (Fin k → Phase) =>
      (fderiv ℝ (fun r : ℝ => w r p.2) p.1 1 + ∑ i : Fin k,
        (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
          + inner ℝ (b p.1 p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
          + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)) / w p.1 p.2) :=
    hnum.div hwc.measurable
  exact hdiv.add (measurable_const.mul hQ)

end VPFPChaos.Tracking.H1Time
