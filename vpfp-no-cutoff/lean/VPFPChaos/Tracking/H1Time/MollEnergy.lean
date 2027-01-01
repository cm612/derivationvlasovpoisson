module

public import VPFPChaos.Tracking.H1Time.Interface
public import VPFPChaos.Tracking.H1Time.Pow
public import VPFPChaos.Tracking.H1Time.BracketBound
public import VPFPChaos.Tracking.H1.LocalIntegrability
public import VPFPChaos.Tracking.H1.PerUBound

/-!
# H1 with a time-dependent drift: mollified energy inequality

Adaptation of `trkH1_energy_moll` to `trkH1WeakTime`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1Time

open VPFPChaos.Hierarchy VPFPChaos.Tracking.H1 VPFPChaos.Tracking.Interface

variable {k : ℕ}
/-- **The mollified energy inequality** for general `q ≥ 3`, with time-dependent drift,
killing rate `Wf` and source `S`, at a fixed scale `δ > 0`. -/
theorem trkH1_energy_moll_time (q : ℕ) (hq : 3 ≤ q) (σ : ℝ) (hσ : 0 < σ)
    {T : ℝ} (hT : 0 ≤ T)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : ∀ u, LipschitzWith Lb (b u))
    (hbx : ∀ u : ℝ, ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b u z = b u z')
    (hbm : Measurable fun p : ℝ × (Fin k → Phase) => b p.1 p.2)
    (hbd : ∀ K : Set (Fin k → Phase), IsCompact K →
      ∃ Mb : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ K, ‖b u z‖ ≤ Mb)
    (Wf S : ℝ → (Fin k → Phase) → ℝ)
    (hWm : Measurable fun p : ℝ × (Fin k → Phase) => Wf p.1 p.2)
    (hW0 : ∀ u z, 0 ≤ Wf u z)
    (hWb : ∃ CW : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z, Wf u z ≤ CW)
    (hSm : Measurable fun p : ℝ × (Fin k → Phase) => S p.1 p.2)
    (hS0 : ∀ u z, 0 ≤ S u z)
    (hSb : ∃ CS : ℝ, ∀ u ∈ Icc (0 : ℝ) T, ∀ z, S u z ≤ CS)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos)
    (hJm : ∀ i, Measurable fun p : ℝ × (Fin k → Phase) => J p.1 i p.2)
    (g : ℝ → (Fin k → Phase) → ℝ)
    (hgm : Measurable fun p : ℝ × (Fin k → Phase) => g p.1 p.2)
    (hg0 : ∀ t z, 0 ≤ g t z)
    {Cg : ℝ} (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦)
    (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : trkH1WeakTime k σ T b Wf S J g)
    (δ : ℝ) (hδ : 0 < δ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ z, mollConv (mollifier δ hδ) (g t) z ^ q * w t z
        ≤ (∫ z, mollConv (mollifier δ hδ) (g s) z ^ q * w s z)
        + ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k,
                  ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          + (∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z)
          - ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) := by
  classical
  obtain ⟨CW, hCW⟩ := hWb
  obtain ⟨CS, hCS⟩ := hSb
  choose CJ hCJ using hJp
  have hCJ0 : ∀ i, 0 ≤ max (CJ i) 0 := fun i => le_max_right _ _
  have hCJ' : ∀ i, ∀ t ∈ Icc (0:ℝ) T,
      ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal (max (CJ i) 0) :=
    fun i t ht => (hCJ i t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans htT⟩
  have hu'' : ∀ u ∈ Icc s t, u ∈ Icc (0:ℝ) T := fun u hu => ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hCg0 : 0 ≤ Cg := (hg0 s 0).trans (hgb s hs' 0)
  have hCW0 : 0 ≤ CW := (hW0 0 0).trans (hCW 0 (left_mem_Icc.mpr hT) 0)
  have hCS0 : 0 ≤ CS := (hS0 0 0).trans (hCS 0 (left_mem_Icc.mpr hT) 0)
  have hWfm : ∀ u, Measurable (Wf u) := fun u => hWm.comp (measurable_const.prodMk measurable_id)
  have hWb' : ∀ u ∈ Icc (0:ℝ) T, ∀ y, |Wf u y| ≤ |CW| := fun u hu y => by
    rw [abs_of_nonneg (hW0 u y)]
    exact (hCW u hu y).trans (le_abs_self _)
  obtain ⟨CF, hCF⟩ := trkH1_exists_bound_Fdel_unif_q_time (T := T) (k := k) (q := q) (by omega) σ b hbd
    (CW0 := |CW|) δ hδ h𝒦 Cg (fun i => max (CJ i) 0) hCJ0
  have hgmu : ∀ t, Measurable (g t) := fun t => hgm.comp (measurable_const.prodMk measurable_id)
  have hJm' : ∀ t i, Measurable (J t i) :=
    fun t i => (hJm i).comp (measurable_const.prodMk measurable_id)
  have hSm' : ∀ u, Measurable (S u) := fun u => hSm.comp (measurable_const.prodMk measurable_id)
  have hFb : ∀ u ∈ Icc (0:ℝ) T, ∀ z, |Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z| ≤ CF := fun u hu z =>
    hCF u hu (Wf u) (hWb' u hu) (J u) (fun i => hCJ' i u hu) z (g u) (hgmu u)
      (fun y => by rw [abs_of_nonneg (hg0 u y)]; exact hgb u hu y) (fun y hy => hgs u hu y hy)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFb s hs' 0)
  have hKc : IsCompact (cthickening δ 𝒦) := h𝒦.cthickening
  have hGm : Measurable (fun p : ℝ × (Fin k → Phase) => mollConv (mollifier δ hδ) (g p.1) p.2) :=
    measurable_mollConv_joint δ hδ hgm
  have hSmj : Measurable (fun p : ℝ × (Fin k → Phase) =>
      mollConv (mollifier δ hδ) (S p.1) p.2) :=
    measurable_mollConv_joint δ hδ hSm
  have hG0 : ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ mollConv (mollifier δ hδ) (g t) z := fun t _ z =>
    mollConv_nonneg_real δ hδ (fun y => hg0 t y) z
  have hGC : ∀ t ∈ Icc (0:ℝ) T, ∀ z, mollConv (mollifier δ hδ) (g t) z ≤ Cg := fun t ht z =>
    mollConv_le_real δ hδ (hgmu t) (fun y => hg0 t y) (hgb t ht) z
  have hGs : ∀ t ∈ Icc (0:ℝ) T, ∀ z, z ∉ cthickening δ 𝒦 →
      mollConv (mollifier δ hδ) (g t) z = 0 :=
    fun t ht z hz => mollConv_eq_zero_of_far δ hδ (hgs t ht) hz
  have hSC : ∀ u ∈ Icc (0:ℝ) T, ∀ z, |mollConv (mollifier δ hδ) (S u) z| ≤ CS := by
    intro u hu z
    rw [abs_of_nonneg (mollConv_nonneg_real δ hδ (fun y => hS0 u y) z)]
    exact mollConv_le_real δ hδ (hSm' u) (fun y => hS0 u y) (fun y => hCS u hu y) z
  have hCFS : ∀ u ∈ Icc (0:ℝ) T, ∀ z,
      |Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z| ≤ CF + CS :=
    fun u hu z => (abs_add_le _ _).trans (add_le_add (hFb u hu z) (hSC u hu z))
  have hCFS0 : 0 ≤ CF + CS := add_nonneg hCF0 hCS0
  have hGcont : ∀ t ∈ Icc (0:ℝ) T, Continuous (mollConv (mollifier δ hδ) (g t)) := fun t ht =>
    (cont_mollConv_compact δ hδ (hgmu t) (C := Cg)
      (fun y => by rw [abs_of_nonneg (hg0 t y)]; exact hgb t ht y) h𝒦 (hgs t ht)).1
  have hwc : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw.continuous
  have hwm : Measurable (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hwc.measurable
  have hwslice : ∀ u : ℝ, ContDiff ℝ 2 (w u) := fun u => hw.comp (contDiff_const.prodMk contDiff_id)
  have hdwc : Continuous (fun p : ℝ × (Fin k → Phase) => fderiv ℝ (fun r => w r p.2) p.1 1) := by
    have e : (fun p : ℝ × (Fin k → Phase) => fderiv ℝ (fun r => w r p.2) p.1 1)
        = fun p => fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p (1, 0) :=
      funext fun p => fderiv_slice_fst (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) p.1 p.2
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact continuous_joint_dw _ hw
  have hdwu : ∀ u : ℝ, Continuous (fun z => fderiv ℝ (fun r => w r z) u 1) := fun u => by
    have e : (fun z => fderiv ℝ (fun r => w r z) u 1)
        = fun z => fderiv ℝ (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) (u, z) (1, 0) :=
      funext fun z => fderiv_slice_fst (fun p' : ℝ × (Fin k → Phase) => w p'.1 p'.2) u z
        (hw.differentiable (by norm_num) _)
    rw [e]
    exact (continuous_joint_dw _ hw).comp (continuous_const.prodMk continuous_id)
  have hHm : Measurable (trkH1_bracketT (k := k) q σ b w) :=
    trkH1_measurable_bracketT q σ b hbm w hw hw0
  have hwgt : ∀ u z, 0 ≤ w u z := fun u z => (hw0 u z).le
  have hdwm : Measurable (fun p : ℝ × (Fin k → Phase) => fderiv ℝ (fun r => w r p.2) p.1 1) :=
    hdwc.measurable
  obtain ⟨Mw, hMw0, hMw⟩ := bound_on_box hwc s t _ hKc
  obtain ⟨Mdw, hMdw0, hMdw⟩ := bound_on_box hdwc s t _ hKc
  obtain ⟨MWB, hMWB0, hMWB⟩ := trkH1_bracketT_mul_bound_box (T := T) q σ b hbd w hw hw0
    (s := s) (t := t) hs htT hKc
  -- commutator bound
  obtain ⟨Cc, hCc⟩ := trkH1_comm_bound_time δ hδ b (L := 1 + (Lb : ℝ)) (by positivity)
    (fun u y z => Tfield_lipschitz (b u) (hb u) y z) h𝒦 (Cg := Cg)
  have hCm : ∀ t ∈ Icc (0:ℝ) T, ∀ z, 0 ≤ mollConv (mollifier δ hδ) (fun y => Wf t y * g t y) z ∧
      mollConv (mollifier δ hδ) (fun y => Wf t y * g t y) z ≤ CW * Cg := by
    intro t ht z
    have hf0 : ∀ y, 0 ≤ Wf t y * g t y := fun y => mul_nonneg (hW0 t y) (hg0 t y)
    have hfb : ∀ y, Wf t y * g t y ≤ CW * Cg := fun y =>
      mul_le_mul (hCW t ht y) (hgb t ht y) (hg0 t y) hCW0
    exact ⟨mollConv_nonneg_real δ hδ hf0 z, mollConv_le_real δ hδ ((hWfm t).mul (hgmu t)) hf0 hfb z⟩
  have ht' : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst, htT⟩
  have hCc0 : 0 ≤ Cc := (abs_nonneg _).trans (hCc s (g s) (hgmu s)
    (fun y => by rw [abs_of_nonneg (hg0 s y)]; exact hgb s hs' y) (hgs s hs') 0)
  have hGs' : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 → mollConv (mollifier δ hδ) (g u) z = 0 :=
    fun u hu z hz => hGs u (hu'' u hu) z hz
  have hwtc : ∀ t : ℝ, Continuous (fun z : Fin k → Phase => w t z) := fun t =>
    hwc.comp (continuous_const.prodMk continuous_id)
  have hAint : ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun z => mollConv (mollifier δ hδ) (g t) z ^ q * w t z) volume := fun t ht =>
    Continuous.integrable_of_hasCompactSupport (((hGcont t ht).pow q).mul (hwtc t))
      (HasCompactSupport.intro hKc (fun z hz => by
        rw [hGs t ht z hz, zero_pow (by omega : q ≠ 0), zero_mul]))
  -- X term: measurability, bound, support, interval integrability
  have hXm := (((hGm.pow_const q).mul hwm)).mul hHm
  have hXbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)| ≤ Cg ^ q * MWB := by
    intro u hu z hz
    have hEq : mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
          ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
              (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
              + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
            + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
        = mollConv (mollifier δ hδ) (g u) z ^ q * (w u z * trkH1_bracketT q σ b w (u, z)) := by
      unfold trkH1_bracketT
      ring
    rw [hEq, abs_mul]
    exact mul_le_mul (abs_pow_le_of (hG0 u (hu'' u hu) z) (hGC u (hu'' u hu) z) q)
      (hMWB u hu z hz) (abs_nonneg _) (pow_nonneg hCg0 q)
  have hXsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 →
      mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2) = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz, zero_pow (by omega : q ≠ 0), zero_mul, zero_mul]
  have hXi : IntervalIntegrable (fun u => ∫ z, mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)) hXm hst hKc
      (bdd_all_of (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
        (mul_nonneg (pow_nonneg hCg0 _) hMWB0) hXbd hXsupp) hXsupp
  -- source term measurability, bound, interval integrability
  have hSmb : ∀ u ∈ Icc (0:ℝ) T, ∀ z, |mollConv (mollifier δ hδ) (S u) z| ≤ CS := fun u hu z => hSC u hu z
  have hSourceM : Measurable (fun p : ℝ × (Fin k → Phase) =>
      (q : ℝ) * mollConv (mollifier δ hδ) (g p.1) p.2 ^ (q - 1) *
        mollConv (mollifier δ hδ) (S p.1) p.2 * w p.1 p.2) :=
    (((measurable_const.mul (hGm.pow_const (q - 1))).mul hSmj).mul hwm)
  have hSourceBd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) *
        mollConv (mollifier δ hδ) (S u) z * w u z| ≤ (q : ℝ) * Cg ^ (q - 1) * CS * Mw := by
    intro u hu z hz
    have hG0' := hG0 u (hu'' u hu) z
    have hGC' := hGC u (hu'' u hu) z
    have hSC' : |mollConv (mollifier δ hδ) (S u) z| ≤ CS := hSC u (hu'' u hu) z
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    exact abs_mul4_le (by rw [abs_of_nonneg hq0]) (abs_pow_le_of hG0' hGC' (q - 1))
      hSC' (hMw u hu z hz) hq0 (pow_nonneg hCg0 (q - 1)) hCS0
  have hSourceSupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 →
      (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) *
        mollConv (mollifier δ hδ) (S u) z * w u z = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz, zero_pow (by omega : q - 1 ≠ 0)]; ring
  have hSi : IntervalIntegrable (fun u => ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) *
        mollConv (mollifier δ hδ) (S u) z * w u z) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) *
        mollConv (mollifier δ hδ) (S u) z * w u z) hSourceM hst hKc
      (bdd_all_of (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) *
        mollConv (mollifier δ hδ) (S u) z * w u z)
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hCg0 _)) hCS0) hMw0)
        hSourceBd hSourceSupp) hSourceSupp
  -- commutator + killing term Y
  have hYm : Measurable (fun p : ℝ × (Fin k → Phase) => (fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) p.1 p.2) :=
    ((measurable_const.mul (hGm.pow_const (q - 1))).mul hwm).mul
      ((trkH1_measurable_commK_time δ hδ b hbm hgm).add
        (measurable_mollConv_joint δ hδ (hWm.mul hgm)))
  have hYbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)| ≤ (q : ℝ) * Cg ^ (q - 1) * Mw * (Cc + CW * Cg) := by
    intro u hu z hz
    have hu0 := hu'' u hu
    have hc : |commK δ hδ (Tfield (b u)) (g u) z| ≤ Cc :=
      hCc u (g u) (hgmu u) (fun y => by rw [abs_of_nonneg (hg0 u y)]; exact hgb u hu0 y)
        (hgs u hu0) z
    have hm := hCm u hu0 z
    have hsum : |commK δ hδ (Tfield (b u)) (g u) z
        + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z| ≤ Cc + CW * Cg :=
      abs_add_le_of hc (by rw [abs_of_nonneg hm.1]; exact hm.2)
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hq1 : |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1)| ≤ (q : ℝ) * Cg ^ (q - 1) := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_left (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) (q - 1)) hq0
    exact abs_mul3_le hq1 (hMw u hu z hz) hsum (mul_nonneg hq0 (pow_nonneg hCg0 _)) hMw0
  have hYsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 →
      (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z) = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz, zero_pow (by omega : q - 1 ≠ 0)]; ring
  have hYi : IntervalIntegrable (fun u => ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) hYm hst hKc
      (bdd_all_of (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z))
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hCg0 _)) hMw0)
          (add_nonneg hCc0 (mul_nonneg hCW0 hCg0)))
        hYbd hYsupp) hYsupp
  -- Z terms (one for each i)
  have hKJ' : ∀ i, ∃ K : ℝ, ∀ f : (Fin k → Phase) → Pos, Measurable f →
      (∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal (max (CJ i) 0)) →
      ∀ z, ‖mollConv (mollifier δ hδ) f z‖ ≤ K :=
    fun i => trkH1_exists_norm_mollConv_le (q := q) (by omega) δ hδ (le_max_right _ _)
  choose KJ hKJ using hKJ'
  have hZi : ∀ i : Fin k, IntervalIntegrable (fun u => ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) volume s t := by
    intro i
    have hZm : Measurable (fun p : ℝ × (Fin k → Phase) => (fun u z => mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) p.1 p.2) :=
      ((hGm.pow_const (q - 2)).mul ((measurable_mollConv_joint δ hδ (hJm i)).norm.pow_const 2)).mul hwm
    have hZbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
        |mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z| ≤ Cg ^ (q - 2) * KJ i ^ 2 * Mw := by
      intro u hu z hz
      have hu0 := hu'' u hu
      have hN : ‖mollConv (mollifier δ hδ) (J u i) z‖ ≤ KJ i :=
        hKJ i (J u i) (hJm' u i) (hCJ' i u hu0) z
      have hN2 : |‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2| ≤ KJ i ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hN 2
      exact abs_mul3_le (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) (q - 2)) hN2 (hMw u hu z hz)
        (pow_nonneg hCg0 _) (sq_nonneg _)
    have hZsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 →
        mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z = 0 :=
      fun u hu z hz => by rw [hGs' u hu z hz, zero_pow (by omega : q - 2 ≠ 0)]; ring
    exact intervalIntegrable_param_integral (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) hZm hst hKc
      (bdd_all_of (F := fun u z => mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
        (mul_nonneg (mul_nonneg (pow_nonneg hCg0 _) (sq_nonneg _)) hMw0)
        hZbd hZsupp) hZsupp
  have hZsum : IntervalIntegrable (fun u => ∑ i : Fin k, ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z) volume s t := by
    have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.univ : Finset (Fin k))
      (fun i (_ : i ∈ Finset.univ) => hZi i)
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hBi : IntervalIntegrable (fun u => ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k, ∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
      volume s t := hZsum.const_mul _
  have hPsi := ((hXi.add hBi).add hSi).sub hYi
  -- the F term (pointwise in z) and its integrability
  have hFm : Measurable (fun p : ℝ × (Fin k → Phase) => (fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) p.1 p.2) :=
    (((measurable_const.mul (hGm.pow_const (q - 1))).mul
        ((trkH1_measurable_Fdel_time (k := k) σ b hbm Wf hWm δ hδ hJm hgm).add hSmj)).mul hwm).add
      ((hGm.pow_const q).mul hdwc.measurable)
  have hFbd : ∀ u ∈ Icc s t, ∀ z ∈ cthickening δ 𝒦,
      |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1| ≤ (q : ℝ) * Cg ^ (q - 1) * (CF + CS) * Mw + Cg ^ q * Mdw := by
    intro u hu z hz
    have hu0 := hu'' u hu
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z)
        * w u z| ≤ (q : ℝ) * Cg ^ (q - 1) * (CF + CS) * Mw :=
      abs_mul4_le (by rw [abs_of_nonneg hq0]) (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) (q - 1))
        (hCFS u hu0 z) (hMw u hu z hz) hq0 (pow_nonneg hCg0 _) hCFS0
    have h2 : |mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1|
        ≤ Cg ^ q * Mdw := by
      rw [abs_mul]
      exact mul_le_mul (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) q) (hMdw u hu z hz)
        (abs_nonneg _) (pow_nonneg hCg0 _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hFsupp : ∀ u ∈ Icc s t, ∀ z, z ∉ cthickening δ 𝒦 →
      (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 = 0 :=
    fun u hu z hz => by rw [hGs' u hu z hz, zero_pow (by omega : q - 1 ≠ 0), zero_pow (by omega : q ≠ 0)]; ring
  have hMF0 : 0 ≤ (q : ℝ) * Cg ^ (q - 1) * (CF + CS) * Mw + Cg ^ q * Mdw :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hCg0 _)) hCFS0) hMw0)
      (mul_nonneg (pow_nonneg hCg0 _) hMdw0)
  have hFbdAll := bdd_all_of (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) hMF0 hFbd hFsupp
  have hFi : IntervalIntegrable (fun u => ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) volume s t :=
    intervalIntegrable_param_integral (F := fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) hFm hst hKc hFbdAll hFsupp
  have hFint : Integrable (fun z => ∫ u in s..t, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) volume :=
    integrable_interval_z (F := fun p : ℝ × (Fin k → Phase) => (fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) p.1 p.2) hFm hst hKc
      hFbdAll hFsupp
  -- pointwise in z
  have hpt : ∀ z, mollConv (mollifier δ hδ) (g t) z ^ q * w t z
      - mollConv (mollifier δ hδ) (g s) z ^ q * w s z ≤ ∫ u in s..t, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 := by
    intro z
    exact trkH1_pow_pointwise_time q (by omega) σ b hbm Wf S hWm hSm hS0 δ hδ h𝒦 hT g hgm hg0 hgb (fun u hu z => hCS u hu z) J hJm hCFS w hw hw0 HI z hs hst htT
  have hmono : ∫ z, (mollConv (mollifier δ hδ) (g t) z ^ q * w t z
      - mollConv (mollifier δ hδ) (g s) z ^ q * w s z)
      ≤ ∫ z, ∫ u in s..t, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 :=
    integral_mono ((hAint t ht').sub (hAint s hs')) hFint hpt
  have hfub : ∫ z, ∫ u in s..t, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 = ∫ u in s..t, ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 :=
    fubini_interval (F := fun p : ℝ × (Fin k → Phase) => (fun u z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) p.1 p.2) hFm hst hKc
      hFbdAll hFsupp
  have hu_bd : ∀ u ∈ Icc s t, ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 ≤ ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          + (∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z)
          - ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) := by
    intro u hu
    have hu0 := hu'' u hu
    have hper := trkH1_perU_bound q hq σ hσ (b u) (hb u) (hbx u) (Wf u) (hWfm u) (hW0 u) (hCW u hu0) δ hδ h𝒦
      (g u) (hgmu u) (hg0 u) (hgb u hu0) (hgs u hu0) (J u)
      (fun i => trkH1_locallyIntegrable_of_lint (q := q) (by omega) (hJm' u i) (le_max_right _ _) (hCJ' i u hu0))
      (w u) (hwslice u) (hw0 u) (fun z => fderiv ℝ (fun r : ℝ => w r z) u 1) (hdwu u)
    have hFFsplit : ∫ z, ((q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1)
        = (∫ z, ((q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1))
          + ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z := by
      have hI1 : Integrable (fun z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) := by
        refine integrable_of_bdd_compact (C := (q : ℝ) * Cg ^ (q - 1) * CF * Mw + Cg ^ q * Mdw) ?_ (fun z => ?_) hKc (fun z hz => ?_)
        · have hmeasF : Measurable (fun z : Fin k → Phase => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1) := by
            have h0 := hFm.comp (measurable_const.prodMk measurable_id : Measurable fun z : Fin k → Phase => (u, z))
            simpa only [Function.comp_def] using h0
          have hmeasS : Measurable (fun z : Fin k → Phase => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z) := by
            have h0 := hSourceM.comp (measurable_const.prodMk measurable_id : Measurable fun z : Fin k → Phase => (u, z))
            simpa only [Function.comp_def] using h0
          have hEq : (fun z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1)
              = fun z => ((q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1)
                - (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z := by
            funext z; ring
          rw [hEq]
          exact hmeasF.sub hmeasS
        · have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
          by_cases hzK : z ∈ cthickening δ 𝒦
          · have h1 : |(q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z| ≤ (q : ℝ) * Cg ^ (q - 1) * CF * Mw :=
              abs_mul4_le (by rw [abs_of_nonneg hq0]) (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) (q - 1))
                (hFb u hu0 z) (hMw u hu z hzK) hq0 (pow_nonneg hCg0 _) hCF0
            have h2 : |mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1| ≤ Cg ^ q * Mdw := by
              rw [abs_mul]
              exact mul_le_mul (abs_pow_le_of (hG0 u hu0 z) (hGC u hu0 z) q) (hMdw u hu z hzK) (abs_nonneg _) (pow_nonneg hCg0 _)
            exact (abs_add_le _ _).trans (add_le_add h1 h2)
          · have hB0 : 0 ≤ (q : ℝ) * Cg ^ (q - 1) * CF * Mw + Cg ^ q * Mdw :=
              add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hCg0 _)) hCF0) hMw0)
                (mul_nonneg (pow_nonneg hCg0 _) hMdw0)
            rw [hGs' u hu z hzK, zero_pow (by omega : q - 1 ≠ 0), zero_pow (by omega : q ≠ 0)]
            have hzero : (q : ℝ) * 0 * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z
                + 0 * fderiv ℝ (fun r : ℝ => w r z) u 1 = 0 := by ring
            rw [hzero, abs_zero]
            exact hB0
        · rw [hGs' u hu z hz, zero_pow (by omega : q - 1 ≠ 0), zero_pow (by omega : q ≠ 0)]
          ring
      have hI2meas : Measurable (fun z : Fin k → Phase => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z) := by
        have h0 := hSourceM.comp (measurable_const.prodMk measurable_id : Measurable fun z : Fin k → Phase => (u, z))
        simpa only [Function.comp_def] using h0
      have hI2 : Integrable (fun z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z) :=
        integrable_of_bdd_compact hI2meas
          (C := (q : ℝ) * Cg ^ (q - 1) * CS * Mw)
          (fun z => by
            by_cases hzK : z ∈ cthickening δ 𝒦
            · exact hSourceBd u hu z hzK
            · rw [hSourceSupp u hu z hzK, abs_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hCg0 _)) hCS0) hMw0)
          hKc (fun z hz => hSourceSupp u hu z hz)
      have e : (fun z => (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1)
          = fun z => ((q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1)
            + (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z := by
        funext z; ring
      rw [e, integral_add hI1 hI2]
    rw [hFFsplit]
    refine le_of_le_of_eq (add_le_add hper (le_refl (∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z))) ?_
    abel
  have hu_int : ∫ u in s..t, ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * (Fdel σ (b u) (Wf u) δ hδ (g u) (J u) z + mollConv (mollifier δ hδ) (S u) z) * w u z + mollConv (mollifier δ hδ) (g u) z ^ q * fderiv ℝ (fun r : ℝ => w r z) u 1 ≤ ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ q * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b u z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + ((q : ℝ) / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (q - 2) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          + (∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * mollConv (mollifier δ hδ) (S u) z * w u z)
          - ∫ z, (q : ℝ) * mollConv (mollifier δ hδ) (g u) z ^ (q - 1) * w u z *
              (commK δ hδ (Tfield (b u)) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf u y * g u y) z)) := by
    exact intervalIntegral.integral_mono_on hst hFi hPsi hu_bd
  linarith [hmono, hfub, hu_int, integral_sub (hAint t ht') (hAint s hs')]

end VPFPChaos.Tracking.H1Time