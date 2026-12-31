module

public import VPFPChaos.Tracking.H1.LimitComm

/-!
# H1: the final energy inequality via the mollification limit

Defines the regularised right-hand side `trkH1F` and its limit `trkH1T` for the
general-exponent energy inequality with source, and proves the interface theorem
`trkH1_all : trkH1All` by taking the mollification scale `δ = 1/(n+1) → 0` in
`trkH1_energy_moll`. The flux coefficient is `q(q-1)/(2σ) + q/2` and the source
contributes `∫ q g^{q-1} S w`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- The energy bracket multiplying `G^q w` in the mollified inequality, with general
exponent `q`. -/
noncomputable def trkH1_bracket (q : ℕ) (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (p : ℝ × (Fin k → Phase)) : ℝ :=
  (fderiv ℝ (fun r : ℝ => w r p.2) p.1 1 + (∑ i : Fin k,
      (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
        + inner ℝ (b p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
        + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)))
    / w p.1 p.2
    + ((q : ℝ) / 2) * ∑ i : Fin k,
        ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
          (p.2 i).2‖ ^ 2

/-- Joint continuity of the energy bracket. -/
theorem trkH1_bracket_continuous (q : ℕ) (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b) (w : ℝ → (Fin k → Phase) → ℝ)
    (hw : ContDiff ℝ 2 fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    (hw0 : ∀ t z, 0 < w t z) :
    Continuous (trkH1_bracket (k := k) q σ b w) := by
  have hWd : ∀ p : ℝ × (Fin k → Phase), DifferentiableAt ℝ
      (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) p :=
    fun p => hw.differentiable (by norm_num) p
  have e : trkH1_bracket (k := k) q σ b w = fun p : ℝ × (Fin k → Phase) =>
      (fderiv ℝ (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) p (1, 0) + (∑ i : Fin k,
        (inner ℝ (p.2 i).2 (gradient (fun x => w p.1 (Function.update p.2 i (x, (p.2 i).2))) (p.2 i).1)
          + inner ℝ (b p.2 i) (gradient (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)
          + σ * Laplacian.laplacian (fun v => w p.1 (Function.update p.2 i ((p.2 i).1, v))) (p.2 i).2)))
      / w p.1 p.2
      + ((q : ℝ) / 2) * ∑ i : Fin k,
          ‖gradient (fun v => Real.log (w p.1 (Function.update p.2 i ((p.2 i).1, v))))
            (p.2 i).2‖ ^ 2 := by
    funext p
    unfold trkH1_bracket
    rw [fderiv_slice_fst (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) p.1 p.2 (hWd (p.1, p.2))]
  rw [e]
  exact (((continuous_joint_dw (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw).add
    (continuous_joint_S (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw b hb.continuous σ)).div
    hw.continuous (fun p => (hw0 p.1 p.2).ne')).add
    (continuous_const.mul (continuous_joint_Q (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) hw
      (fun p => hw0 p.1 p.2)))

/-- The `n`-th regularised right-hand side of `trkH1_energy_moll` at time `u`
(`δ = 1/(n+1)`). -/
noncomputable def trkH1F (q : ℕ) (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (Wf S : ℝ → (Fin k → Phase) → ℝ)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (g : ℝ → (Fin k → Phase) → ℝ)
    (n : ℕ) (u : ℝ) : ℝ :=
  (∫ z, mollConv (eiφ n) (g u) z ^ q * w u z * trkH1_bracket q σ b w (u, z))
    + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
        (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
    + (∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) *
        mollConv (eiφ n) (S u) z * w u z)
    - ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf u y * g u y) z)

/-- The limit integrand of `trkH1_all` at time `u`. -/
noncomputable def trkH1T (q : ℕ) (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (w : ℝ → (Fin k → Phase) → ℝ) (Wf S : ℝ → (Fin k → Phase) → ℝ)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (g : ℝ → (Fin k → Phase) → ℝ)
    (u : ℝ) : ℝ :=
  (∫ z, g u z ^ q * w u z * (trkH1_bracket q σ b w (u, z) - (q : ℝ) * Wf u z))
    + (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
    + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
        ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z

/-- **H1**: the natural-`q` (`q ≥ 3`) weighted energy inequality with source density
`S ≥ 0`, explicit in `q` and `σ = ν`, by the mollification limit. -/
theorem trkH1_all : trkH1All := by
  classical
  intro k σ hσ q hq T hT b Lb hb hbx Wf S hWm hW0 hWb hSm hS0 hSb J hJm hJp g hgm hg0 hgb
    hgs w hw hw0 hHI s t hs hst htT
  obtain ⟨CW, hCW⟩ := hWb
  obtain ⟨CS, hCS⟩ := hSb
  obtain ⟨Cg, hgb⟩ := hgb
  obtain ⟨𝒦, h𝒦, hgs⟩ := hgs
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : Fin k → ℝ, ∀ i, ∀ u ∈ Icc (0 : ℝ) T,
      ∫⁻ z, (‖J u i z‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal (CJ i) :=
    ⟨fun i => (hJp i).choose, fun i => (hJp i).choose_spec⟩
  have hCJ' : ∀ i u, u ∈ Icc s t → ∫⁻ z, (‖J u i z‖₊ : ℝ≥0∞) ^ (q : ℝ)
      ≤ ENNReal.ofReal (max (CJ i) 0) := fun i u hu =>
    (hCJ i u (⟨hs.trans hu.1, hu.2.trans htT⟩)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  have htT' : t ∈ Icc (0 : ℝ) T := ⟨hs.trans hst, htT⟩
  have huI : ∀ u ∈ Icc s t, u ∈ Icc (0 : ℝ) T := fun u hu => ⟨hs.trans hu.1, hu.2.trans htT⟩
  have hgmu : ∀ u, Measurable (g u) := fun u => hgm.comp (measurable_const.prodMk measurable_id)
  have hJu : ∀ i u, Measurable (J u i) :=
    fun i u => (hJm i).comp (measurable_const.prodMk measurable_id)
  have hWmu : ∀ u, Measurable (Wf u) :=
    fun u => hWm.comp (measurable_const.prodMk measurable_id)
  have hSmu : ∀ u, Measurable (S u) :=
    fun u => hSm.comp (measurable_const.prodMk measurable_id)
  have hgC' : ∀ u ∈ Icc s t, ∀ z, g u z ≤ Cg := fun u hu z => hgb u (huI u hu) z
  have hgs' : ∀ u ∈ Icc s t, ∀ z, z ∉ 𝒦 → g u z = 0 := fun u hu => hgs u (huI u hu)
  have hCg0 : 0 ≤ Cg := (hg0 s 0).trans (hgb s hsT 0)
  have hCW0 : 0 ≤ CW := (hW0 0 0).trans (hCW 0 (left_mem_Icc.mpr hT) 0)
  have hCS0 : 0 ≤ CS := (hS0 0 0).trans (hCS 0 (left_mem_Icc.mpr hT) 0)
  have hK1 : IsCompact (cthickening 1 𝒦) := h𝒦.cthickening
  have hsub : 𝒦 ⊆ cthickening 1 𝒦 := self_subset_cthickening 𝒦
  have hwc : Continuous (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hw.continuous
  have hwu : ∀ u, Continuous (w u) := fun u =>
    (hwc.comp (continuous_const.prodMk continuous_id) : Continuous fun z => w u z)
  have hBc : Continuous (trkH1_bracket q σ b w) := trkH1_bracket_continuous q σ b hb w hw hw0
  have hBu : ∀ u, Continuous (fun z => trkH1_bracket q σ b w (u, z)) := fun u =>
    (hBc.comp (continuous_const.prodMk continuous_id) : Continuous fun z =>
      trkH1_bracket q σ b w (u, z))
  have hTc : Continuous (Tfield b) := continuous_Tfield hb
  have hL0 : (0 : ℝ) ≤ 1 + (Lb : ℝ) := by positivity
  have hTL : ∀ y z, ‖Tfield b y - Tfield b z‖ ≤ (1 + (Lb : ℝ)) * ‖y - z‖ :=
    fun y z => Tfield_lipschitz b hb y z
  have hdiv := Tfield_hdiv b hb hbx
  obtain ⟨MA, hMA0, hMA⟩ := bound_on_box (Φ := fun p : ℝ × (Fin k → Phase) =>
    w p.1 p.2 * trkH1_bracket q σ b w p) (hwc.mul hBc) s t (cthickening 1 𝒦) hK1
  obtain ⟨MW, hMW0, hMW⟩ := bound_on_box (Φ := fun p : ℝ × (Fin k → Phase) => w p.1 p.2)
    hwc s t (cthickening 1 𝒦) hK1
  -- Uniform bounds for the pieces of the right-hand side.
  obtain ⟨PA, hPA⟩ : ∃ P : ℝ, P = Cg ^ q * MA * (volume (cthickening 1 𝒦)).toReal := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ P : ℝ, P = ∑ i : Fin k,
      Cg ^ (q - 2) * MW * ((volume (cthickening 2 𝒦)).toReal + max (CJ i) 0) := ⟨_, rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ P : ℝ, P = (q : ℝ) * Cg ^ (q - 1) * MW *
      ((1 + (Lb : ℝ)) * (∫ u : Fin k → Phase, ‖u‖ *
        ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖) * (Cg * (volume 𝒦).toReal)
        + CW * Cg * (volume 𝒦).toReal) := ⟨_, rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ P : ℝ, P = (q : ℝ) * Cg ^ (q - 1) * CS * MW
      * (volume (cthickening 1 𝒦)).toReal := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ c : ℝ, c = (q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2 := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    linarith
  have hcc0 : 0 ≤ cc := by
    rw [hcc]
    exact add_nonneg (div_nonneg (mul_nonneg hq0 hqm1) (by linarith))
      (div_nonneg hq0 (by norm_num))
  have hPB0 : 0 ≤ PB := by
    rw [hPB]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (pow_nonneg hCg0 (q - 2)) hMW0)
      (add_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
  have hPS0 : 0 ≤ PS := by
    rw [hPS]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq0 (pow_nonneg hCg0 (q - 1))) hCS0)
      hMW0) ENNReal.toReal_nonneg
  have hA_bd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |∫ z, mollConv (eiφ n) (g u) z ^ q * w u z * trkH1_bracket q σ b w (u, z)| ≤ PA := by
    intro n u hu
    have e : (∫ z, mollConv (eiφ n) (g u) z ^ q * w u z * trkH1_bracket q σ b w (u, z))
        = ∫ z, mollConv (eiφ n) (g u) z ^ q * (w u z * trkH1_bracket q σ b w (u, z)) := by
      simp only [mul_assoc]
    rw [e, hPA]
    exact trkH1_A_bound h𝒦 hCg0 hMA0 (hgmu u) (hg0 u) (hgC' u hu) (hgs' u hu)
      (fun z hz => hMA u hu z hz) q (by omega) n
  have hB_bd : ∀ i : Fin k, ∀ n : ℕ, ∀ u ∈ Icc s t,
      0 ≤ (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) ∧
      (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
        ≤ Cg ^ (q - 2) * MW * ((volume (cthickening 2 𝒦)).toReal + max (CJ i) 0) := by
    intro i n u hu
    constructor
    · exact integral_nonneg fun z => mul_nonneg (mul_nonneg
        (pow_nonneg (mollConv_nonneg_real (1 / ((n : ℝ) + 1)) (by positivity) (hg0 u) z) (q - 2))
        (sq_nonneg _)) (hw0 u z).le
    · exact trkH1_sq_bound h𝒦 hq hCg0 hMW0 (le_max_right (CJ i) 0) (hgmu u) (hg0 u)
        (hgC' u hu) (hgs' u hu) (fun z => (hw0 u z).le)
        (fun z hz => hMW u hu z hz) (hJu i u) (hCJ' i u hu) n
  have hSsum1 : ∀ n : ℕ, ∀ u ∈ Icc s t, ∑ i : Fin k,
      (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
        ≤ PB := by
    intro n u hu
    rw [hPB]
    exact Finset.sum_le_sum fun i _ => (hB_bd i n u hu).2
  have hSsum0 : ∀ n : ℕ, ∀ u ∈ Icc s t, 0 ≤ ∑ i : Fin k,
      (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) :=
    fun n u hu => Finset.sum_nonneg fun i _ => (hB_bd i n u hu).1
  have hC_bd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) * w u z *
        (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf u y * g u y) z)| ≤ PC := by
    intro n u hu
    have hI0 : 0 ≤ ∫ u : Fin k → Phase, ‖u‖ *
        ‖fderiv ℝ (mollifier (E := Fin k → Phase) 1 one_pos) u‖ :=
      integral_nonneg fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hgn : ∫ z, ‖g u z‖ ≤ Cg * (volume 𝒦).toReal :=
      integral_le_of_support_le h𝒦 (fun z => norm_nonneg _)
        (fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 u z)]; exact hgC' u hu z)
        (fun z hz => by rw [hgs' u hu z hz, norm_zero])
    have hWgn : ∫ z, ‖Wf u z * g u z‖ ≤ CW * Cg * (volume 𝒦).toReal :=
      integral_le_of_support_le h𝒦 (fun z => norm_nonneg _)
        (fun z _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 u z) (hg0 u z))]
          exact mul_le_mul (hCW u (huI u hu) z) (hgC' u hu z) (hg0 u z) hCW0)
        (fun z hz => by rw [hgs' u hu z hz, mul_zero, norm_zero])
    rw [hPC]
    refine (trkH1_comm_bound hTc hL0 hTL h𝒦 hq hCg0 hCW0 hMW0 (hgmu u) (hg0 u) (hgC' u hu)
      (hgs' u hu) (hWmu u) (hW0 u) (fun z => hCW u (huI u hu) z) (c := w u)
      (fun z hz => hMW u hu z hz) n).trans ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hq0 (pow_nonneg hCg0 (q - 1))) hMW0)
    exact add_le_add (mul_le_mul_of_nonneg_left hgn (mul_nonneg hL0 hI0)) hWgn
  have hS_bd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) * mollConv (eiφ n) (S u) z * w u z|
        ≤ PS := by
    intro n u hu
    rw [hPS]
    exact trkH1_src_bound h𝒦 hq hCg0 hCS0 hMW0 (hgmu u) (hg0 u) (hgC' u hu) (hgs' u hu)
      (hSmu u) (hS0 u) (fun z => hCS u (huI u hu) z) (hw0 u)
      (fun z hz => hMW u hu z hz) n
  -- Uniform bound on the regularised integrand.
  have hbd : ∀ n : ℕ, ∀ u ∈ Icc s t,
      |trkH1F q σ b w Wf S J g n u| ≤ PA + cc * PB + PS + PC := by
    intro n u hu
    have hA := abs_le.mp (hA_bd n u hu)
    have hC := abs_le.mp (hC_bd n u hu)
    have hSb' := abs_le.mp (hS_bd n u hu)
    have hcS1 := mul_le_mul_of_nonneg_left (hSsum1 n u hu) hcc0
    have hcS0 := mul_nonneg hcc0 (hSsum0 n u hu)
    have hcP := mul_nonneg hcc0 hPB0
    unfold trkH1F
    rw [← hcc, abs_le]
    constructor <;> linarith [hA.1, hA.2, hC.1, hC.2, hSb'.1, hSb'.2]
  -- Measurability in `u` for each `n`.
  have hmeas : ∀ n : ℕ, Measurable (trkH1F q σ b w Wf S J g n) := by
    intro n
    have hGJ : Measurable (fun p : ℝ × (Fin k → Phase) => mollConv (eiφ n) (g p.1) p.2) :=
      measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) hgm
    have hwJ : Measurable (fun p : ℝ × (Fin k → Phase) => w p.1 p.2) := hwc.measurable
    have hBJ : Measurable (fun p : ℝ × (Fin k → Phase) =>
        trkH1_bracket q σ b w (p.1, p.2)) := hBc.measurable
    have hAm : Measurable (fun u : ℝ => ∫ z, mollConv (eiφ n) (g u) z ^ q * w u z *
        trkH1_bracket q σ b w (u, z)) :=
      measurable_integral_param (((hGJ.pow_const q).mul hwJ).mul hBJ)
    have hBi : ∀ i : Fin k, Measurable (fun u : ℝ => ∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) := by
      intro i
      have hJi : Measurable (fun p : ℝ × (Fin k → Phase) =>
          mollConv (eiφ n) (J p.1 i) p.2) :=
        measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) (hJm i)
      exact measurable_integral_param
        (((hGJ.pow_const (q - 2)).mul ((hJi.norm).pow_const 2)).mul hwJ)
    have hSmJ : Measurable (fun p : ℝ × (Fin k → Phase) =>
        mollConv (eiφ n) (S p.1) p.2) :=
      measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) hSm
    have hSm : Measurable (fun u : ℝ => ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) *
        mollConv (eiφ n) (S u) z * w u z) :=
      measurable_integral_param
        (((measurable_const.mul (hGJ.pow_const (q - 1))).mul hSmJ).mul hwJ)
    have hWgJ : Measurable (fun p : ℝ × (Fin k → Phase) => Wf p.1 p.2 * g p.1 p.2) :=
      hWm.mul hgm
    have hCm : Measurable (fun p : ℝ × (Fin k → Phase) =>
        (q : ℝ) * mollConv (eiφ n) (g p.1) p.2 ^ (q - 1) * w p.1 p.2 *
          (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (fun y => g p.1 y) p.2
            + mollConv (eiφ n) (fun y => Wf p.1 y * g p.1 y) p.2)) :=
      ((measurable_const.mul (hGJ.pow_const (q - 1))).mul hwJ).mul
        ((measurable_commK_joint (1 / ((n : ℝ) + 1)) (by positivity) hTc hgm).add
          (measurable_mollConv_joint (1 / ((n : ℝ) + 1)) (by positivity) hWgJ))
    have hCm' : Measurable (fun u : ℝ => ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1)
        * w u z * (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf u y * g u y) z)) :=
      measurable_integral_param hCm
    exact ((hAm.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hBi i))).add
      hSm).sub hCm'
  -- Pointwise limit in `n` at each fixed `u`.
  have hlim : ∀ u ∈ Icc s t, Tendsto (fun n : ℕ => trkH1F q σ b w Wf S J g n u) atTop
      (𝓝 (trkH1T q σ b w Wf S J g u)) := by
    intro u hu
    have hgmuU := hgmu u
    have hgCu := hgC' u hu
    have hgsu := hgs' u hu
    have hg0u := hg0 u
    have hA0 := trkH1_pow_cont h𝒦 hCg0 hgmuU hg0u hgCu hgsu ((hwu u).mul (hBu u)) q (by omega)
    have hA : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g u) z ^ q * w u z *
        trkH1_bracket q σ b w (u, z)) atTop
        (𝓝 (∫ z, g u z ^ q * (w u z * trkH1_bracket q σ b w (u, z)))) := by
      refine Tendsto.congr (fun n => ?_) hA0
      congr 1
      funext z
      simp only [Pi.mul_apply]
      ring
    have hB : ∀ i : Fin k, Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) atTop
        (𝓝 (∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z)) := fun i =>
      trkH1_tendsto_sq_term h𝒦 hq hCg0 hMW0 (le_max_right (CJ i) 0) hgmuU hg0u hgCu hgsu
        (hwu u).measurable (hw0 u) (fun z hz => hMW u hu z hz) (hJu i u) (hCJ' i u hu)
    have hS : Tendsto (fun n : ℕ => ∑ i : Fin k, ∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) *
        ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z) atTop
        (𝓝 (∑ i : Fin k, ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z)) :=
      tendsto_finsetSum _ fun i _ => hB i
    have hC : Tendsto (fun n : ℕ => ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1)
        * w u z * (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
          + mollConv (eiφ n) (fun y => Wf u y * g u y) z)) atTop
        (𝓝 (∫ z, (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z))) :=
      trkH1_comm_cont hTc hL0 hTL hdiv h𝒦 hq hCg0 hCW0 hgmuU hg0u hgCu hgsu (hWmu u) (hW0 u)
        (fun z => hCW u (huI u hu) z) (hwu u)
    have hSrc : Tendsto (fun n : ℕ => ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) *
        mollConv (eiφ n) (S u) z * w u z) atTop
        (𝓝 (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)) :=
      trkH1_tendsto_src_term h𝒦 hq hCg0 hCS0 hMW0 hgmuU hg0u hgCu hgsu (hSmu u) (hS0 u)
        (fun z => hCS u (huI u hu) z) (hwu u).measurable (hw0 u)
        (fun z hz => hMW u hu z hz)
    have hint1 : Integrable (fun z => g u z ^ q * (w u z * trkH1_bracket q σ b w (u, z))) := by
      refine ei_int_of_bound ((hgmuU.pow_const q).mul ((hwu u).measurable.mul (hBu u).measurable))
        h𝒦 (C := Cg ^ q * MA) (fun z hz => ?_)
        (fun z hz => by rw [hgsu z hz, zero_pow (by omega : q ≠ 0)]; ring)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hg0u z) q)]
      exact mul_le_mul (pow_le_pow_left₀ (hg0u z) (hgCu z) q) (hMA u hu z (hsub hz))
        (abs_nonneg _) (pow_nonneg hCg0 q)
    have hint2 : Integrable (fun z => (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z)) := by
      refine ei_int_of_bound (((measurable_const.mul (hgmuU.pow_const (q - 1))).mul
        (hwu u).measurable).mul ((hWmu u).mul hgmuU)) h𝒦
        (C := (q : ℝ) * Cg ^ (q - 1) * MW * (CW * Cg)) (fun z hz => ?_)
        (fun z hz => by rw [hgsu z hz, zero_pow (by omega : q - 1 ≠ 0)]; ring)
      have hnn : 0 ≤ (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z) :=
        mul_nonneg (mul_nonneg (mul_nonneg hq0 (pow_nonneg (hg0u z) (q - 1)))
          (hw0 u z).le) (mul_nonneg (hW0 u z) (hg0u z))
      rw [abs_of_nonneg hnn]
      have h1 : (q : ℝ) * g u z ^ (q - 1) ≤ (q : ℝ) * Cg ^ (q - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg0u z) (hgCu z) (q - 1)) hq0
      have h2 : w u z ≤ MW := (le_abs_self _).trans (hMW u hu z (hsub hz))
      have h3 : Wf u z * g u z ≤ CW * Cg :=
        mul_le_mul (hCW u (huI u hu) z) (hgCu z) (hg0u z) hCW0
      exact mul_le_mul (mul_le_mul h1 h2 (hw0 u z).le (mul_nonneg hq0 (pow_nonneg hCg0 (q - 1))))
        h3 (mul_nonneg (hW0 u z) (hg0u z))
        (mul_nonneg (mul_nonneg hq0 (pow_nonneg hCg0 (q - 1))) hMW0)
    have hsplit : (∫ z, g u z ^ q * w u z *
          (trkH1_bracket q σ b w (u, z) - (q : ℝ) * Wf u z))
        = (∫ z, g u z ^ q * (w u z * trkH1_bracket q σ b w (u, z)))
          - ∫ z, (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z) := by
      rw [← integral_sub hint1 hint2]
      congr 1
      funext z
      rw [show g u z ^ q = g u z ^ (q - 1) * g u z by
        calc g u z ^ q = g u z ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
          _ = g u z ^ (q - 1) * g u z := by rw [pow_succ]]
      ring
    have hlimF : (∫ z, g u z ^ q * w u z *
          (trkH1_bracket q σ b w (u, z) - (q : ℝ) * Wf u z))
        + (∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
        + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
            ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z
        = ((∫ z, g u z ^ q * (w u z * trkH1_bracket q σ b w (u, z)))
            - ∫ z, (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z))
          + ((∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
            + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
                ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z) := by
      rw [hsplit]
      ring
    rw [show trkH1T q σ b w Wf S J g u
        = ((∫ z, g u z ^ q * (w u z * trkH1_bracket q σ b w (u, z)))
            - ∫ z, (q : ℝ) * g u z ^ (q - 1) * w u z * (Wf u z * g u z))
          + ((∫ z, (q : ℝ) * g u z ^ (q - 1) * S u z * w u z)
            + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
                ∫ z, g u z ^ (q - 2) * ‖J u i z‖ ^ 2 * w u z) from hlimF]
    have hT := (hA.sub hC).add (hSrc.add (hS.const_mul
      ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2)))
    have hFeq : ∀ n : ℕ, (∫ z, mollConv (eiφ n) (g u) z ^ q * w u z *
        trkH1_bracket q σ b w (u, z))
        + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
            (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) * ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)
        + (∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) *
            mollConv (eiφ n) (S u) z * w u z)
        - ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) * w u z *
            (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
              + mollConv (eiφ n) (fun y => Wf u y * g u y) z)
        = ((∫ z, mollConv (eiφ n) (g u) z ^ q * w u z * trkH1_bracket q σ b w (u, z))
            - ∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) * w u z *
                (commK (1 / ((n : ℝ) + 1)) (by positivity) (Tfield b) (g u) z
                  + mollConv (eiφ n) (fun y => Wf u y * g u y) z))
          + ((∫ z, (q : ℝ) * mollConv (eiφ n) (g u) z ^ (q - 1) *
                mollConv (eiφ n) (S u) z * w u z)
            + ((q : ℝ) * ((q : ℝ) - 1) / (2 * σ) + (q : ℝ) / 2) * ∑ i : Fin k,
                (∫ z, mollConv (eiφ n) (g u) z ^ (q - 2) *
                  ‖mollConv (eiφ n) (J u i) z‖ ^ 2 * w u z)) := by
      intro n; ring
    exact Tendsto.congr (fun n => (hFeq n).symm) hT
  -- Dominated convergence on `[s,t]`.
  have hI := ei_dct_interval hst hmeas hbd hlim
  -- Fixed-time limits at `s` and `t`.
  have hLt : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g t) z ^ q * w t z) atTop
      (𝓝 (∫ z, g t z ^ q * w t z)) :=
    trkH1_pow_cont h𝒦 hCg0 (hgmu t) (hg0 t) (hgC' t ⟨hst, le_rfl⟩) (hgs' t ⟨hst, le_rfl⟩)
      (hwu t) q (by omega)
  have hLs : Tendsto (fun n : ℕ => ∫ z, mollConv (eiφ n) (g s) z ^ q * w s z) atTop
      (𝓝 (∫ z, g s z ^ q * w s z)) :=
    trkH1_pow_cont h𝒦 hCg0 (hgmu s) (hg0 s) (hgC' s ⟨le_rfl, hst⟩) (hgs' s ⟨le_rfl, hst⟩)
      (hwu s) q (by omega)
  have hn : ∀ n : ℕ, (∫ z, mollConv (eiφ n) (g t) z ^ q * w t z)
      ≤ (∫ z, mollConv (eiφ n) (g s) z ^ q * w s z)
        + ∫ u in s..t, trkH1F q σ b w Wf S J g n u := fun n => by
    have h0 := trkH1_energy_moll q hq σ hσ b hb hbx (T := T) hT Wf S hWm hW0 ⟨CW, hCW⟩
      hSm hS0 ⟨CS, hCS⟩ J hJm g hgm hg0 hgb h𝒦 hgs w hw hw0 hJp hHI
      (1 / ((n : ℝ) + 1)) (by positivity) s t hs hst htT
    simpa only [trkH1F, trkH1_bracket] using h0
  have hR := hLs.add hI
  change ∫ z, g t z ^ q * w t z
    ≤ (∫ z, g s z ^ q * w s z) + ∫ u in s..t, trkH1T q σ b w Wf S J g u
  exact le_of_tendsto_of_tendsto' hLt hR hn

end VPFPChaos.Tracking.H1
