module

public import RieszChaos.ProofsB.Target1
public import RieszChaos.ProofsB.TailLocalization

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

/-! ## Sharp truncated kernel and the truncated pair kernel `m2HR` -/

/-- Sharp truncation of the Riesz kernel below radius `r0`. -/
noncomputable def m2Ktr (r0 : ℝ) (x : Pos) : Pos :=
  if r0 ≤ ‖x‖ then rieszKernel 2 x else 0

lemma m2Ktr_eq_riesz {r0 : ℝ} {x : Pos} (h : r0 ≤ ‖x‖) :
    m2Ktr r0 x = rieszKernel 2 x := by
  simp [m2Ktr, h]

lemma m2Ktr_eq_zero {r0 : ℝ} {x : Pos} (h : ‖x‖ < r0) : m2Ktr r0 x = 0 := by
  simp [m2Ktr, not_le.mpr h]

lemma m2Ktr_norm (r0 : ℝ) (x : Pos) :
    ‖m2Ktr r0 x‖ = if r0 ≤ ‖x‖ then ‖x‖ ^ (-(2 : ℝ)) else 0 := by
  unfold m2Ktr
  by_cases h : r0 ≤ ‖x‖
  · rw [if_pos h, if_pos h, d13_norm_rieszKernel_two]
  · rw [if_neg h, if_neg h, norm_zero]

lemma m2Ktr_sub_norm (r0 : ℝ) (x : Pos) :
    ‖m2Ktr r0 x - rieszKernel 2 x‖ = if ‖x‖ < r0 then ‖x‖ ^ (-(2 : ℝ)) else 0 := by
  unfold m2Ktr
  by_cases h : r0 ≤ ‖x‖
  · rw [if_pos h, sub_self, norm_zero, if_neg (not_lt.mpr h)]
  · have hlt : ‖x‖ < r0 := lt_of_not_ge h
    rw [if_neg h, zero_sub, norm_neg, d13_norm_rieszKernel_two, if_pos hlt]

lemma m2Ktr_norm_le_riesz (r0 : ℝ) (x : Pos) :
    ‖m2Ktr r0 x‖ ≤ ‖rieszKernel 2 x‖ := by
  rw [m2Ktr_norm, d13_norm_rieszKernel_two]
  by_cases h : r0 ≤ ‖x‖
  · rw [if_pos h]
  · rw [if_neg h]
    exact Real.rpow_nonneg (norm_nonneg x) _

lemma m2Ktr_sub_norm_le_riesz (r0 : ℝ) (x : Pos) :
    ‖m2Ktr r0 x - rieszKernel 2 x‖ ≤ ‖rieszKernel 2 x‖ := by
  rw [m2Ktr_sub_norm, d13_norm_rieszKernel_two]
  by_cases h : ‖x‖ < r0
  · rw [if_pos h]
  · rw [if_neg h]
    exact Real.rpow_nonneg (norm_nonneg x) _

lemma m2Ktr_norm_symm (r0 : ℝ) (x y : Pos) :
    ‖m2Ktr r0 (x - y)‖ = ‖m2Ktr r0 (y - x)‖ := by
  rw [m2Ktr_norm, m2Ktr_norm, norm_sub_rev]

lemma measurable_m2Ktr (r0 : ℝ) : Measurable (m2Ktr r0) := by
  unfold m2Ktr
  refine Measurable.ite ?_ (RieszChaos.Proofs.pr_rieszKernel_measurable 2) measurable_const
  exact measurableSet_le measurable_const continuous_norm.measurable

lemma m2Ktr_norm_le_regKernel {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r0 : ℝ} (hr0 : 0 < r0)
    (x : Pos) :
    ‖m2Ktr r0 x‖ ≤ ‖regularisedKernel 2 χ (r0 / 2) x‖ := by
  by_cases h : r0 ≤ ‖x‖
  · rw [m2Ktr_eq_riesz h]
    have h2 : 2 * (r0 / 2) ≤ ‖x‖ := by linarith
    rw [regularisedKernel_eq_rieszKernel_of_two_mul_le hχ (by linarith : 0 < r0 / 2) h2]
  · have hlt : ‖x‖ < r0 := lt_of_not_ge h
    rw [m2Ktr_eq_zero hlt, norm_zero]
    exact norm_nonneg _

/-- The pair kernel with the sharp-truncated force kernel. -/
noncomputable def m2HR (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r0 : ℝ) (s : ℝ) (a : ℝ → Phase → ℝ) (z z' : Phase) : ℝ :=
  fderiv ℝ (m10A a Φ s) z
      ((0 : Pos), m2Ktr r0 (position z - position z') -
        rieszField 2 f s (position z))
    + m10C f Φ s a z'

lemma m2HR_eq_m10H {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {r0 : ℝ} {s : ℝ} {a : ℝ → Phase → ℝ} {z z' : Phase}
    (h : r0 ≤ ‖position z - position z'‖) :
    m2HR f Φ r0 s a z z' = m10H f Φ s a z z' := by
  simp only [m2HR, m10H, m10B, linearisedForceKernel]
  rw [m2Ktr_eq_riesz h]

lemma m2HR_sub_m10H {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {r0 : ℝ} {s : ℝ} {a : ℝ → Phase → ℝ} (z z' : Phase) :
    m2HR f Φ r0 s a z z' - m10H f Φ s a z z' =
      fderiv ℝ (m10A a Φ s) z
        ((0 : Pos), m2Ktr r0 (position z - position z') -
          rieszKernel 2 (position z - position z')) := by
  let L : Phase →L[ℝ] ℝ := fderiv ℝ (m10A a Φ s) z
  let E : Pos := rieszField 2 f s (position z)
  let Kt : Pos := m2Ktr r0 (position z - position z')
  let K : Pos := rieszKernel 2 (position z - position z')
  have h1 : m2HR f Φ r0 s a z z' = L ((0 : Pos), Kt - E) + m10C f Φ s a z' := rfl
  have h2 : m10H f Φ s a z z' = L ((0 : Pos), K - E) + m10C f Φ s a z' := rfl
  rw [h1, h2]
  have hv : ((0 : Pos), Kt - E) = ((0 : Pos), Kt - K) + ((0 : Pos), K - E) := by
    ext <;> simp [Kt, K]
  have hmap : L ((0 : Pos), Kt - E) = L ((0 : Pos), Kt - K) + L ((0 : Pos), K - E) := by
    rw [hv, map_add]
  rw [hmap]
  ring

lemma m2HR_abs_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ (r0 : ℝ) (z z' : Phase),
          |m2HR f Φ r0 s a z z'| ≤
            C * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
  obtain ⟨C1, hC10, hC1⟩ := m10H_abs_bound hbase hframe
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  refine ⟨C1 + M, add_nonneg hC10 hM0, ?_⟩
  intro s hs a A hA r0 z z'
  have hA0 : 0 ≤ A := hA.1
  have hdiff := m2HR_sub_m10H (f := f) (Φ := Φ) (r0 := r0) (s := s) (a := a) z z'
  have hd : |m2HR f Φ r0 s a z z' - m10H f Φ s a z z'| ≤
      M * A * ‖m2Ktr r0 (position z - position z') -
        rieszKernel 2 (position z - position z')‖ := by
    rw [hdiff]
    calc |fderiv ℝ (m10A a Φ s) z
          ((0 : Pos), m2Ktr r0 (position z - position z') -
            rieszKernel 2 (position z - position z'))|
        = ‖fderiv ℝ (m10A a Φ s) z
            ((0 : Pos), m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z'))‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ *
            ‖((0 : Pos), m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z'))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * A) * ‖m2Ktr r0 (position z - position z') -
            rieszKernel 2 (position z - position z')‖ := by
          refine mul_le_mul (hM s hs a A hA z) ?_ (norm_nonneg _)
            (mul_nonneg hM0 hA0)
          simp
  have hH := hC1 s hs a A hA z z'
  have hsuble : ‖m2Ktr r0 (position z - position z') -
      rieszKernel 2 (position z - position z')‖ ≤
      ‖rieszKernel 2 (position z - position z')‖ :=
    m2Ktr_sub_norm_le_riesz r0 _
  have hK0 : 0 ≤ ‖rieszKernel 2 (position z - position z')‖ := norm_nonneg _
  calc |m2HR f Φ r0 s a z z'|
      = |(m2HR f Φ r0 s a z z' - m10H f Φ s a z z') +
          m10H f Φ s a z z'| := by ring_nf
    _ ≤ |m2HR f Φ r0 s a z z' - m10H f Φ s a z z'| +
          |m10H f Φ s a z z'| := abs_add_le _ _
    _ ≤ M * A * ‖m2Ktr r0 (position z - position z') -
          rieszKernel 2 (position z - position z')‖ +
          C1 * A * (1 + ‖rieszKernel 2 (position z - position z')‖) :=
        add_le_add hd hH
    _ ≤ M * A * ‖rieszKernel 2 (position z - position z')‖ +
          C1 * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
        have hMA0 : 0 ≤ M * A := mul_nonneg hM0 hA0
        have : M * A * ‖m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z')‖ ≤
            M * A * ‖rieszKernel 2 (position z - position z')‖ :=
          mul_le_mul_of_nonneg_left hsuble hMA0
        linarith
    _ ≤ (C1 + M) * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
        have hMA : 0 ≤ M * A := mul_nonneg hM0 hA0
        nlinarith [mul_nonneg hMA hK0]

lemma m2HR_sub_m10H_abs_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ (r0 : ℝ) (z z' : Phase),
          |m2HR f Φ r0 s a z z' - m10H f Φ s a z z'| ≤
            C * A * ‖m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z')‖ := by
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  refine ⟨M, hM0, ?_⟩
  intro s hs a A hA r0 z z'
  rw [m2HR_sub_m10H]
  calc |fderiv ℝ (m10A a Φ s) z
        ((0 : Pos), m2Ktr r0 (position z - position z') -
          rieszKernel 2 (position z - position z'))|
      = ‖fderiv ℝ (m10A a Φ s) z
          ((0 : Pos), m2Ktr r0 (position z - position z') -
            rieszKernel 2 (position z - position z'))‖ := by rw [Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ *
          ‖((0 : Pos), m2Ktr r0 (position z - position z') -
            rieszKernel 2 (position z - position z'))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (M * A) * ‖m2Ktr r0 (position z - position z') -
          rieszKernel 2 (position z - position z')‖ := by
        refine mul_le_mul (hM s hs a A hA z) ?_ (norm_nonneg _)
          (mul_nonneg hM0 hA.1)
        simp

lemma m2_forceKernel_joint_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (r0 : ℝ) :
    Measurable (fun p : Phase × Phase =>
      m2Ktr r0 (position p.1 - position p.2) -
        rieszField 2 f s (position p.1)) := by
  have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
    have h1 : Continuous (fun p : Phase × Phase => position p.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun p : Phase × Phase => position p.2) :=
      continuous_fst.comp continuous_snd
    exact (h1.sub h2).measurable
  have hK : Measurable (fun p : Phase × Phase =>
      m2Ktr r0 (position p.1 - position p.2)) :=
    (measurable_m2Ktr r0).comp hpos
  have hE : Measurable (fun p : Phase × Phase =>
      rieszField 2 f s (position p.1)) :=
    (pl_field_continuous hbase hs).measurable.comp measurable_fst
  exact hK.sub hE

lemma m2HR_uncurry_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A) (r0 : ℝ) :
    Measurable (Function.uncurry (m2HR f Φ r0 s a)) := by
  have hmfderiv : Measurable (fun z : Phase => fderiv ℝ (m10A a Φ s) z) :=
    measurable_fderiv ℝ (m10A a Φ s)
  have hmforce := m2_forceKernel_joint_measurable hbase hs r0
  have hpair : Measurable (fun q : Phase × Phase =>
      (fderiv ℝ (m10A a Φ s) q.1,
        m2Ktr r0 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1))) :=
    (hmfderiv.comp measurable_fst).prodMk hmforce
  have hev : Measurable (fun p : (Phase →L[ℝ] ℝ) × Pos => p.1 ((0 : Pos), p.2)) := by fun_prop
  have hB : Measurable (fun q : Phase × Phase =>
      fderiv ℝ (m10A a Φ s) q.1
        ((0 : Pos), m2Ktr r0 (position q.1 - position q.2) -
          rieszField 2 f s (position q.1))) := by
    have h := hev.comp hpair
    simpa [Function.comp_def] using h
  have hC : Measurable (fun q : Phase × Phase => m10C f Φ s a q.2) :=
    (m10C_continuous hbase hframe hs hA).measurable.comp measurable_snd
  exact hB.add hC

lemma m2HR_abs_bound_Ktr {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ (r0 : ℝ) (z z' : Phase),
          |m2HR f Φ r0 s a z z'| ≤
            C * A * (1 + ‖m2Ktr r0 (position z - position z')‖) := by
  obtain ⟨C1, hC10, hC1⟩ := m10C_bound hbase hframe
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨C1 + M * CE + M, by positivity, ?_⟩
  intro s hs a A hA r0 z z'
  have hA0 : 0 ≤ A := hA.1
  have hc := hC1 s hs a A hA z'
  have hd := hM s hs a A hA z
  have hE : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hs (position z)
  have hKt0 : 0 ≤ ‖m2Ktr r0 (position z - position z')‖ := norm_nonneg _
  have hB : |fderiv ℝ (m10A a Φ s) z
        ((0 : Pos), m2Ktr r0 (position z - position z') -
          rieszField 2 f s (position z))| ≤
      M * A * (‖m2Ktr r0 (position z - position z')‖ + CE) := by
    calc |fderiv ℝ (m10A a Φ s) z
          ((0 : Pos), m2Ktr r0 (position z - position z') -
            rieszField 2 f s (position z))|
        = ‖fderiv ℝ (m10A a Φ s) z
            ((0 : Pos), m2Ktr r0 (position z - position z') -
              rieszField 2 f s (position z))‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ *
            ‖((0 : Pos), m2Ktr r0 (position z - position z') -
              rieszField 2 f s (position z))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * A) * (‖m2Ktr r0 (position z - position z')‖ + CE) := by
          refine mul_le_mul hd ?_ (norm_nonneg _) (mul_nonneg hM0 hA0)
          calc ‖((0 : Pos), m2Ktr r0 (position z - position z') -
                rieszField 2 f s (position z))‖
              = ‖m2Ktr r0 (position z - position z') -
                  rieszField 2 f s (position z)‖ := by simp
            _ ≤ ‖m2Ktr r0 (position z - position z')‖ +
                  ‖rieszField 2 f s (position z)‖ := norm_sub_le _ _
            _ ≤ ‖m2Ktr r0 (position z - position z')‖ + CE := by
                linarith
  have htri : |m2HR f Φ r0 s a z z'| ≤
      |fderiv ℝ (m10A a Φ s) z
        ((0 : Pos), m2Ktr r0 (position z - position z') -
          rieszField 2 f s (position z))| + |m10C f Φ s a z'| := by
    unfold m2HR
    exact abs_add_le _ _
  have hMA : 0 ≤ M * A := mul_nonneg hM0 hA0
  have hCEA : 0 ≤ M * CE * A := by positivity
  have hCcalc : (C1 + M * CE + M) * A = C1 * A + M * CE * A + M * A := by ring
  have hbound : |m2HR f Φ r0 s a z z'| ≤
      C1 * A + M * CE * A + M * A +
        M * A * ‖m2Ktr r0 (position z - position z')‖ := by
    refine htri.trans ?_
    refine (add_le_add hB hc).trans ?_
    calc M * A * (‖m2Ktr r0 (position z - position z')‖ + CE) + C1 * A
        = C1 * A + M * CE * A + M * A * ‖m2Ktr r0 (position z - position z')‖ := by ring
      _ ≤ C1 * A + M * CE * A + M * A +
            M * A * ‖m2Ktr r0 (position z - position z')‖ := by
          have : M * A ≤ M * A := le_rfl
          nlinarith [hMA, hKt0]
  calc |m2HR f Φ r0 s a z z'|
      ≤ C1 * A + M * CE * A + M * A +
          M * A * ‖m2Ktr r0 (position z - position z')‖ := hbound
    _ = (C1 + M * CE + M) * A +
          M * A * ‖m2Ktr r0 (position z - position z')‖ := by rw [← hCcalc]
    _ ≤ (C1 + M * CE + M) * A +
          (C1 + M * CE + M) * A * ‖m2Ktr r0 (position z - position z')‖ := by
        have hle : M * A ≤ (C1 + M * CE + M) * A := by
          have hcoef : M ≤ C1 + M * CE + M := by
            have hMCE : 0 ≤ M * CE := mul_nonneg hM0 hCE0
            have hC1 : 0 ≤ C1 := hC10
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hA0
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hKt0)
    _ = (C1 + M * CE + M) * A * (1 + ‖m2Ktr r0 (position z - position z')‖) := by ring

lemma measurable_norm_m2Ktr_sub_rpow32 (r0 : ℝ) (x : Pos) :
    Measurable (fun z : Phase =>
      ‖m2Ktr r0 (x - position z)‖ ^ ((3 : ℝ) / 2)) := by
  have h1 : Measurable (fun z : Phase => m2Ktr r0 (x - position z)) :=
    (measurable_m2Ktr r0).comp (measurable_const.sub measurable_fst)
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).measurable.comp
    (continuous_norm.measurable.comp h1)

lemma measurable_norm_m2Ktr_pair_rpow32 (r0 : ℝ) :
    Measurable (fun p : Phase × Phase =>
      ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)) := by
  have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
    have h1 : Continuous (fun p : Phase × Phase => position p.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun p : Phase × Phase => position p.2) :=
      continuous_fst.comp continuous_snd
    exact (h1.sub h2).measurable
  have h1 : Measurable (fun p : Phase × Phase =>
      m2Ktr r0 (position p.1 - position p.2)) := (measurable_m2Ktr r0).comp hpos
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).measurable.comp
    (continuous_norm.measurable.comp h1)

lemma lintegral_m2Ktr_pow32_oneParticle_le
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        (‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2))
        ∂(oneParticleMeasure q)) ≤
      ENNReal.ofReal (M * (4 * Real.pi * Real.log (2 / r0)) + 1) := by
  have hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1 := by
    rw [lintegral_spatialMarginal_eq_measure_univ hq]
    rw [IsProbabilityMeasure.measure_univ]
  have hRpos : 0 < r0 / 2 := by linarith
  have hR2 : 2 * (r0 / 2) ≤ 1 := by linarith
  have hbound := lintegral_regKernel_p32_oneParticleMeasure_le hq hχ hRpos hR2 hM0 hmarg hmass x0
  have hlogeq : (1 : ℝ) / (r0 / 2) = 2 / r0 := by
    field_simp
  rw [hlogeq] at hbound
  refine le_trans ?_ hbound
  refine lintegral_mono fun z => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_rpow (norm_nonneg _)
    (m2Ktr_norm_le_regKernel hχ hr0 (x0 - position z)) (by norm_num)

lemma integrable_m2Ktr_pow32_oneParticle_le
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    Integrable (fun z : Phase => ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2))
        (oneParticleMeasure q) ∧
      (∫ z : Phase, ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2)
        ∂(oneParticleMeasure q)) ≤ M * (4 * Real.pi * Real.log (2 / r0)) + 1 := by
  have hlog0 : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0]
    linarith
  have hC0 : 0 ≤ M * (4 * Real.pi * Real.log (2 / r0)) + 1 := by positivity
  have hlin := lintegral_m2Ktr_pow32_oneParticle_le hq hχ hr0 hr01 hM0 hmarg x0
  have hmeas : AEStronglyMeasurable
      (fun z : Phase => ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2))
      (oneParticleMeasure q) :=
    (measurable_norm_m2Ktr_sub_rpow32 r0 x0).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[oneParticleMeasure q]
      (fun z : Phase => ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2)) :=
    Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _
  exact integrable_and_integral_le_of_lintegral_ofReal_le
    (μ := oneParticleMeasure q) (f := fun z : Phase =>
      ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2)) hnn hmeas hC0 hlin

lemma m2Ktr_pow32_prod_oneParticle_le
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M) :
    Integrable (fun p : Phase × Phase =>
        ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) ∧
      (∫ p : Phase × Phase,
          ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
        M * (4 * Real.pi * Real.log (2 / r0)) + 1 := by
  let μ := oneParticleMeasure q
  let F : Phase × Phase → ℝ := fun p =>
    ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)
  let B : ℝ := M * (4 * Real.pi * Real.log (2 / r0)) + 1
  have hlog0 : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0]
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hFmeas : Measurable F := measurable_norm_m2Ktr_pair_rpow32 r0
  have hnn : 0 ≤ᵐ[μ.prod μ] F :=
    Eventually.of_forall fun p => Real.rpow_nonneg (norm_nonneg _) _
  have hlin : (∫⁻ p, ENNReal.ofReal (F p) ∂(μ.prod μ)) ≤ ENNReal.ofReal B := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (F p))
      (ENNReal.measurable_ofReal.comp hFmeas).aemeasurable]
    have hrow : ∀ z : Phase,
        (∫⁻ z' : Phase, ENNReal.ofReal (F (z, z')) ∂μ) ≤ ENNReal.ofReal B := by
      intro z
      have h := lintegral_m2Ktr_pow32_oneParticle_le hq hχ hr0 hr01 hM0 hmarg (position z)
      simpa [F, B, μ] using h
    calc (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal (F (z, z')) ∂μ ∂μ)
        ≤ ∫⁻ _z : Phase, ENNReal.ofReal B ∂μ := lintegral_mono hrow
      _ = ENNReal.ofReal B * μ Set.univ := lintegral_const _
      _ = ENNReal.ofReal B := by rw [IsProbabilityMeasure.measure_univ, mul_one]
  have hFasm : AEStronglyMeasurable F (μ.prod μ) := hFmeas.aestronglyMeasurable
  exact integrable_and_integral_le_of_lintegral_ofReal_le (μ := μ.prod μ) (f := F)
    hnn hFasm hB0 hlin

lemma m2HR_rpow_integrable_integral_le
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M) :
    Integrable (fun p : Phase × Phase =>
        |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
      (∫ p : Phase × Phase, |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
        C * A ^ ((3 : ℝ) / 2) *
          (1 + (M * (4 * Real.pi * Real.log (2 / r0)) + 1)) := by
  obtain ⟨CH, hCH0, hCH⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨hKint, hKle⟩ := m2Ktr_pow32_prod_oneParticle_le hq hχ hr0 hr01 hM0 hmarg
  have hA0 : 0 ≤ A := hA.1
  have hlog0 : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0]
    linarith
  have hB0 : 0 ≤ M * (4 * Real.pi * Real.log (2 / r0)) + 1 := by positivity
  have hpoint : ∀ p : Phase × Phase,
      |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2) ≤
        2 * (CH + 1) ^ ((3 : ℝ) / 2) * A ^ ((3 : ℝ) / 2) *
          (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)) := by
    intro p
    have hb := hCH s hs a A hA r0 p.1 p.2
    have hnonneg : 0 ≤ CH * A * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖) := by
      have := norm_nonneg (m2Ktr r0 (position p.1 - position p.2))
      positivity
    have h1 : |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2) ≤
        (CH * A * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (abs_nonneg _) hb (by norm_num)
    have hmult : (CH * A * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖)) ^ ((3 : ℝ) / 2) =
        (CH * A) ^ ((3 : ℝ) / 2) *
          (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖) ^ ((3 : ℝ) / 2) := by
      rw [Real.mul_rpow (mul_nonneg hCH0 hA0) (by positivity)]
    have htwo : (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖) ^ ((3 : ℝ) / 2) ≤
        2 ^ (((3 : ℝ) / 2) - 1) *
          (|(1 : ℝ)| ^ ((3 : ℝ) / 2) +
            |‖m2Ktr r0 (position p.1 - position p.2)‖| ^ ((3 : ℝ) / 2)) := by
      have h := abs_add_rpow_le_two (p := (3 : ℝ) / 2) (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
        (1 : ℝ) ‖m2Ktr r0 (position p.1 - position p.2)‖
      rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 +
        ‖m2Ktr r0 (position p.1 - position p.2)‖)] at h
    have htwo2 : (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖) ^ ((3 : ℝ) / 2) ≤
        2 * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)) := by
      refine htwo.trans ?_
      have h2le : (2 : ℝ) ^ (((3 : ℝ) / 2) - 1) ≤ 2 := by
        have hle : ((3 : ℝ) / 2 - 1) ≤ (1 : ℝ) := by norm_num
        calc (2 : ℝ) ^ (((3 : ℝ) / 2) - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
          _ = 2 := Real.rpow_one 2
      have hrhs : |(1 : ℝ)| ^ ((3 : ℝ) / 2) +
          |‖m2Ktr r0 (position p.1 - position p.2)‖| ^ ((3 : ℝ) / 2) =
          1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2) := by
        rw [abs_one, abs_of_nonneg (norm_nonneg _)]
        simp [Real.one_rpow]
      rw [hrhs] at htwo
      have hnp : 0 ≤ 1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2) := by
        positivity
      nlinarith [htwo, h2le, hnp]
    have hchain : (CH * A) ^ ((3 : ℝ) / 2) ≤
        (CH + 1) ^ ((3 : ℝ) / 2) * A ^ ((3 : ℝ) / 2) := by
      rw [Real.mul_rpow hCH0 hA0]
      have h1le : CH ^ ((3 : ℝ) / 2) ≤ (CH + 1) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hCH0 (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_right h1le (Real.rpow_nonneg hA0 _)
    calc |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2)
        ≤ (CH * A * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖)) ^ ((3 : ℝ) / 2) := h1
      _ = (CH * A) ^ ((3 : ℝ) / 2) *
            (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖) ^ ((3 : ℝ) / 2) := hmult
      _ ≤ ((CH + 1) ^ ((3 : ℝ) / 2) * A ^ ((3 : ℝ) / 2)) *
            (2 * (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2))) := by
          exact mul_le_mul hchain htwo2 (by positivity)
            (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ CH + 1) _)
              (Real.rpow_nonneg hA0 _))
      _ = 2 * (CH + 1) ^ ((3 : ℝ) / 2) * A ^ ((3 : ℝ) / 2) *
            (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)) := by ring
  let C0 : ℝ := 2 * (CH + 1) ^ ((3 : ℝ) / 2)
  have hC00 : 0 ≤ C0 := by positivity
  have hA32 : 0 ≤ A ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hA0 _
  have hKmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
      ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
    (measurable_norm_m2Ktr_pair_rpow32 r0).aestronglyMeasurable
      (μ := (oneParticleMeasure q).prod (oneParticleMeasure q))
  have hmajor_int : Integrable (fun p : Phase × Phase =>
      C0 * A ^ ((3 : ℝ) / 2) *
        (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
    have h1 : Integrable (fun _p : Phase × Phase => (1 : ℝ))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := integrable_const _
    have hsum := h1.add hKint
    exact hsum.const_mul (C0 * A ^ ((3 : ℝ) / 2))
  have hHRmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
      |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
    have hm := (m2HR_uncurry_measurable hbase hframe hs hA r0)
    have h1 : Measurable (fun p : Phase × Phase => |m2HR f Φ r0 s a p.1 p.2|) :=
      continuous_abs.measurable.comp hm
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).measurable.comp h1).aestronglyMeasurable
  have hHRint : Integrable (fun p : Phase × Phase =>
      |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
    Integrable.mono' hmajor_int hHRmeas (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpoint p)
  refine ⟨hHRint, C0, hC00, ?_⟩
  have hmajor_eval : (∫ p : Phase × Phase,
      C0 * A ^ ((3 : ℝ) / 2) *
        (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2))
      ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) =
      C0 * A ^ ((3 : ℝ) / 2) *
        (1 + ∫ p : Phase × Phase,
          ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)
          ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) := by
    have h1 : Integrable (fun _p : Phase × Phase => (1 : ℝ))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := integrable_const _
    rw [integral_const_mul, integral_add h1 hKint]
    simp
  calc (∫ p : Phase × Phase, |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q)))
      ≤ ∫ p : Phase × Phase,
          C0 * A ^ ((3 : ℝ) / 2) *
            (1 + ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2))
          ∂((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
        integral_mono hHRint hmajor_int hpoint
    _ = C0 * A ^ ((3 : ℝ) / 2) *
        (1 + ∫ p : Phase × Phase,
          ‖m2Ktr r0 (position p.1 - position p.2)‖ ^ ((3 : ℝ) / 2)
          ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) := hmajor_eval
    _ ≤ C0 * A ^ ((3 : ℝ) / 2) *
        (1 + (M * (4 * Real.pi * Real.log (2 / r0)) + 1)) := by
        gcongr

lemma m2Ktr_neg (r0 : ℝ) (x : Pos) : m2Ktr r0 (-x) = -m2Ktr r0 x := by
  unfold m2Ktr
  rw [norm_neg]
  by_cases h : r0 ≤ ‖x‖
  · rw [if_pos h, if_pos h, rieszKernel_neg]
  · rw [if_neg h, if_neg h, neg_zero]

lemma m2Ktr_sub_norm_symm (r0 : ℝ) (x : Pos) :
    ‖m2Ktr r0 (-x) - rieszKernel 2 (-x)‖ =
      ‖m2Ktr r0 x - rieszKernel 2 x‖ := by
  rw [m2Ktr_neg, rieszKernel_neg]
  have h : -m2Ktr r0 x - -rieszKernel 2 x = -(m2Ktr r0 x - rieszKernel 2 x) := by abel
  rw [h, norm_neg]

lemma real_le_one_add_rpow_three_half {t : ℝ} (ht : 0 ≤ t) :
    t ≤ 1 + t ^ ((3 : ℝ) / 2) := by
  by_cases h1 : t ≤ 1
  · have hpow : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht _
    linarith
  · have hge : 1 ≤ t := le_of_not_ge h1
    have hle : t ^ (1 : ℝ) ≤ t ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    rw [Real.rpow_one] at hle
    have hpow : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht _
    linarith

lemma integral_m2Ktr_sub_le_oneParticle_le
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {r0 M : ℝ} (hr0 : 0 < r0) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    Integrable (fun z : Phase =>
        ‖m2Ktr r0 (x0 - position z) - rieszKernel 2 (x0 - position z)‖)
        (oneParticleMeasure q) ∧
      (∫ z : Phase,
        ‖m2Ktr r0 (x0 - position z) - rieszKernel 2 (x0 - position z)‖
        ∂(oneParticleMeasure q)) ≤ 4 * Real.pi * M * r0 := by
  let μ := oneParticleMeasure q
  let g : Phase → ℝ := fun z =>
    ‖m2Ktr r0 (x0 - position z) - rieszKernel 2 (x0 - position z)‖
  let F : Pos → ℝ := fun h => if ‖h‖ < r0 then ‖h‖ ^ (-(2 : ℝ)) else 0
  have hgeq : ∀ z : Phase, g z = F (x0 - position z) := by
    intro z
    dsimp [g, F]
    rw [m2Ktr_sub_norm]
  have hgm : Measurable g := by
    have hsub : Measurable (fun z : Phase => x0 - position z) :=
      measurable_const.sub measurable_fst
    have h1 : Measurable (fun z : Phase => m2Ktr r0 (x0 - position z)) :=
      (measurable_m2Ktr r0).comp hsub
    have h2 : Measurable (fun z : Phase => rieszKernel 2 (x0 - position z)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hsub
    exact continuous_norm.measurable.comp (h1.sub h2)
  let G : Pos → ENNReal := fun x => ENNReal.ofReal (F (x0 - x))
  have hFmeas : Measurable F := by
    have hnorm : Measurable (fun h : Pos => ‖h‖) := continuous_norm.measurable
    have hpow : Measurable (fun h : Pos => ‖h‖ ^ (-(2 : ℝ))) := hnorm.pow_const _
    exact Measurable.ite (measurableSet_lt hnorm measurable_const) hpow measurable_const
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp (hFmeas.comp (measurable_const.sub measurable_id))
  have hlin1 : (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ) =
      ∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ)
        = ∫⁻ z : Phase, G (position z) ∂oneParticleMeasure q := by
            refine lintegral_congr fun z => ?_
            simp [G, μ, hgeq z]
      _ = ∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) :=
            lintegral_position_oneParticleMeasure hq hG
  have hlin2 : (∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))))
      ≤ (∫⁻ x : Pos, G x) * ENNReal.ofReal M := by
    calc (∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))))
        ≤ ∫⁻ x : Pos, G x * ENNReal.ofReal M := by
          refine lintegral_mono fun x => ?_
          gcongr
          exact hmarg x
      _ = (∫⁻ x : Pos, G x) * ENNReal.ofReal M := lintegral_mul_const _ hG
  have hF_eq : F = Set.indicator (Metric.ball (0 : Pos) r0)
      (fun h : Pos => ‖h‖ ^ (-(2 : ℝ))) := by
    funext h
    by_cases hh : ‖h‖ < r0
    · have hmem : h ∈ Metric.ball (0 : Pos) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hh
      simp [F, hh, Set.indicator_of_mem hmem]
    · have hmem : h ∉ Metric.ball (0 : Pos) r0 := by
        simp [Metric.mem_ball, dist_zero_right, hh]
      simp [F, hh, Set.indicator_of_notMem hmem]
  have hFint : Integrable F (volume : Measure Pos) := by
    rw [hF_eq]
    exact (integrable_indicator_iff measurableSet_ball).mpr
      (CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (by norm_num : (2 : ℝ) < 3) hr0)
  have hFval : (∫ h : Pos, F h ∂(volume : Measure Pos)) = 4 * Real.pi * r0 := by
    rw [hF_eq, integral_indicator measurableSet_ball]
    have hball := CoulombCutoff.integral_rpow_norm_ball (s := 2) (r := r0)
      (by norm_num : (2 : ℝ) < 3) hr0
    rw [hball]
    norm_num
  have hGint : (∫⁻ x : Pos, G x) = ENNReal.ofReal (4 * Real.pi * r0) := by
    calc (∫⁻ x : Pos, G x)
        = ∫⁻ x : Pos, ENNReal.ofReal (F (x0 - x)) := rfl
      _ = ∫⁻ x : Pos, ENNReal.ofReal (F x) :=
            lintegral_sub_left_eq_self (fun h : Pos => ENNReal.ofReal (F h)) x0
      _ = ENNReal.ofReal (∫ h : Pos, F h ∂(volume : Measure Pos)) := by
            exact (ofReal_integral_eq_lintegral_ofReal hFint
              (Eventually.of_forall fun h => by
                dsimp [F]
                split_ifs
                · positivity
                · exact le_rfl)).symm
      _ = ENNReal.ofReal (4 * Real.pi * r0) := by rw [hFval]
  have hC0 : 0 ≤ 4 * Real.pi * M * r0 := by positivity
  have hlin : (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ)
      ≤ ENNReal.ofReal (4 * Real.pi * M * r0) := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ)
        = ∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) := hlin1
      _ ≤ (∫⁻ x : Pos, G x) * ENNReal.ofReal M := hlin2
      _ = ENNReal.ofReal (4 * Real.pi * r0) * ENNReal.ofReal M := by rw [hGint]
      _ = ENNReal.ofReal (4 * Real.pi * r0 * M) := by
            rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi * r0)]
      _ = ENNReal.ofReal (4 * Real.pi * M * r0) := by ring_nf
  have hnn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun z => norm_nonneg _
  have hmeas : AEStronglyMeasurable g μ := hgm.aestronglyMeasurable
  exact integrable_and_integral_le_of_lintegral_ofReal_le (μ := μ) (f := g)
    hnn hmeas hC0 hlin

lemma integral_m2Ktr_norm_oneParticle_le
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    Integrable (fun z : Phase => ‖m2Ktr r0 (x0 - position z)‖)
        (oneParticleMeasure q) ∧
      (∫ z : Phase, ‖m2Ktr r0 (x0 - position z)‖
        ∂(oneParticleMeasure q)) ≤ 2 + M * (4 * Real.pi * Real.log (2 / r0)) := by
  let μ := oneParticleMeasure q
  let f : Phase → ℝ := fun z => ‖m2Ktr r0 (x0 - position z)‖
  let f32 : Phase → ℝ := fun z =>
    ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2)
  obtain ⟨h32int, h32le⟩ :=
    integrable_m2Ktr_pow32_oneParticle_le hq hχ hr0 hr01 hM0 hmarg x0
  have hfm : Measurable f := by
    have hsub : Measurable (fun z : Phase => x0 - position z) :=
      measurable_const.sub measurable_fst
    exact continuous_norm.measurable.comp ((measurable_m2Ktr r0).comp hsub)
  have hpoint : ∀ z : Phase, f z ≤ 1 + f32 z := by
    intro z
    exact real_le_one_add_rpow_three_half (norm_nonneg _)
  have hmajor_int : Integrable (fun z : Phase => 1 + f32 z) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).add h32int
  have hfint : Integrable f μ :=
    Integrable.mono' hmajor_int hfm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpoint z)
  refine ⟨hfint, ?_⟩
  have h1 : (∫ z : Phase, f z ∂μ) ≤ ∫ z : Phase, (1 + f32 z) ∂μ :=
    integral_mono hfint hmajor_int hpoint
  have h2 : (∫ z : Phase, (1 + f32 z) ∂μ) =
      1 + ∫ z : Phase, f32 z ∂μ := by
    rw [integral_add (integrable_const (μ := μ) (1 : ℝ)) h32int]
    simp [f32]
  calc (∫ z : Phase, ‖m2Ktr r0 (x0 - position z)‖ ∂μ)
      = ∫ z : Phase, f z ∂μ := rfl
    _ ≤ ∫ z : Phase, (1 + f32 z) ∂μ := h1
    _ = 1 + ∫ z : Phase, f32 z ∂μ := h2
    _ = 1 + ∫ z : Phase, ‖m2Ktr r0 (x0 - position z)‖ ^ ((3 : ℝ) / 2) ∂μ := rfl
    _ ≤ 1 + (M * (4 * Real.pi * Real.log (2 / r0)) + 1) := by
        have := h32le
        linarith
    _ = 2 + M * (4 * Real.pi * Real.log (2 / r0)) := by ring

lemma lintegral_velocity_fs_le {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Cρ : ℝ}
    (hρb : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ)
    (x : Pos) :
    (∫⁻ v : Pos, ENNReal.ofReal (f s (x, v))) ≤ ENNReal.ofReal Cρ := by
  have hint : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
    hbase.classical.spatialDensity_integrable s hs x
  have hnn : ∀ v : Pos, 0 ≤ f s (x, v) := fun v => (hbase.positive s hs (x, v)).le
  have h := (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
  rw [h]
  exact ENNReal.ofReal_le_ofReal (hρb x).2

lemma lintegral_velocity_W_le {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) (x : Pos) :
    (∫⁻ v : Pos, ENNReal.ofReal (W (x, v))) ≤ ENNReal.ofReal M := by
  have hnn : ∀ v : Pos, 0 ≤ W (x, v) := fun v => hW.nonneg (x, v)
  have h := (ofReal_integral_eq_lintegral_ofReal (hW.slice_integrable x)
    (Eventually.of_forall hnn)).symm
  rw [h]
  exact ENNReal.ofReal_le_ofReal (hW.spatialMarginal_le x)

lemma lintegral_velocity_reference_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {N : ℕ} (hN : 2 ≤ N) {ref : PathLossReference} {W : Phase → ℝ} {M : ℝ}
    (hW : ref = .mixture → IsReferenceMixtureDensity W M)
    {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ)
    (hM0 : 0 ≤ M) (x : Pos) :
    (∫⁻ v : Pos, ENNReal.ofReal
        (referenceOneParticleDensity f W N ref s (x, v))) ≤
      ENNReal.ofReal (Cρ + M) := by
  cases ref with
  | gaussian =>
      have h := lintegral_velocity_fs_le hbase hs hρb x
      exact le_trans h (ENNReal.ofReal_le_ofReal (by linarith))
  | mixture =>
      have hWm : IsReferenceMixtureDensity W M := hW rfl
      let cf : ℝ := 1 - (N : ℝ)⁻¹
      let cw : ℝ := (N : ℝ)⁻¹
      have hcf0 : 0 ≤ cf := one_sub_inv_natCast_nonneg N
      have hcw0 : 0 ≤ cw := inv_natCast_nonneg N
      have hf := lintegral_velocity_fs_le hbase hs hρb x
      have hw := lintegral_velocity_W_le hWm x
      have hfmeas : Measurable (fun v : Pos => ENNReal.ofReal (f s (x, v))) :=
        ENNReal.measurable_ofReal.comp
          ((hbase.contDiff_two s hs).continuous.measurable.comp
            (measurable_const.prodMk measurable_id))
      have hwmeas : Measurable (fun v : Pos => ENNReal.ofReal (W (x, v))) :=
        ENNReal.measurable_ofReal.comp
          (hWm.continuous.measurable.comp (measurable_const.prodMk measurable_id))
      have hdecomp :
          (fun v : Pos => ENNReal.ofReal
            (referenceOneParticleDensity f W N .mixture s (x, v))) =
          fun v : Pos => ENNReal.ofReal cf * ENNReal.ofReal (f s (x, v)) +
            ENNReal.ofReal cw * ENNReal.ofReal (W (x, v)) := by
        funext v
        rw [referenceOneParticleDensity_mixture]
        have h1 : 0 ≤ cf * f s (x, v) := mul_nonneg hcf0 (hbase.positive s hs (x, v)).le
        have h2 : 0 ≤ cw * W (x, v) := mul_nonneg hcw0 (hWm.nonneg (x, v))
        rw [show 1 - (N : ℝ)⁻¹ = cf from rfl, show (N : ℝ)⁻¹ = cw from rfl]
        rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul hcf0, ENNReal.ofReal_mul hcw0]
      rw [hdecomp]
      have hadd : (∫⁻ v : Pos, ENNReal.ofReal cf * ENNReal.ofReal (f s (x, v)) +
            ENNReal.ofReal cw * ENNReal.ofReal (W (x, v))) =
          (∫⁻ v : Pos, ENNReal.ofReal cf * ENNReal.ofReal (f s (x, v))) +
            (∫⁻ v : Pos, ENNReal.ofReal cw * ENNReal.ofReal (W (x, v))) := by
        rw [lintegral_add_left (f := fun v : Pos => ENNReal.ofReal cf * ENNReal.ofReal (f s (x, v)))
          (measurable_const.mul hfmeas)]
      rw [hadd, lintegral_const_mul _ hfmeas, lintegral_const_mul _ hwmeas]
      have hstep : ENNReal.ofReal cf * (∫⁻ v : Pos, ENNReal.ofReal (f s (x, v))) +
          ENNReal.ofReal cw * (∫⁻ v : Pos, ENNReal.ofReal (W (x, v))) ≤
          ENNReal.ofReal cf * ENNReal.ofReal Cρ + ENNReal.ofReal cw * ENNReal.ofReal M := by
        gcongr
      refine hstep.trans ?_
      have hmul1 : ENNReal.ofReal cf * ENNReal.ofReal Cρ = ENNReal.ofReal (cf * Cρ) :=
        (ENNReal.ofReal_mul hcf0).symm
      have hmul2 : ENNReal.ofReal cw * ENNReal.ofReal M = ENNReal.ofReal (cw * M) :=
        (ENNReal.ofReal_mul hcw0).symm
      rw [hmul1, hmul2, ← ENNReal.ofReal_add (mul_nonneg hcf0 hCρ0) (mul_nonneg hcw0 hM0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcf1 : cf ≤ 1 := by
        dsimp [cf]
        have : 0 ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
        linarith
      have hcw1 : cw ≤ 1 := by
        dsimp [cw]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))
      nlinarith [mul_le_mul_of_nonneg_right hcf1 hCρ0,
        mul_le_mul_of_nonneg_right hcw1 hM0]

lemma oneParticleMeasure_add_smul {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hfn : ∀ z : Phase, 0 ≤ f z) (hgn : ∀ z : Phase, 0 ≤ g z) :
    oneParticleMeasure (fun z : Phase => c * f z + d * g z) =
      ENNReal.ofReal c • oneParticleMeasure f + ENNReal.ofReal d • oneParticleMeasure g := by
  unfold oneParticleMeasure
  have hdens : (fun z : Phase => ENNReal.ofReal (c * f z + d * g z)) =
      fun z : Phase => ENNReal.ofReal c * ENNReal.ofReal (f z) +
        ENNReal.ofReal d * ENNReal.ofReal (g z) := by
    funext z
    rw [ENNReal.ofReal_add (mul_nonneg hc (hfn z)) (mul_nonneg hd (hgn z)),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hd]
  rw [hdens]
  have hAm : Measurable (fun z : Phase => ENNReal.ofReal c * ENNReal.ofReal (f z)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hf)
  have hBm : Measurable (fun z : Phase => ENNReal.ofReal d * ENNReal.ofReal (g z)) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hg)
  have hsumfun : (fun z : Phase => ENNReal.ofReal c * ENNReal.ofReal (f z) +
      ENNReal.ofReal d * ENNReal.ofReal (g z)) =
      (fun z : Phase => ENNReal.ofReal c * ENNReal.ofReal (f z)) +
        (fun z : Phase => ENNReal.ofReal d * ENNReal.ofReal (g z)) := rfl
  rw [hsumfun, withDensity_add_left hAm]
  congr 1
  · have h := withDensity_smul (μ := (volume : Measure Phase)) (ENNReal.ofReal c)
      (f := fun z : Phase => ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf)
    rw [show (fun z : Phase => ENNReal.ofReal c * ENNReal.ofReal (f z)) =
      fun z => ENNReal.ofReal c • (fun z : Phase => ENNReal.ofReal (f z)) z by
        funext z; rw [smul_eq_mul]]
    exact h
  · have h := withDensity_smul (μ := (volume : Measure Phase)) (ENNReal.ofReal d)
      (f := fun z : Phase => ENNReal.ofReal (g z)) (ENNReal.measurable_ofReal.comp hg)
    rw [show (fun z : Phase => ENNReal.ofReal d * ENNReal.ofReal (g z)) =
      fun z => ENNReal.ofReal d • (fun z : Phase => ENNReal.ofReal (g z)) z by
        funext z; rw [smul_eq_mul]]
    exact h

lemma m2HR_integrable_second
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (z : Phase) :
    Integrable (fun z' : Phase => m2HR f Φ r0 s a z z') (oneParticleMeasure q) := by
  obtain ⟨CH, hCH0, hCHb⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨hKint, -⟩ := integral_m2Ktr_norm_oneParticle_le hq hχ hr0 hr01 hM0 hmarg (position z)
  let g : Phase → ℝ := fun z' => ‖m2Ktr r0 (position z - position z')‖
  have hKint' : Integrable g (oneParticleMeasure q) := hKint
  have hmajor : Integrable (fun z' : Phase => CH * A * (1 + g z')) (oneParticleMeasure q) :=
    ((integrable_const (μ := oneParticleMeasure q) (1 : ℝ)).add hKint').const_mul (CH * A)
  have hmeasSec : AEStronglyMeasurable (fun z' : Phase => m2HR f Φ r0 s a z z')
      (oneParticleMeasure q) := by
    have hjoint := m2HR_uncurry_measurable hbase hframe hs hA r0
    have hcomp : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk measurable_id
    exact (hjoint.comp hcomp).aestronglyMeasurable
  refine Integrable.mono' hmajor hmeasSec (Eventually.of_forall fun z' => ?_)
  rw [Real.norm_eq_abs]
  exact hCHb s hs a A hA r0 z z'

lemma m2HR_integrable_first
    {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (z' : Phase) :
    Integrable (fun z : Phase => m2HR f Φ r0 s a z z') (oneParticleMeasure q) := by
  obtain ⟨CH, hCH0, hCHb⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨hKint, -⟩ := integral_m2Ktr_norm_oneParticle_le hq hχ hr0 hr01 hM0 hmarg (position z')
  let g : Phase → ℝ := fun z => ‖m2Ktr r0 (position z - position z')‖
  have hKint' : Integrable g (oneParticleMeasure q) := by
    refine hKint.congr (Eventually.of_forall fun z => ?_)
    exact (m2Ktr_norm_symm r0 (position z) (position z')).symm
  have hmajor : Integrable (fun z : Phase => CH * A * (1 + g z)) (oneParticleMeasure q) :=
    ((integrable_const (μ := oneParticleMeasure q) (1 : ℝ)).add hKint').const_mul (CH * A)
  have hmeasSec : AEStronglyMeasurable (fun z : Phase => m2HR f Φ r0 s a z z')
      (oneParticleMeasure q) := by
    have hjoint := m2HR_uncurry_measurable hbase hframe hs hA r0
    have hcomp : Measurable (fun z : Phase => (z, z')) :=
      measurable_id.prodMk measurable_const
    exact (hjoint.comp hcomp).aestronglyMeasurable
  refine Integrable.mono' hmajor hmeasSec (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact hCHb s hs a A hA r0 z z'

end

end RieszChaos.ProofsB
