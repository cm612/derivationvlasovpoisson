module

public import RieszChaos.ProofsB.FlatPullbackAux
public import RieszChaos.ProofsB.FlatRepSub
public import RieszChaos.ProofsB.FlatBasic
public import RieszChaos.ProofsB.WeightedSchur
public import RieszChaos.Setting.Linearised

/-!
# Pulled-back linearised operator for a flat profile

Using the rich flat Vlasov frame `FlatVlasovFrameData` and the weighted
Schur test `RieszChaos.FlatM4.ws_exists_operator`, we construct a bounded
operator on `L²(f_0 dz)` representing `pulledBackKernel α f Φ t` for each
`t ∈ [0,T+1]`.

The weight is `w(z) = f_0(z)^{-1/4}` (set to `1` on the `μ_0`-null zero set
of `f_0`).  The weighted row and column bounds follow from the propagated
flatness bound `‖ψ_t(w)‖ ≤ C f_t(w)^{-1/4}` and the uniform force bounds
against `f_t^{1/2}` proved in `FlatPullbackAux.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs RieszChaos.FlatM4

/-! ## Measurability of the kernels -/

/-- Joint measurability of the physical linearised force kernel. -/
theorem m2_flat_forceKernel_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (linearisedForceKernel α f t)) := by
  have hp1 : Measurable (fun p : Phase × Phase => position p.1) :=
    measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => position p.2) :=
    measurable_fst.comp measurable_snd
  have hK : Measurable (fun p : Phase × Phase =>
      rieszKernel α (position p.1 - position p.2)) :=
    (pr_rieszKernel_measurable α).comp (hp1.sub hp2)
  have hE : Measurable (fun p : Phase × Phase =>
      rieszField α f t (position p.1)) :=
    (m2_flat_rieszField_measurable hf ht).comp hp1
  exact hK.sub hE

/-- Joint measurability of the physical linearised kernel. -/
theorem m2_flat_linearisedKernel_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (linearisedKernel α f t)) := by
  have hψ : Measurable (fun z : Phase => velocityScore f t z) :=
    m2_flat_score_measurable hf ht
  have hF := m2_flat_forceKernel_measurable hf ht
  exact Measurable.inner (hψ.comp measurable_fst) hF

/-- Joint measurability of the pulled-back linearised kernel. -/
theorem m2_flat_pulledBackKernel_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (pulledBackKernel α f Φ t)) := by
  have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
  exact pr_uncurry_comp_measurable (m2_flat_linearisedKernel_measurable hf ht) hΦ

/-! ## The flat weight -/

/-- Weight `w(z) = f_0(z)^{-1/4}` on the support of `f_0`, extended by `1`
outside the support (a `μ_0`-null set). -/
noncomputable def m2_flatWeight (f : ℝ → Phase → ℝ) (z : Phase) : ℝ :=
  if f 0 z = 0 then 1 else (f 0 z) ^ (-(1 / 4 : ℝ))

theorem m2_flatWeight_pos {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (z : Phase) : 0 < m2_flatWeight f z := by
  unfold m2_flatWeight
  by_cases hz : f 0 z = 0
  · simp [hz]
  · rw [if_neg hz]
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
    have hpos : 0 < f 0 z := lt_of_le_of_ne (hf.nonnegative 0 h0 z) (Ne.symm hz)
    exact Real.rpow_pos_of_pos hpos _

theorem m2_flatWeight_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    Measurable (m2_flatWeight f) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hcont : Continuous (f 0) := m2_flat_density_continuous hf h0
  have hset : MeasurableSet {z : Phase | f 0 z = 0} :=
    hcont.measurable (measurableSet_singleton (0 : ℝ))
  have hrpow : Measurable (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) :=
    measurable_of_continuousOn_compl_singleton 0 fun x hx =>
      (Real.differentiableAt_rpow_const_of_ne (-(1 / 4 : ℝ)) hx).continuousAt.continuousWithinAt
  unfold m2_flatWeight
  exact Measurable.ite hset measurable_const (hrpow.comp hcont.measurable)

/-- Product of `ofReal g` with the `-(1/4)` weight equals `ofReal (g^{3/4})`. -/
theorem m2_flat_ofReal_weight_mul {g : ℝ} (hg : 0 ≤ g) :
    ENNReal.ofReal g * ENNReal.ofReal (if g = 0 then 1 else g ^ (-(1 / 4 : ℝ))) =
      ENNReal.ofReal (g ^ (3 / 4 : ℝ)) := by
  by_cases hz : g = 0
  · subst hz
    simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  · have hpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hz)
    rw [if_neg hz, ← ENNReal.ofReal_mul hg]
    congr 1
    have h := Real.rpow_add hpos (1 : ℝ) (-(1 / 4 : ℝ))
    rw [show (1 : ℝ) + -(1 / 4) = 3 / 4 by norm_num, Real.rpow_one] at h
    exact h.symm

/-- On the support of `f_0`, `m2_flatWeight` is `f_0^{-1/4}`. -/
theorem m2_flatWeight_of_ne_zero {f : ℝ → Phase → ℝ} {z : Phase} (hz : f 0 z ≠ 0) :
    m2_flatWeight f z = (f 0 z) ^ (-(1 / 4 : ℝ)) := by
  unfold m2_flatWeight
  rw [if_neg hz]

/-- `μ_0`-almost every phase point has `f_0 > 0`. -/
theorem m2_flat_ae_pos_f_zero {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    ∀ᵐ z ∂(vlasovMeasure f 0), 0 < f 0 z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  rw [show vlasovMeasure f 0 =
      volume.withDensity (fun z : Phase => ENNReal.ofReal (f 0 z)) from rfl]
  rw [ae_withDensity_iff (m2_flat_density_measurable hf h0)]
  filter_upwards with z hz
  exact ENNReal.ofReal_ne_zero_iff.mp hz

/-! ## The density is constant along the backward characteristic -/

/-- `Φ_{t,0}` is a left inverse of `Φ_{0,t}`. -/
theorem m2_flat_forward_backward {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Φ t 0 (Φ 0 t z) = z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hchar := hframe.characteristics
  rw [hchar.composition t ht 0 h0 t ht z, hchar.identity t ht z]

/-- `Φ_{0,t}` is a left inverse of `Φ_{t,0}`. -/
theorem m2_flat_backward_forward {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Φ 0 t (Φ t 0 z) = z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hchar := hframe.characteristics
  rw [hchar.composition 0 h0 t ht 0 h0 z, hchar.identity 0 h0 z]

/-! ## Weighted Schur row and column bounds -/

/-- Weighted row bound for the pulled-back kernel with weight
`w = f_0^{-1/4}`. -/
theorem m2_flat_pulledBack_row_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ z : Phase, 0 < f 0 z →
      ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (m2_flatWeight f z') ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal Cr * ENNReal.ofReal (m2_flatWeight f z) := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := flat_score_bound hf hα D
  obtain ⟨Mf, hMf0, hMf⟩ := m2_flat_value_bound hf
  obtain ⟨Cforce, hCforce0, hCforce⟩ := m2_flat_force_half_bound hf hα
  let Mp : ℝ := Mf + 1
  have hMp0 : 0 < Mp := by dsimp [Mp]; linarith
  have hMp_nonneg : 0 ≤ Mp := hMp0.le
  let Cr : ℝ := Cψ * Mp ^ (1 / 4 : ℝ) * Cforce
  have hCr0 : 0 ≤ Cr :=
    mul_nonneg (mul_nonneg hCψ0 (Real.rpow_nonneg hMp_nonneg _)) hCforce0
  refine ⟨Cr, hCr0, fun z hz => ?_⟩
  let w0 : Phase := D.Φ t 0 z
  have hback := D.frame.pushes_measure_backward t ht
  have hGmeas : Measurable (fun z' : Phase =>
      ‖pulledBackKernel α f D.Φ t z z'‖ₑ * ENNReal.ofReal (m2_flatWeight f z')) :=
    ((m2_flat_pulledBackKernel_measurable hf D.frame ht).comp
      (measurable_const.prodMk measurable_id)).eNorm.mul (m2_flatWeight_measurable hf).ennreal_ofReal
  have hGpush : Measurable (fun w : Phase =>
      ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w))) :=
    hGmeas.comp (hback.measurable)
  have hstep1 : ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
        ENNReal.ofReal (m2_flatWeight f z') ∂(vlasovMeasure f 0) =
      ∫⁻ w : Phase, ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w)) ∂(vlasovMeasure f t) :=
    (hback.lintegral_comp hGmeas).symm
  have hpoint : ∀ w : Phase,
      ENNReal.ofReal (f t w) *
        (‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w)‖ₑ *
          ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w))) =
      ‖linearisedKernel α f t w0 w‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
    intro w
    have hinv : D.Φ t 0 (D.Φ 0 t w) = w :=
      m2_flat_forward_backward hf D.frame ht w
    have hKval : pulledBackKernel α f D.Φ t z (D.Φ 0 t w) =
        linearisedKernel α f t w0 w := by
      unfold pulledBackKernel
      rw [hinv]
    have hw_eq : m2_flatWeight f (D.Φ 0 t w) =
        if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ)) := by
      unfold m2_flatWeight
      rw [D.density_backward t ht w]
    rw [hKval, hw_eq]
    calc ENNReal.ofReal (f t w) *
          (‖linearisedKernel α f t w0 w‖ₑ *
            ENNReal.ofReal (if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ))))
        = ‖linearisedKernel α f t w0 w‖ₑ *
            (ENNReal.ofReal (f t w) *
              ENNReal.ofReal (if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ)))) := by
            ac_rfl
      _ = ‖linearisedKernel α f t w0 w‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
            rw [m2_flat_ofReal_weight_mul (hf.nonnegative t ht w)]
  have hdens_meas : Measurable (fun w : Phase => ENNReal.ofReal (f t w)) :=
    m2_flat_density_measurable hf ht
  have hprod_meas : Measurable (fun w : Phase =>
      ENNReal.ofReal (f t w) *
        (‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w)‖ₑ *
          ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w)))) :=
    hdens_meas.mul hGpush
  have hstep2 : ∫⁻ w : Phase, ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w)) ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ‖linearisedKernel α f t w0 w‖ₑ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) := by
    rw [show vlasovMeasure f t =
        volume.withDensity (fun z : Phase => ENNReal.ofReal (f t z)) from rfl]
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hGpush]
    exact lintegral_congr fun w => hpoint w
  rw [hstep1, hstep2]
  -- bound the linearised kernel by `‖ψ_t(w0)‖ · ‖force‖`
  have hlin : ∀ w : Phase,
      ‖linearisedKernel α f t w0 w‖ₑ ≤
        ENNReal.ofReal ‖velocityScore f t w0‖ *
          ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ := by
    intro w
    unfold linearisedKernel
    calc ‖⟪velocityScore f t w0, linearisedForceKernel α f t w0 w⟫_ℝ‖ₑ
        = ENNReal.ofReal ‖⟪velocityScore f t w0, linearisedForceKernel α f t w0 w⟫_ℝ‖ := by
            rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (‖velocityScore f t w0‖ *
            ‖linearisedForceKernel α f t w0 w‖) := by
            exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = ENNReal.ofReal ‖velocityScore f t w0‖ *
            ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ :=
            ENNReal.ofReal_mul (norm_nonneg _)
  have hpow : ∀ w : Phase, (f t w) ^ (3 / 4 : ℝ) ≤
      Mp ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
    intro w
    have hle : f t w ≤ Mp := by
      have h1 : ‖f t w‖ ≤ Mf := hMf t ht w
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonnegative t ht w)] at h1
      dsimp [Mp]; linarith
    by_cases hzw : f t w = 0
    · rw [hzw]
      have h0r : (0 : ℝ) ^ (3 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      have h1r : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      rw [h0r, h1r, mul_zero]
    · have hpos : 0 < f t w := lt_of_le_of_ne (hf.nonnegative t ht w) (Ne.symm hzw)
      have hsplit : (f t w) ^ (3 / 4 : ℝ) =
          (f t w) ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hpos]
        norm_num
      rw [hsplit]
      have h14 : (f t w) ^ (1 / 4 : ℝ) ≤ Mp ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (hf.nonnegative t ht w) hle (by norm_num)
      exact mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg (hf.nonnegative t ht w) _)
  have hFmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖) :=
    (((m2_flat_forceKernel_measurable hf ht).comp
      (measurable_const.prodMk measurable_id)).norm).ennreal_ofReal
  have hsqrtmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) :=
    (((m2_flat_density_continuous hf ht).rpow_const
      (fun _ => Or.inr (by norm_num))).measurable).ennreal_ofReal
  have hweighted : ∫⁻ w : Phase, ‖linearisedKernel α f t w0 w‖ₑ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal ‖velocityScore f t w0‖ *
        (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) * ENNReal.ofReal Cforce) := by
    have h1 : ∫⁻ w : Phase, ‖linearisedKernel α f t w0 w‖ₑ *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) ≤
        ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w0‖ *
          (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
            (ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))) ∂(volume : Measure Phase) := by
      refine lintegral_mono fun w => ?_
      have h2 : ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ≤
          ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hMp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpow w)
      calc ‖linearisedKernel α f t w0 w‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ))
          ≤ (ENNReal.ofReal ‖velocityScore f t w0‖ *
                ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖) *
              (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
                ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) :=
            mul_le_mul (hlin w) h2 zero_le zero_le
        _ = ENNReal.ofReal ‖velocityScore f t w0‖ *
              (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
                (ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
                  ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))) := by
            ac_rfl
    have hF0meas : Measurable (fun w : Phase =>
        ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := hFmeas.mul hsqrtmeas
    calc ∫⁻ w : Phase, ‖linearisedKernel α f t w0 w‖ₑ *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w0‖ *
            (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
              (ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
                ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)))) ∂(volume : Measure Phase) := h1
      _ = ENNReal.ofReal ‖velocityScore f t w0‖ *
            (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
              ∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
                ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) := by
          rw [lintegral_const_mul' (ENNReal.ofReal ‖velocityScore f t w0‖) _
            ENNReal.ofReal_ne_top]
          congr 1
          rw [lintegral_const_mul' (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)))
            (fun w : Phase => ENNReal.ofReal ‖linearisedForceKernel α f t w0 w‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ‖velocityScore f t w0‖ *
            (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) * ENNReal.ofReal Cforce) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          exact mul_le_mul_of_nonneg_left (hCforce t ht w0) zero_le
  have hscore_z : ENNReal.ofReal ‖velocityScore f t w0‖ ≤
      ENNReal.ofReal Cψ * ENNReal.ofReal (m2_flatWeight f z) := by
    have hden : f t w0 = f 0 z := D.density_forward t ht z
    have hbound : ‖velocityScore f t w0‖ ≤ Cψ * (f 0 z) ^ (-(1 / 4 : ℝ)) := by
      have h := hCψ t ht w0
      rwa [hden] at h
    rw [m2_flatWeight_of_ne_zero (ne_of_gt hz)]
    calc ENNReal.ofReal ‖velocityScore f t w0‖
        ≤ ENNReal.ofReal (Cψ * (f 0 z) ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal Cψ * ENNReal.ofReal ((f 0 z) ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_mul hCψ0
  calc ∫⁻ w : Phase, ‖linearisedKernel α f t w0 w‖ₑ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase)
      ≤ ENNReal.ofReal ‖velocityScore f t w0‖ *
          (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) * ENNReal.ofReal Cforce) := hweighted
    _ ≤ (ENNReal.ofReal Cψ * ENNReal.ofReal (m2_flatWeight f z)) *
          (ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) * ENNReal.ofReal Cforce) := by
        exact mul_le_mul_of_nonneg_right hscore_z zero_le
    _ = ENNReal.ofReal Cr * ENNReal.ofReal (m2_flatWeight f z) := by
        dsimp only [Cr]
        have hCr_eq : ENNReal.ofReal (Cψ * Mp ^ (1 / 4 : ℝ) * Cforce) =
            ENNReal.ofReal Cψ * ENNReal.ofReal (Mp ^ (1 / 4 : ℝ)) *
              ENNReal.ofReal Cforce := by
          rw [← ENNReal.ofReal_mul hCψ0]
          rw [← ENNReal.ofReal_mul
            (mul_nonneg hCψ0 (Real.rpow_nonneg hMp_nonneg _))]
        rw [hCr_eq]
        ring

/-- Product of the two powers `g^{-1/4} g^{3/4} = g^{1/2}` (also at `g = 0`). -/
theorem m2_flat_rpow_neg_quarter_mul_three_quarter {g : ℝ} (hg : 0 ≤ g) :
    g ^ (-(1 / 4 : ℝ)) * g ^ (3 / 4 : ℝ) = g ^ (1 / 2 : ℝ) := by
  by_cases hz : g = 0
  · subst hz
    have h1 : (0 : ℝ) ^ (-(1 / 4 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    have h3 : (0 : ℝ) ^ (3 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h2 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h1, h3, h2, mul_zero]
  · have hpos := lt_of_le_of_ne hg (Ne.symm hz)
    rw [← Real.rpow_add hpos]
    norm_num

/-- Weighted column bound for the pulled-back kernel with weight
`w = f_0^{-1/4}`. -/
theorem m2_flat_pulledBack_col_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ z' : Phase, 0 < f 0 z' →
      ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (m2_flatWeight f z) ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal Cc * ENNReal.ofReal (m2_flatWeight f z') := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := flat_score_bound hf hα D
  obtain ⟨Mf, hMf0, hMf⟩ := m2_flat_value_bound hf
  obtain ⟨Cforce, hCforce0, hCforce⟩ := m2_flat_force_half_col_bound hf hα
  let Mp : ℝ := Mf + 1
  have hMp0 : 0 < Mp := by dsimp [Mp]; linarith
  have hMp_nonneg : 0 ≤ Mp := hMp0.le
  let Cc : ℝ := Cψ * Cforce * Mp ^ (1 / 4 : ℝ)
  have hCc0 : 0 ≤ Cc :=
    mul_nonneg (mul_nonneg hCψ0 hCforce0) (Real.rpow_nonneg hMp_nonneg _)
  refine ⟨Cc, hCc0, fun z' hz' => ?_⟩
  let w'' : Phase := D.Φ t 0 z'
  have hback := D.frame.pushes_measure_backward t ht
  have hGmeas : Measurable (fun z : Phase =>
      ‖pulledBackKernel α f D.Φ t z z'‖ₑ * ENNReal.ofReal (m2_flatWeight f z)) :=
    ((m2_flat_pulledBackKernel_measurable hf D.frame ht).comp
      (measurable_id.prodMk measurable_const)).eNorm.mul (m2_flatWeight_measurable hf).ennreal_ofReal
  have hGpush : Measurable (fun w : Phase =>
      ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w))) :=
    hGmeas.comp hback.measurable
  have hstep1 : ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
        ENNReal.ofReal (m2_flatWeight f z) ∂(vlasovMeasure f 0) =
      ∫⁻ w : Phase, ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w)) ∂(vlasovMeasure f t) :=
    (hback.lintegral_comp hGmeas).symm
  have hpoint : ∀ w : Phase,
      ENNReal.ofReal (f t w) *
        (‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w))) =
      ‖linearisedKernel α f t w w''‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
    intro w
    have hinv : D.Φ t 0 (D.Φ 0 t w) = w :=
      m2_flat_forward_backward hf D.frame ht w
    have hKval : pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' =
        linearisedKernel α f t w w'' := by
      unfold pulledBackKernel
      rw [hinv]
    have hw_eq : m2_flatWeight f (D.Φ 0 t w) =
        if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ)) := by
      unfold m2_flatWeight
      rw [D.density_backward t ht w]
    rw [hKval, hw_eq]
    calc ENNReal.ofReal (f t w) *
          (‖linearisedKernel α f t w w''‖ₑ *
            ENNReal.ofReal (if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ))))
        = ‖linearisedKernel α f t w w''‖ₑ *
            (ENNReal.ofReal (f t w) *
              ENNReal.ofReal (if f t w = 0 then 1 else (f t w) ^ (-(1 / 4 : ℝ)))) := by
            ac_rfl
      _ = ‖linearisedKernel α f t w w''‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
            rw [m2_flat_ofReal_weight_mul (hf.nonnegative t ht w)]
  have hdens_meas : Measurable (fun w : Phase => ENNReal.ofReal (f t w)) :=
    m2_flat_density_measurable hf ht
  have hstep2 : ∫⁻ w : Phase, ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (m2_flatWeight f (D.Φ 0 t w)) ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ‖linearisedKernel α f t w w''‖ₑ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) := by
    rw [show vlasovMeasure f t =
        volume.withDensity (fun z : Phase => ENNReal.ofReal (f t z)) from rfl]
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hGpush]
    exact lintegral_congr fun w => hpoint w
  rw [hstep1, hstep2]
  have hlin : ∀ w : Phase,
      ‖linearisedKernel α f t w w''‖ₑ ≤
        ENNReal.ofReal ‖velocityScore f t w‖ *
          ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ := by
    intro w
    unfold linearisedKernel
    calc ‖⟪velocityScore f t w, linearisedForceKernel α f t w w''⟫_ℝ‖ₑ
        = ENNReal.ofReal ‖⟪velocityScore f t w, linearisedForceKernel α f t w w''⟫_ℝ‖ := by
            rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (‖velocityScore f t w‖ *
            ‖linearisedForceKernel α f t w w''‖) := by
            exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
      _ = ENNReal.ofReal ‖velocityScore f t w‖ *
            ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ :=
            ENNReal.ofReal_mul (norm_nonneg _)
  have hFmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖) :=
    (((m2_flat_forceKernel_measurable hf ht).comp
      (measurable_id.prodMk measurable_const)).norm).ennreal_ofReal
  have hsqrtmeas : Measurable (fun w : Phase =>
      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) :=
    (((m2_flat_density_continuous hf ht).rpow_const
      (fun _ => Or.inr (by norm_num))).measurable).ennreal_ofReal
  have hscore_w : ∀ w : Phase,
      ENNReal.ofReal ‖velocityScore f t w‖ ≤
        ENNReal.ofReal Cψ * ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ))) := by
    intro w
    have h := hCψ t ht w
    calc ENNReal.ofReal ‖velocityScore f t w‖
        ≤ ENNReal.ofReal (Cψ * (f t w) ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Cψ * ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ))) :=
          ENNReal.ofReal_mul hCψ0
  have hweighted : ∫⁻ w : Phase, ‖linearisedKernel α f t w w''‖ₑ *
        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal (Cψ * Cforce) := by
    have h1 : ∫⁻ w : Phase, ‖linearisedKernel α f t w w''‖ₑ *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) ≤
        ∫⁻ w : Phase, ENNReal.ofReal Cψ *
          (ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ∂(volume : Measure Phase) := by
      refine lintegral_mono fun w => ?_
      have hnn := hf.nonnegative t ht w
      have hpow_eq : ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ))) *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) =
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hnn _)]
        exact congrArg ENNReal.ofReal (m2_flat_rpow_neg_quarter_mul_three_quarter hnn)
      calc ‖linearisedKernel α f t w w''‖ₑ * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ))
          ≤ (ENNReal.ofReal ‖velocityScore f t w‖ *
                ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖) *
              ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hlin w) zero_le
        _ ≤ ((ENNReal.ofReal Cψ * ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ)))) *
                ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖) *
              ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            exact mul_le_mul_of_nonneg_right (hscore_w w) zero_le
        _ = ENNReal.ofReal Cψ *
              (ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
                ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := by
            calc ((ENNReal.ofReal Cψ * ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ)))) *
                    ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖) *
                  ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ))
                = ENNReal.ofReal Cψ *
                    (ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
                      (ENNReal.ofReal ((f t w) ^ (-(1 / 4 : ℝ))) *
                        ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)))) := by ring
              _ = ENNReal.ofReal Cψ *
                    (ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
                      ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := by rw [hpow_eq]
    have hF0meas : Measurable (fun w : Phase =>
        ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) := hFmeas.mul hsqrtmeas
    calc ∫⁻ w : Phase, ‖linearisedKernel α f t w w''‖ₑ *
          ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal Cψ *
            (ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))) ∂(volume : Measure Phase) := h1
      _ = ENNReal.ofReal Cψ *
            (∫⁻ w : Phase, ENNReal.ofReal ‖linearisedForceKernel α f t w w''‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)) := by
          rw [lintegral_const_mul' (ENNReal.ofReal Cψ) _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Cψ * ENNReal.ofReal Cforce := by
          refine mul_le_mul_of_nonneg_left (hCforce t ht w'') zero_le
      _ = ENNReal.ofReal (Cψ * Cforce) := (ENNReal.ofReal_mul hCψ0).symm
  have hden_pos : 0 < f t w'' := by
    have h1 : f t w'' = f 0 z' := D.density_forward t ht z'
    rw [h1]; exact hz'
  have hden_le : f t w'' ≤ Mp := by
    have h1 : ‖f t w''‖ ≤ Mf := hMf t ht w''
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonnegative t ht w'')] at h1
    dsimp [Mp]; linarith
  have hweight_eq : m2_flatWeight f z' = (f t w'') ^ (-(1 / 4 : ℝ)) := by
    rw [m2_flatWeight_of_ne_zero (ne_of_gt hz')]
    rw [show f 0 z' = f t w'' from (D.density_forward t ht z').symm]
  have hreal_le : Cψ * Cforce ≤ Cc * (f t w'') ^ (-(1 / 4 : ℝ)) := by
    have hpow : Mp ^ (-(1 / 4 : ℝ)) ≤ (f t w'') ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hden_pos hden_le (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCψ0 hCforce0)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hMp_nonneg (1 / 4 : ℝ))
    have h1 : Mp ^ (1 / 4 : ℝ) * Mp ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hMp0]
      norm_num
    have hleft : Mp ^ (1 / 4 : ℝ) * (Cψ * Cforce * Mp ^ (-(1 / 4 : ℝ))) =
        Cψ * Cforce := by
      calc Mp ^ (1 / 4 : ℝ) * (Cψ * Cforce * Mp ^ (-(1 / 4 : ℝ)))
          = (Cψ * Cforce) * (Mp ^ (1 / 4 : ℝ) * Mp ^ (-(1 / 4 : ℝ))) := by ring
        _ = Cψ * Cforce := by rw [h1, mul_one]
    have hright : Mp ^ (1 / 4 : ℝ) * (Cψ * Cforce * (f t w'') ^ (-(1 / 4 : ℝ))) =
        (Cψ * Cforce * Mp ^ (1 / 4 : ℝ)) * (f t w'') ^ (-(1 / 4 : ℝ)) := by ring
    rw [hleft, hright] at hmul2
    dsimp only [Cc]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul2
  refine hweighted.trans ?_
  rw [hweight_eq, ← ENNReal.ofReal_mul hCc0]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ## Existence of the pulled-back operator family -/

/-- Existence of a bounded operator family representing the pulled-back
linearised kernels on `[0,T+1]`, for a rich flat Vlasov frame. -/
theorem m2_exists_pulledBackOperator_of_frameData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsPulledBackKernelsOn α f D.Φ (profileTimeInterval T) Tfam := by
  have hex : ∀ t : ℝ, ∃ T' : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T →
        RepresentsIntegralOperator (pulledBackKernel α f D.Φ t) T' := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · obtain ⟨Cr, hCr0, hrow⟩ := m2_flat_pulledBack_row_bound hf hα D (t := t) ht
      obtain ⟨Cc, hCc0, hcol⟩ := m2_flat_pulledBack_col_bound hf hα D (t := t) ht
      have hrow_ae : ∀ᵐ z ∂(vlasovMeasure f 0),
          ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
              ENNReal.ofReal (m2_flatWeight f z') ∂(vlasovMeasure f 0) ≤
            ((Real.toNNReal Cr : NNReal) : ENNReal) * ENNReal.ofReal (m2_flatWeight f z) := by
        filter_upwards [m2_flat_ae_pos_f_zero hf] with z hz
        exact hrow z hz
      have hcol_ae : ∀ᵐ z' ∂(vlasovMeasure f 0),
          ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
              ENNReal.ofReal (m2_flatWeight f z) ∂(vlasovMeasure f 0) ≤
            ((Real.toNNReal Cc : NNReal) : ENNReal) * ENNReal.ofReal (m2_flatWeight f z') := by
        filter_upwards [m2_flat_ae_pos_f_zero hf] with z' hz'
        exact hcol z' hz'
      obtain ⟨T', hT'⟩ := RieszChaos.FlatM4.ws_exists_operator
        (μ := vlasovMeasure f 0)
        (K := pulledBackKernel α f D.Φ t) (w := m2_flatWeight f)
        (m2_flat_pulledBackKernel_measurable hf D.frame ht)
        (fun y => m2_flatWeight_pos hf y) (m2_flatWeight_measurable hf)
        (Cr := Real.toNNReal Cr) (Cc := Real.toNNReal Cc) hrow_ae hcol_ae
      exact ⟨T', fun _ => hT'.1⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Tfam hTfam using hex
  exact ⟨Tfam, fun t ht => hTfam t ht⟩

/-- **Pulled-back operator for a flat profile.** Under
`1 < α ≤ maxSubcriticalAlpha`, there exist a flat Vlasov frame and a bounded
operator family on `L²(f_0 dz)` representing the pulled-back linearised
kernels on `[0,T+1]`. -/
theorem m2_exists_pulledBackOperator_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha) :
    ∃ (Φ : ℝ → ℝ → Phase → Phase)
      (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
      IsVlasovFrame α T f Φ ∧
        RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam := by
  have hα : IsRieszExponent α := by
    refine ⟨hα1, ?_⟩
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  obtain ⟨D⟩ := RieszChaos.FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨Tfam, hrep⟩ := m2_exists_pulledBackOperator_of_frameData hf hα D
  exact ⟨D.Φ, Tfam, D.frame, hrep⟩

/-! ## Integrability and difference representation -/

/-- For each `t ∈ [0,T+1]`, the sections of the pulled-back kernel are
integrable against `μ_0` for every `L²(μ_0)` function (weighted Schur
integrability). -/
theorem m2_pulledBack_section_integrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y : Phase =>
        pulledBackKernel α f D.Φ t x y * (g : Phase → ℝ) y)
        (vlasovMeasure f 0) := by
  obtain ⟨Cr, hCr0, hrow⟩ := m2_flat_pulledBack_row_bound hf hα D (t := t) ht
  obtain ⟨Cc, hCc0, hcol⟩ := m2_flat_pulledBack_col_bound hf hα D (t := t) ht
  have hrow_ae : ∀ᵐ z ∂(vlasovMeasure f 0),
      ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (m2_flatWeight f z') ∂(vlasovMeasure f 0) ≤
        ((Real.toNNReal Cr : NNReal) : ENNReal) * ENNReal.ofReal (m2_flatWeight f z) := by
    filter_upwards [m2_flat_ae_pos_f_zero hf] with z hz
    exact hrow z hz
  have hcol_ae : ∀ᵐ z' ∂(vlasovMeasure f 0),
      ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (m2_flatWeight f z) ∂(vlasovMeasure f 0) ≤
        ((Real.toNNReal Cc : NNReal) : ENNReal) * ENNReal.ofReal (m2_flatWeight f z') := by
    filter_upwards [m2_flat_ae_pos_f_zero hf] with z' hz'
    exact hcol z' hz'
  exact RieszChaos.FlatM4.ws_integrable_ae
    (μ := vlasovMeasure f 0)
    (K := pulledBackKernel α f D.Φ t) (w := m2_flatWeight f)
    (m2_flat_pulledBackKernel_measurable hf D.frame ht)
    (fun y => m2_flatWeight_pos hf y) (m2_flatWeight_measurable hf)
    (Cr := Real.toNNReal Cr) (Cc := Real.toNNReal Cc) hrow_ae hcol_ae g

/-- Difference of two pulled-back kernel operators represents the difference
of the pulled-back kernels. -/
theorem m2_pulledBack_rep_sub {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : RepresentsPulledBackKernelsOn α f D.Φ (profileTimeInterval T) Tfam)
    {t s : ℝ} (ht : t ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) :
    RepresentsIntegralOperator
      (fun x y => pulledBackKernel α f D.Φ t x y - pulledBackKernel α f D.Φ s x y)
      (Tfam t - Tfam s) :=
  m2_represents_sub (hrep t ht) (hrep s hs)
    (fun g => m2_pulledBack_section_integrable hf hα D ht g)
    (fun g => m2_pulledBack_section_integrable hf hα D hs g)

/-- Continuity criterion: if the weighted row and column differences of the
pulled-back kernel are bounded by coefficients `dr t`, `dc t` tending to `0`,
then any representing operator family is norm-continuous at `t0`. -/
theorem m2_pulledBack_continuousWithinAt_of_weighted_diff {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : RepresentsPulledBackKernelsOn α f D.Φ (profileTimeInterval T) Tfam)
    {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T)
    (dr dc : ℝ → ℝ)
    (hdr : Tendsto dr (𝓝[profileTimeInterval T] t0) (𝓝 0))
    (hdc : Tendsto dc (𝓝[profileTimeInterval T] t0) (𝓝 0))
    (hrow : ∀ t ∈ profileTimeInterval T, ∀ᵐ x ∂(vlasovMeasure f 0),
      ∫⁻ y : Phase,
          ‖pulledBackKernel α f D.Φ t x y - pulledBackKernel α f D.Φ t0 x y‖ₑ *
            ENNReal.ofReal (m2_flatWeight f y) ∂(vlasovMeasure f 0) ≤
        ((Real.toNNReal (dr t) : NNReal) : ENNReal) *
          ENNReal.ofReal (m2_flatWeight f x))
    (hcol : ∀ t ∈ profileTimeInterval T, ∀ᵐ y ∂(vlasovMeasure f 0),
      ∫⁻ x : Phase,
          ‖pulledBackKernel α f D.Φ t x y - pulledBackKernel α f D.Φ t0 x y‖ₑ *
            ENNReal.ofReal (m2_flatWeight f x) ∂(vlasovMeasure f 0) ≤
        ((Real.toNNReal (dc t) : NNReal) : ENNReal) *
          ENNReal.ofReal (m2_flatWeight f y)) :
    ContinuousWithinAt Tfam (profileTimeInterval T) t0 := by
  have hnorm : ∀ t ∈ profileTimeInterval T,
      ‖Tfam t - Tfam t0‖ ≤
        Real.sqrt (((Real.toNNReal (dr t) : NNReal) : ℝ) *
          ((Real.toNNReal (dc t) : NNReal) : ℝ)) := by
    intro t ht
    have hKdiff_meas : Measurable (Function.uncurry fun x y : Phase =>
        pulledBackKernel α f D.Φ t x y - pulledBackKernel α f D.Φ t0 x y) :=
      (m2_flat_pulledBackKernel_measurable hf D.frame ht).sub
        (m2_flat_pulledBackKernel_measurable hf D.frame ht0)
    exact RieszChaos.FlatM4.ws_norm_of_rep
      (μ := vlasovMeasure f 0)
      (K := fun x y : Phase =>
        pulledBackKernel α f D.Φ t x y - pulledBackKernel α f D.Φ t0 x y)
      (w := m2_flatWeight f) (T := Tfam t - Tfam t0)
      (m2_pulledBack_rep_sub hf hα D hrep ht ht0) hKdiff_meas
      (fun y => m2_flatWeight_pos hf y) (m2_flatWeight_measurable hf)
      (Cr := Real.toNNReal (dr t)) (Cc := Real.toNNReal (dc t))
      (hrow t ht) (hcol t ht)
  have h1 : Tendsto (fun t => ((Real.toNNReal (dr t) : NNReal) : ℝ))
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have hmax : Tendsto (fun t => max (dr t) (0 : ℝ))
        (𝓝[profileTimeInterval T] t0) (𝓝 (max (0 : ℝ) 0)) :=
      (((continuous_id.max continuous_const : Continuous fun x : ℝ => max x 0)).continuousAt).tendsto.comp hdr
    simpa using hmax
  have h2 : Tendsto (fun t => ((Real.toNNReal (dc t) : NNReal) : ℝ))
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have hmax : Tendsto (fun t => max (dc t) (0 : ℝ))
        (𝓝[profileTimeInterval T] t0) (𝓝 (max (0 : ℝ) 0)) :=
      (((continuous_id.max continuous_const : Continuous fun x : ℝ => max x 0)).continuousAt).tendsto.comp hdc
    simpa using hmax
  have hprod : Tendsto (fun t => ((Real.toNNReal (dr t) : NNReal) : ℝ) *
      ((Real.toNNReal (dc t) : NNReal) : ℝ))
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have h := h1.mul h2
    simpa using h
  have hsqrt : Tendsto (fun t => Real.sqrt
      (((Real.toNNReal (dr t) : NNReal) : ℝ) *
        ((Real.toNNReal (dc t) : NNReal) : ℝ)))
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have h : Tendsto (Real.sqrt ∘ fun t : ℝ =>
        ((Real.toNNReal (dr t) : NNReal) : ℝ) *
          ((Real.toNNReal (dc t) : NNReal) : ℝ))
        (𝓝[profileTimeInterval T] t0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hprod
    rw [Real.sqrt_zero] at h
    change Tendsto (fun t => Real.sqrt
      (((Real.toNNReal (dr t) : NNReal) : ℝ) *
        ((Real.toNNReal (dc t) : NNReal) : ℝ)))
      (𝓝[profileTimeInterval T] t0) (𝓝 0)
    exact h
  have hbound : Tendsto (fun t => ‖Tfam t - Tfam t0‖)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
      (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hnorm t ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hbound

end RieszChaos.ProofsB
