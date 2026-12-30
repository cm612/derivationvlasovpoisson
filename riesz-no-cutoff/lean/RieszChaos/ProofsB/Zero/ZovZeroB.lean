module

public import RieszChaos.ProofsB.Zero.ZovZeroA
public import RieszChaos.ProofsB.Zero.ZovDefs
public import RieszChaos.ProofsB.Zero.ZplTransport
public import RieszChaos.ProofsB.Zero.ZlgField
public import RieszChaos.ProofsB.Zero.ZlgScore
public import RieszChaos.ProofsB.Zero.ZerTVMain
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.MixtureCoupling

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- The mixing parameter `η_N = min (1/2) (N^{-2})` of the `N`-th regularised density. -/
noncomputable def zovEta (N : ℕ) : ℝ := min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))

theorem zovEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < zovEta N := by
  unfold zovEta
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos hN' _)

theorem zovEta_nonneg (N : ℕ) : 0 ≤ zovEta N :=
  le_min (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem zovEta_le_half (N : ℕ) : zovEta N ≤ 1 / 2 := min_le_left _ _

theorem zovEta_le_pow (N : ℕ) : zovEta N ≤ (N : ℝ) ^ (-2 : ℝ) := min_le_right _ _

/-- Unit mass of a flat profile at every time of the interval. -/
theorem zz_f_mass {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : ∫ z : Phase, f t z = 1 := by
  obtain ⟨Φ, hframe⟩ := RieszChaos.FlatM4.exists_vlasovFrame_proof hf zov_riesz_two
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
    RieszChaos.isProbabilityMeasure_vlasovMeasure_of_frame hframe ht
  have hint : Integrable (f t) (volume : Measure Phase) := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t := by
    filter_upwards with z
    exact hf.nonnegative t ht z
  have h1 : vlasovMeasure f t Set.univ = 1 := measure_univ
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn] at h1
  exact ENNReal.ofReal_eq_one.mp h1

/-- The mixture `(1-η) f_t + η G_t` is a probability density. -/
theorem zz_zlgF_prob {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) : ZerProbDens (zlgF zov_riesz_two hf g0 η t) := by
  obtain ⟨hGi, hG1⟩ := zlgG_integral zov_riesz_two hf hE ht
  have hfi : Integrable (f t) (volume : Measure Phase) := hf.classical.integrable t ht
  refine ⟨fun z => ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hf.nonnegative t ht z))
      (mul_nonneg hη0 (zlgG_pos zov_riesz_two hf hE t z).le)
  · exact (hfi.const_mul (1 - η)).add (hGi.const_mul η)
  · show ∫ z, (1 - η) * f t z + η * zlgG zov_riesz_two hf g0 t z = 1
    rw [integral_add (hfi.const_mul _) (hGi.const_mul _), integral_const_mul,
      integral_const_mul, zz_f_mass hf ht, hG1]
    ring

theorem zz_zlgF_pos {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    0 < zlgF zov_riesz_two hf g0 η t z :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hf.nonnegative t ht z))
    (mul_pos hη (zlgG_pos zov_riesz_two hf hE t z))

theorem zz_zlgF_cd {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) {η : ℝ} {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (zlgF zov_riesz_two hf g0 η t) :=
  (contDiff_const.mul (hf.schwartz.contDiff t ht)).add
    (contDiff_const.mul (zlgG_contDiff zov_riesz_two hf hE ht))

/-- The transport equation of the mixture with the field `rieszField 2 f`. -/
theorem zz_zlgF_trans {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ZplTransported 2 T (zlgF zov_riesz_two hf g0 η) (rieszField 2 f) :=
  zpl_mix_transported hf (zlgPhi_spec zov_riesz_two hf).1 g0 hE.smooth hE.pos hη hη1

theorem zov_level {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) (N : ℕ) (hN : 1 ≤ N) :
    ZovLevel T (zlgF zov_riesz_two hf g0 (zovEta N)) (rieszField 2 f) where
  hT := hf.hT
  trans := zz_zlgF_trans hf hE (zovEta_pos hN) (zovEta_le_half N)
  mass := fun t ht => (zz_zlgF_prob hf hE (zovEta_nonneg N)
    (by linarith [zovEta_le_half N]) ht).2.2

/-- The regularised family `F N := zlgF (min (1/2) (N^{-2}))` with field `rieszField 2 f`. -/
theorem zov_family {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f) {g0 : Phase → ℝ}
    (hE : ZlgEnvelope f g0) :
    ZovFamily T (fun N => zlgF zov_riesz_two hf g0 (zovEta N)) (rieszField 2 f) := by
  obtain ⟨Cf, hCf0, hCf⟩ := zz_f_decay28 hf
  obtain ⟨CG, hCG0, hCG⟩ := zz_G_decay28 zov_riesz_two hf hE
  obtain ⟨M, hM0, hM⟩ := zlg_fieldBound zov_riesz_two hf
  obtain ⟨C1, hC10, hC1⟩ := zlg_field zov_riesz_two hf hE
  refine ⟨hf.hT, fun N hN => zov_level hf hE N hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- weighted decay
    refine ⟨Cf + CG, add_nonneg hCf0 hCG0, fun N hN t ht z => ?_⟩
    have hη0 := zovEta_nonneg N
    have hη1 : zovEta N ≤ 1 := by linarith [zovEta_le_half N]
    show (1 + ‖z‖) ^ 28 * ((1 - zovEta N) * f t z + zovEta N * zlgG zov_riesz_two hf g0 t z)
      ≤ Cf + CG
    have hX1 : 0 ≤ (1 + ‖z‖) ^ 28 * f t z :=
      mul_nonneg (by positivity) (hf.nonnegative t ht z)
    have hX2 : 0 ≤ (1 + ‖z‖) ^ 28 * zlgG zov_riesz_two hf g0 t z :=
      mul_nonneg (by positivity) (zlgG_pos zov_riesz_two hf hE t z).le
    have e : (1 + ‖z‖) ^ 28 * ((1 - zovEta N) * f t z + zovEta N * zlgG zov_riesz_two hf g0 t z)
        = (1 - zovEta N) * ((1 + ‖z‖) ^ 28 * f t z)
          + zovEta N * ((1 + ‖z‖) ^ 28 * zlgG zov_riesz_two hf g0 t z) := by ring
    have b1 : (1 - zovEta N) * ((1 + ‖z‖) ^ 28 * f t z) ≤ Cf := by
      nlinarith [mul_nonneg hη0 hX1, hCf t ht z]
    have b2 : zovEta N * ((1 + ‖z‖) ^ 28 * zlgG zov_riesz_two hf g0 t z) ≤ CG := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hX2, hCG t ht z]
    rw [e]
    linarith
  · -- score bound
    intro lam hl0 hl1
    obtain ⟨C, hC0, hC⟩ := zlg_score zov_riesz_two hf hE hl0 hl1
    refine ⟨C, hC0, fun N hN t ht z => ?_⟩
    exact (hC (zovEta N) ⟨zovEta_pos hN, zovEta_le_half N⟩ t ht).1 z
  · intro N hN t ht
    exact zz_score_meas (G := zlgF zov_riesz_two hf g0 (zovEta N)) (zz_zlgF_cd hf hE ht)
      (fun z => zz_zlgF_pos hf hE (zovEta_pos hN) (zovEta_le_half N) ht z)
  · intro N hN t ht
    exact zz_rieszField_meas 2 (zlgF zov_riesz_two hf g0 (zovEta N))
      (zz_zlgF_cd hf hE ht).continuous
  · intro t ht
    exact m2_flat_rieszField_measurable hf ht
  · -- field bounds
    refine ⟨M + C1, add_nonneg hM0 hC10, fun N hN t ht x => ⟨?_, ?_⟩⟩
    · have hd := hC1 (zovEta N) ⟨zovEta_pos hN, by linarith [zovEta_le_half N]⟩ t ht x
      have hM' := hM t ht x
      have hC1η : C1 * zovEta N ≤ C1 := by
        nlinarith [mul_nonneg hC10 (by linarith [zovEta_le_half N] : (0:ℝ) ≤ 1 - zovEta N)]
      have tri := norm_sub_norm_le (rieszField 2 (zlgF zov_riesz_two hf g0 (zovEta N)) t x)
        (rieszField 2 f t x)
      linarith
    · have hd := hC1 (zovEta N) ⟨zovEta_pos hN, by linarith [zovEta_le_half N]⟩ t ht x
      have hM' := hM t ht x
      have hs : ‖rieszField 2 f t x - rieszField 2 (zlgF zov_riesz_two hf g0 (zovEta N)) t x‖
          ≤ C1 * (N : ℝ) ^ (-2 : ℝ) := by
        rw [norm_sub_rev]
        exact hd.trans (mul_le_mul_of_nonneg_left (zovEta_le_pow N) hC10)
      have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      calc ‖rieszField 2 f t x - rieszField 2 (zlgF zov_riesz_two hf g0 (zovEta N)) t x‖
          ≤ C1 * (N : ℝ) ^ (-2 : ℝ) := hs
        _ ≤ (M + C1) * (N : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow

end RieszChaos.ProofsB
