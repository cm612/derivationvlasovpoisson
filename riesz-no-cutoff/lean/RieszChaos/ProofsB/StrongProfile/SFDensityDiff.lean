module

public import RieszChaos.ProofsB.StrongProfile.SFFieldMapContraction
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds

/-!
# Comparison of densities transported by two Lipschitz fields

Pointwise Gaussian bounds, flow dependence via Gronwall, and the resulting
`L∞` difference bound for the spatial densities `ρ_t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

/-- Pointwise Gaussian bound for the transported density `spTransDens`. -/
lemma spTransDens_point_bound {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    ‖spTransDens E t z‖ ≤
      ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
        Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hraw := sp_transport_spRaw_bound (E := E) (M := M) (L := L) (τ := τ)
    (φ := spFlow E) hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ z
  have hC0 : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le
  have hsp : spTransDens E t z = ((Real.pi ^ (3 : ℝ))⁻¹) * spRaw (spFlow E 0 t z) := rfl
  rw [hsp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 (spRaw_pos _).le)]
  calc (Real.pi ^ (3 : ℝ))⁻¹ * spRaw (spFlow E 0 t z)
      ≤ (Real.pi ^ (3 : ℝ))⁻¹ *
          (Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq z)) :=
        mul_le_mul_of_nonneg_left hraw hC0
    _ = ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * phaseNormSq z) := by ring

lemma spTransDens_slice_integrable {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    Integrable (fun v : Pos => spTransDens E t (y, v)) volume := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have hflow_cont : Continuous (fun z : Phase => spFlow E 0 t z) := by
    have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ 0 t
    have hc : LipschitzWith (Real.toNNReal (Real.exp ((max 1 L) * |0 - t|)))
        (spFlow E 0 t) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simpa [dist_eq_norm] using hlip x y
    exact hc.continuous
  have hmeas : AEStronglyMeasurable (fun v : Pos => spTransDens E t (y, v)) volume := by
    have hz : Continuous (fun v : Pos => ((y, v) : Phase)) := continuous_const.prodMk continuous_id
    have hcont : Continuous (fun v : Pos => spTransDens E t (y, v)) := by
      simpa [spTransDens, Function.comp_def] using
        spDatum_contDiff_one.continuous.comp (hflow_cont.comp hz)
    exact hcont.measurable.aestronglyMeasurable
  let C0 : ℝ := (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)
  have hC00 : 0 ≤ C0 := by
    have hpi : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
    simp only [C0]; positivity
  let bnd : Pos → ℝ := fun v => C0 * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hbnd_int : Integrable bnd volume :=
    (spGaussIntegrable (1 / 8) (by norm_num)).const_mul C0
  refine hbnd_int.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
  have hb := spTransDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht0 htτ (y, v)
  have hQ : phaseNormSq ((y, v) : Phase) = ‖y‖ ^ 2 + ‖v‖ ^ 2 := rfl
  have hsplit : Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((y, v) : Phase)) =
      Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
    rw [hQ, ← Real.exp_add]; congr 1; ring
  have hEy : Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  have hEy0 : 0 ≤ Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := (Real.exp_pos _).le
  calc ‖spTransDens E t (y, v)‖
      ≤ C0 * Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((y, v) : Phase)) := hb
    _ = C0 * (Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by rw [hsplit]
    _ ≤ C0 * (1 * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by gcongr
    _ = bnd v := by simp [bnd]

/-- Flow difference bound from a uniform sup bound `D` on the difference of
the two spatial fields. -/
lemma sp_flow_diff_bound {E1 E2 : ℝ → Pos → Pos} {L τ D : ℝ}
    {φ1 φ2 : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2))
    (hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2))
    (hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖)
    (hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖)
    (hφ1 : CoulombCutoff.IsTimeDepFlow (spVF E1) φ1)
    (hφ2 : CoulombCutoff.IsTimeDepFlow (spVF E2) φ2)
    (hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ D)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (z : Phase) :
    ‖φ1 0 t z - φ2 0 t z‖ ≤ Real.exp ((max 1 L) * τ) * (D * t) := by
  have hFc1 := spVF_continuous_uncurry hEc1
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E1 r) :=
    fun r => spVF_lipschitzWith hL0 hLip1 r
  have hd : ∀ r ∈ uIcc (0 : ℝ) t, ∀ y : Phase,
      ‖spVF E1 r y - spVF E2 r y‖ ≤ D := by
    intro r hr y
    have h1 : spVF E1 r y - spVF E2 r y =
        ((0 : Pos), (E1 r y.1 - E2 r y.1)) := by
      simp [spVF]
    rw [h1, Prod.norm_def, norm_zero]
    exact max_le hD0 (hD r y.1)
  have h := CoulombCutoff.timedepFlow_sub_le hF_lip hφ1 hφ2
    (e := fun _ => D) continuous_const hd z
  have hint : (∫ r in t..0, D) = (0 - t) * D := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have habs : |∫ r in t..0, D| = D * t := by
    rw [hint, abs_mul, abs_of_nonpos (by linarith : 0 - t ≤ 0), abs_of_nonneg hD0]
    ring_nf
  have hexp : Real.exp ((Real.toNNReal (max 1 L) : ℝ) * |0 - t|) ≤
      Real.exp ((max 1 L) * τ) := by
    apply Real.exp_le_exp.mpr
    have hK0 : 0 ≤ max 1 L := le_trans zero_le_one (le_max_left 1 L)
    have habs0 : |0 - t| = t := by rw [zero_sub, abs_neg, abs_of_nonneg ht0]
    rw [habs0, Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 L))]
    exact mul_le_mul_of_nonneg_left htτ hK0
  calc ‖φ1 0 t z - φ2 0 t z‖
      ≤ Real.exp ((Real.toNNReal (max 1 L) : ℝ) * |0 - t|) * |∫ r in t..0, D| := h
    _ = Real.exp ((Real.toNNReal (max 1 L) : ℝ) * |0 - t|) * (D * t) := by rw [habs]
    _ ≤ Real.exp ((max 1 L) * τ) * (D * t) := by
        exact mul_le_mul_of_nonneg_right hexp (mul_nonneg hD0 ht0)

/-- Difference of the spatial densities transported by two fields with the
same bounds `M, L`. -/
lemma sp_density_diff_bound {E1 E2 : ℝ → Pos → Pos} {M L τ D : ℝ}
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2))
    (hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2))
    (hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖)
    (hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖)
    (hM1 : ∀ (t : ℝ) (x : Pos), ‖E1 t x‖ ≤ M)
    (hM2 : ∀ (t : ℝ) (x : Pos), ‖E2 t x‖ ≤ M)
    (hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ D)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    ‖spatialDensity (spTransDens E1) t y - spatialDensity (spTransDens E2) t y‖ ≤
      ((spDatumDerivC * Real.exp (1 / 16)) * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
        (Real.exp ((max 1 L) * τ) * (D * t)) * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) := by
  have hφ1 : CoulombCutoff.IsTimeDepFlow (spVF E1) (spFlow E1) :=
    spFlow_isFlow (spFlow_exists hL0 hEc1 hLip1)
  have hφ2 : CoulombCutoff.IsTimeDepFlow (spVF E2) (spFlow E2) :=
    spFlow_isFlow (spFlow_exists hL0 hEc2 hLip2)
  have hslice1 := spTransDens_slice_integrable (E := E1) (M := M) (L := L) (τ := τ)
    hL0 hEc1 hLip1 hM1 hτ1 hMτ ht0 htτ y
  have hslice2 := spTransDens_slice_integrable (E := E2) (M := M) (L := L) (τ := τ)
    hL0 hEc2 hLip2 hM2 hτ1 hMτ ht0 htτ y
  have hdiff : spatialDensity (spTransDens E1) t y - spatialDensity (spTransDens E2) t y =
      ∫ v : Pos, (spTransDens E1 t (y, v) - spTransDens E2 t (y, v)) := by
    unfold spatialDensity
    exact (integral_sub hslice1 hslice2).symm
  rw [hdiff]
  have hnorm_int : ‖∫ v : Pos, (spTransDens E1 t (y, v) - spTransDens E2 t (y, v))‖ ≤
      ∫ v : Pos, ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖ :=
    norm_integral_le_integral_norm _
  have ht1 : t ≤ 1 := le_trans htτ (le_trans hτ1 (by norm_num))
  have hM10 : 0 ≤ M := (norm_nonneg _).trans (hM1 0 0)
  have hM20 : 0 ≤ M := (norm_nonneg _).trans (hM2 0 0)
  have hCg0 : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
    have := spDatumDerivC_spec.1; positivity
  -- pointwise bound of the difference of the densities
  have hpoint : ∀ v : Pos,
      ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖ ≤
        ((spDatumDerivC * Real.exp (1 / 16)) *
            (Real.exp ((max 1 L) * τ) * (D * t))) *
          (Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2)) := by
    intro v
    let z : Phase := (y, v)
    let a : Phase := spFlow E1 0 t z
    let b : Phase := spFlow E2 0 t z
    have ha : ‖a - z‖ ≤ ‖z‖ / 2 + 1 / 16 := by
      have hdisp := sp_flow_backward_displacement hL0 hEc1 hLip1 hφ1 hM1 ht0 ht1 z
      have hle : ‖a - z‖ ≤ t * ‖z‖ + 2 * M * t := hdisp
      have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by
        gcongr; exact le_trans htτ hτ1
      have h2 : 2 * M * t ≤ 1 / 16 := by
        have hMt : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM10
        have h2 := hMτ
        nlinarith
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    have hb : ‖b - z‖ ≤ ‖z‖ / 2 + 1 / 16 := by
      have hdisp := sp_flow_backward_displacement hL0 hEc2 hLip2 hφ2 hM2 ht0 ht1 z
      have hle : ‖b - z‖ ≤ t * ‖z‖ + 2 * M * t := hdisp
      have h1 : t * ‖z‖ ≤ (1 / 4) * ‖z‖ := by
        gcongr; exact le_trans htτ hτ1
      have h2 : 2 * M * t ≤ 1 / 16 := by
        have hMt : M * t ≤ M * τ := mul_le_mul_of_nonneg_left htτ hM20
        have h2 := hMτ
        nlinarith
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    have hsub : ‖spDatum a - spDatum b‖ ≤
        (spDatumDerivC * Real.exp (1 / 16)) *
          Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ :=
      spDatum_sub_le ha hb
    have hflowdiff : ‖a - b‖ ≤ Real.exp ((max 1 L) * τ) * (D * t) :=
      sp_flow_diff_bound hL0 hD0 hEc1 hEc2 hLip1 hLip2 hφ1 hφ2 hD ht0 htτ z
    have hQ : phaseNormSq z = ‖y‖ ^ 2 + ‖v‖ ^ 2 := rfl
    have hsplit : Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) =
        Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2) := by
      rw [hQ, ← Real.exp_add]; congr 1; ring
    have hCgExp0 : 0 ≤ spDatumDerivC * Real.exp (1 / 16) *
        Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
      have hExp0 : 0 ≤ Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := (Real.exp_pos _).le
      positivity
    have h1 : ‖spDatum a - spDatum b‖ ≤
        (spDatumDerivC * Real.exp (1 / 16)) *
          Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) *
            (Real.exp ((max 1 L) * τ) * (D * t)) :=
      hsub.trans (mul_le_mul_of_nonneg_left hflowdiff hCgExp0)
    have h2 : ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖ =
        ‖spDatum a - spDatum b‖ := rfl
    rw [h2]
    calc ‖spDatum a - spDatum b‖
        ≤ (spDatumDerivC * Real.exp (1 / 16)) *
            Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) *
            (Real.exp ((max 1 L) * τ) * (D * t)) := h1
      _ = ((spDatumDerivC * Real.exp (1 / 16)) *
            (Real.exp ((max 1 L) * τ) * (D * t))) *
            (Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2)) := by
          rw [hsplit]; ring
  let Cpre : ℝ := (spDatumDerivC * Real.exp (1 / 16)) *
      (Real.exp ((max 1 L) * τ) * (D * t)) * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2)
  have hCpre0 : 0 ≤ Cpre := by
    have hCg : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
      have := spDatumDerivC_spec.1; positivity
    have hexpt : 0 ≤ Real.exp ((max 1 L) * τ) * (D * t) := by
      have := Real.exp_pos ((max 1 L) * τ)
      exact mul_nonneg this.le (mul_nonneg hD0 ht0)
    have hEy : 0 ≤ Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) := (Real.exp_pos _).le
    positivity
  have hmajor : Integrable (fun v : Pos => Cpre * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2)) volume :=
    (spGaussIntegrable (1 / 32) (by norm_num)).const_mul Cpre
  have hmono : (∫ v : Pos, ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖) ≤
      ∫ v : Pos, Cpre * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun v => ?_)
    have h := hpoint v
    calc ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖
        ≤ ((spDatumDerivC * Real.exp (1 / 16)) *
            (Real.exp ((max 1 L) * τ) * (D * t))) *
            (Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2)) := h
      _ = Cpre * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2) := by
          simp only [Cpre]; ring
  have hint_eq : (∫ v : Pos, Cpre * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2)) =
      Cpre * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [integral_const_mul, spGaussIntegral (1 / 32) (by norm_num)]
  calc ‖∫ v : Pos, (spTransDens E1 t (y, v) - spTransDens E2 t (y, v))‖
      ≤ ∫ v : Pos, ‖spTransDens E1 t (y, v) - spTransDens E2 t (y, v)‖ := hnorm_int
    _ ≤ ∫ v : Pos, Cpre * Real.exp (-(1 / 32 : ℝ) * ‖v‖ ^ 2) := hmono
    _ = Cpre * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) := hint_eq
    _ = ((spDatumDerivC * Real.exp (1 / 16)) * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
        (Real.exp ((max 1 L) * τ) * (D * t)) * Real.exp (-(1 / 32 : ℝ) * ‖y‖ ^ 2) := by
        simp only [Cpre]; ring

end RieszChaos.I1
