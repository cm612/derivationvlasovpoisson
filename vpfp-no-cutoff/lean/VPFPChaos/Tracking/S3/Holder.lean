module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S3.KernelCompare
public import VPFPChaos.Tracking.S3.HolderAux
public import VPFPChaos.Tracking.S3.Defect

/-!
# Block S3, third conjunct: the uniform `1/4`-Hölder modulus in time

The field `E_t = K * rho_t` is estimated between two times `s,t` by truncating the
Coulomb kernel at scale `h = |s-t|^{1/4}`.  The singular tail is `O(M h)` from the
uniform spatial-density bound, while the Lipschitz truncation changes by
`O(C_v h⁻³ |s-t|)`, and these balance at `O(|s-t|^{1/4})`.  Spatial mollification
preserves the time-Hölder bound by the mass-one convolution identity.

Main declaration: `trkS3Holder_proved`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open scoped NNReal ENNReal

/-- The frozen third conjunct of block S3: uniform `1/4`-Hölder modulus in time for
the original field and its spatial mollifications. -/
theorem trkS3Holder_proved : trkS3Holder := by
  classical
  intro T C₀ m κ hT hm hκ
  obtain ⟨M0, hM0pos, hM0⟩ := trkS2_all.2.2 T C₀ m κ hT hm hκ
  obtain ⟨Mρ, hMρpos, hMρ⟩ := trkS3_rho_dominated (T := T) (C₀ := C₀) (m := m) (κ := κ) hT hm hκ
  let M : ℝ := max M0 Mρ
  have hMpos : 0 < M := lt_of_lt_of_le hM0pos (le_max_left _ _)
  have hMnn : 0 ≤ M := hMpos.le
  obtain ⟨Ccut, hCcutpos, hCcutlip⟩ := trkS3_cutK_lip_bound
  obtain ⟨Kosc, hKosc, hosc_uniform⟩ := trkS3_osc_lintegral_uniform hT
  let Cv : ℝ := trkS3_Cv T C₀ m κ Kosc
  have hCv_nn : 0 ≤ Cv := by
    dsimp [Cv]
    exact trkS3_Cv_nonneg hT.le hKosc
  let Cfin : ℝ := max 1 (Ccut * Cv + 4 * M * trkS3_kCUnitInt)
  have hCfinpos : 0 < Cfin := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Cfin, hCfinpos, ?_⟩
  intro ν hν0 hν1 fIn W E γ hD
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hC₀nn : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  -- Uniform spatial density and measurability facts for the original reference law.
  have hdens : ∀ r ∈ Icc (0 : ℝ) T,
      trkS3_rho fIn W γ r ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    intro r hr
    have hb := hMρ ν hν0 hν1 fIn W E γ hD r hr
    refine hb.trans ?_
    refine Measure.le_iff.mpr fun s _hs => ?_
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact le_max_right _ _
  have hprob : ∀ r ∈ Icc (0 : ℝ) T,
      IsProbabilityMeasure (trkS3_rho fIn W γ r) := by
    intro r _hr
    unfold trkS3_rho
    infer_instance
  have hX_ae : ∀ r ∈ Icc (0 : ℝ) T,
      AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p r).1) (oneLaw fIn W) :=
    fun r hr => measurable_fst.comp_aemeasurable (hD.aemeasurable r hr)
  -- Uniform transport bound.
  have htransport := trkS3_transport_lintegral_uniform hT hm hκ hν0 hν1 hD hKosc
    (hosc_uniform hD.wiener)
  -- Time-Hölder estimate for the original field.
  have hHolderE : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ Cfin * |s - t| ^ (1 / 4 : ℝ) := by
    intro s hs t ht x
    have hfield : ∀ r ∈ Icc (0 : ℝ) T,
        E r x = trkS3_conv (trkS3_rho fIn W γ r) x := by
      intro r hr
      unfold trkS3_conv trkS3_rho
      exact hD.field_eq r hr x
    by_cases hst : s = t
    · subst hst
      have hzero : |s - s| ^ (1 / 4 : ℝ) = 0 := by
        rw [sub_self, abs_zero, Real.zero_rpow (by norm_num)]
      rw [hzero, mul_zero, sub_self, norm_zero]
    · have hrpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      have hrnn : 0 ≤ |s - t| := hrpos.le
      let r : ℝ := |s - t|
      have hrpos' : 0 < r := hrpos
      have hrnn' : 0 ≤ r := hrnn
      let h : ℝ := r ^ (1 / 4 : ℝ)
      have hh : 0 < h := Real.rpow_pos_of_pos hrpos' _
      have hpow : h ^ (-(3 : ℝ)) * r = r ^ (1 / 4 : ℝ) := by
        dsimp [h]
        rw [← Real.rpow_mul hrnn' (1 / 4 : ℝ) (-(3 : ℝ))]
        rw [show (1 / 4 : ℝ) * (-(3 : ℝ)) = -(3 / 4 : ℝ) by norm_num]
        have hradd := Real.rpow_add hrpos' (-(3 / 4 : ℝ)) (1 : ℝ)
        rw [Real.rpow_one, show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num] at hradd
        exact hradd.symm
      -- Truncated-kernel integral difference.
      have hCutCoeff_nn : 0 ≤ Ccut * h ^ (-(3 : ℝ)) :=
        mul_nonneg hCcutpos.le (Real.rpow_nonneg hh.le _)
      have hLnn : 0 ≤ Cv * r := mul_nonneg hCv_nn hrnn'
      have hcd : ∫⁻ p : Phase × C(ℝ≥0, Pos),
          ENNReal.ofReal ‖(γ p s).1 - (γ p t).1‖ ∂(oneLaw fIn W) ≤
          ENNReal.ofReal (Cv * r) := htransport s hs t ht
      have hIntP := trkS3_integral_cutK_sub_le (P := oneLaw fIn W)
        (X := fun p => (γ p s).1) (Y := fun p => (γ p t).1)
        (hX_ae s hs) (hX_ae t ht) x hh hCutCoeff_nn hLnn
        (fun z w => hCcutlip h hh z w) hcd
      have hcont_cut : Continuous (fun y : Pos => trkS3_cutK h (x - y)) :=
        (trkS3_cutK_continuous hh).comp (continuous_const.sub continuous_id)
      have hmap_s : ∫ y : Pos, trkS3_cutK h (x - y)
            ∂(trkS3_rho fIn W γ s) =
          ∫ p : Phase × C(ℝ≥0, Pos), trkS3_cutK h (x - (γ p s).1)
            ∂(oneLaw fIn W) := by
        unfold trkS3_rho
        exact integral_map (hX_ae s hs) hcont_cut.measurable.aestronglyMeasurable
      have hmap_t : ∫ y : Pos, trkS3_cutK h (x - y)
            ∂(trkS3_rho fIn W γ t) =
          ∫ p : Phase × C(ℝ≥0, Pos), trkS3_cutK h (x - (γ p t).1)
            ∂(oneLaw fIn W) := by
        unfold trkS3_rho
        exact integral_map (hX_ae t ht) hcont_cut.measurable.aestronglyMeasurable
      have hIntDiff : ‖(∫ y : Pos, trkS3_cutK h (x - y)
            ∂(trkS3_rho fIn W γ s)) -
          ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γ t)‖ ≤
          (Ccut * h ^ (-(3 : ℝ))) * (Cv * r) := by
        rw [hmap_s, hmap_t]
        exact hIntP
      have hCutBound : ‖(∫ y : Pos, trkS3_cutK h (x - y)
            ∂(trkS3_rho fIn W γ s)) -
          ∫ y : Pos, trkS3_cutK h (x - y) ∂(trkS3_rho fIn W γ t)‖ ≤
          Ccut * Cv * r ^ (1 / 4 : ℝ) := by
        have heq : (Ccut * h ^ (-(3 : ℝ))) * (Cv * r) =
            Ccut * Cv * r ^ (1 / 4 : ℝ) := by
          calc (Ccut * h ^ (-(3 : ℝ))) * (Cv * r)
              = Ccut * Cv * (h ^ (-(3 : ℝ)) * r) := by ring
            _ = Ccut * Cv * r ^ (1 / 4 : ℝ) := by rw [hpow]
        exact hIntDiff.trans (le_of_eq heq)
      -- Remainder bounds and decomposition.
      haveI hProbS : IsProbabilityMeasure (trkS3_rho fIn W γ s) := hprob s hs
      haveI hProbT : IsProbabilityMeasure (trkS3_rho fIn W γ t) := hprob t ht
      have hRs : ‖∫ y : Pos,
            (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ s)‖ ≤
            M * (2 * h * trkS3_kCUnitInt) :=
        trkS3_norm_integral_sub_cutK_le hMnn (hdens s hs) x hh
      have hRt : ‖∫ y : Pos,
            (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ t)‖ ≤
            M * (2 * h * trkS3_kCUnitInt) :=
        trkS3_norm_integral_sub_cutK_le hMnn (hdens t ht) x hh
      have hconv_s := trkS3_conv_eq_cutK_add hMnn (hdens s hs) x hh
      have hconv_t := trkS3_conv_eq_cutK_add hMnn (hdens t ht) x hh
      let Cs : Pos := ∫ y : Pos, trkS3_cutK h (x - y)
        ∂(trkS3_rho fIn W γ s)
      let Ct : Pos := ∫ y : Pos, trkS3_cutK h (x - y)
        ∂(trkS3_rho fIn W γ t)
      let Rs : Pos := ∫ y : Pos,
        (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ s)
      let Rt : Pos := ∫ y : Pos,
        (kC (x - y) - trkS3_cutK h (x - y)) ∂(trkS3_rho fIn W γ t)
      have hsplit : E s x - E t x = (Cs - Ct) + (Rs - Rt) := by
        rw [hfield s hs, hfield t ht, hconv_s, hconv_t]
        dsimp [Cs, Ct, Rs, Rt]
        abel
      have htri : ‖E s x - E t x‖ ≤
          ‖Cs - Ct‖ + ‖Rs‖ + ‖Rt‖ := by
        rw [hsplit]
        calc ‖(Cs - Ct) + (Rs - Rt)‖
            ≤ ‖Cs - Ct‖ + ‖Rs - Rt‖ := norm_add_le _ _
          _ ≤ ‖Cs - Ct‖ + (‖Rs‖ + ‖Rt‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ = ‖Cs - Ct‖ + ‖Rs‖ + ‖Rt‖ := by abel
      have hCutBound' : ‖Cs - Ct‖ ≤ Ccut * Cv * r ^ (1 / 4 : ℝ) := by
        simpa [Cs, Ct] using hCutBound
      have hTailBound : ‖Rs‖ + ‖Rt‖ ≤ 4 * M * trkS3_kCUnitInt * r ^ (1 / 4 : ℝ) := by
        have hsum := add_le_add hRs hRt
        have heq : M * (2 * h * trkS3_kCUnitInt) +
              M * (2 * h * trkS3_kCUnitInt) =
            4 * M * trkS3_kCUnitInt * r ^ (1 / 4 : ℝ) := by
          dsimp [h]
          ring
        linarith
      have hRtail' : ‖Rs‖ + ‖Rt‖ ≤ 4 * M * trkS3_kCUnitInt * r ^ (1 / 4 : ℝ) := hTailBound
      have htotal : ‖E s x - E t x‖ ≤
          (Ccut * Cv + 4 * M * trkS3_kCUnitInt) * r ^ (1 / 4 : ℝ) := by
        calc ‖E s x - E t x‖ ≤ ‖Cs - Ct‖ + ‖Rs‖ + ‖Rt‖ := htri
          _ ≤ Ccut * Cv * r ^ (1 / 4 : ℝ) +
                4 * M * trkS3_kCUnitInt * r ^ (1 / 4 : ℝ) := by linarith
          _ = (Ccut * Cv + 4 * M * trkS3_kCUnitInt) * r ^ (1 / 4 : ℝ) := by ring
      have hCfin_le : Ccut * Cv + 4 * M * trkS3_kCUnitInt ≤ Cfin := le_max_right _ _
      calc ‖E s x - E t x‖
          ≤ (Ccut * Cv + 4 * M * trkS3_kCUnitInt) * r ^ (1 / 4 : ℝ) := htotal
        _ ≤ Cfin * r ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hCfin_le (Real.rpow_nonneg hrnn' _)
        _ = Cfin * |s - t| ^ (1 / 4 : ℝ) := rfl
  -- Second part: every spatial mollification keeps the same Hölder modulus.
  refine ⟨hHolderE, ?_⟩
  intro ε hε
  let Eε : ℝ → Pos → Pos := trkS3_mollField T ε hε E
  let γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase := trkS3_mollPath hT hD hν0 ε hε
  have hSmooth : trkS3IsSmoothData T C₀ m κ ν fIn W Eε γε :=
    trkS3_moll_isSmoothData hT hD hν0 hν1 ε hε
  refine ⟨Eε, γε, hSmooth, ?_, ?_⟩
  · intro t ht x
    have h := trkS3_mollField_sub_le hT hD ε hε t ht x
    have hcoef : C₀ ≤ 1 + C₀ := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right hcoef hε.le)
  · intro s hs t ht x
    exact trkS3_mollField_time_holder hT hD ε hε hHolderE s hs t ht x

end VPFPChaos.Tracking.S3
