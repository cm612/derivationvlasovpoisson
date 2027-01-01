module

public import VPFPChaos.Tracking.Interface.A3
public import VPFPChaos.Tracking.A2.TrkA2AllClosed
public import VPFPChaos.Tracking.A3.SmoothTestMain
public import VPFPChaos.Tracking.A3.FieldTest
public import VPFPChaos.Tracking.A3.FieldMeasurable
public import VPFPChaos.Tracking.A3.KernelBasic
public import VPFPChaos.Tracking.A3.Witness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block A3: exact coupling bound for `K * (η - η')`

This file closes the frozen interface `Interface.trkA3All` from the verified
Riesz/oscillation/coupling chain and the unconditionally closed block A2:
the smooth-test bound `trkA3_field_test_bound` is combined with the coupling-cost
infimum and the production smooth-test duality reduction
`trkA3_lp_le_of_smooth_pairing`, using only standard axioms.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.Interface

/-- Smooth compactly supported fields have finite `L^q` norm, `q > 0`. -/
private lemma trkA3_lp_ne_top_of_contDiff_hasCompactSupport {q : ℝ} (hq : 0 < q)
    {Q : Pos → Pos} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hQs : HasCompactSupport Q) :
    trkA3_lp q Q ≠ ⊤ := by
  have hQmem : MemLp Q (ENNReal.ofReal q) (volume : Measure Pos) :=
    hQ.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure Pos))
      (p := ENNReal.ofReal q) hQs
  rw [trkA3_lp_eq_eLpNorm hq hQmem.aestronglyMeasurable]
  exact hQmem.eLpNorm_ne_top

/-- The coupling-cost infimum commutes with the positive power `1 / p`. -/
private lemma trkA3_couplingCost_rpow {p : ℝ} (hp : 0 < 1 / p)
    (c : Pos → Pos → ℝ≥0∞) (η η' : Measure Pos) :
    (couplingCost c η η') ^ (1 / p) =
      ⨅ (π : Measure (Pos × Pos))
        (_ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
        (∫⁻ q, c q.1 q.2 ∂π) ^ (1 / p) := by
  unfold couplingCost
  simp_rw [ENNReal.iInf_rpow_of_pos hp]

/-- **Exact block A3 interface**: the coupling bound for `K * (η - η')`. -/
theorem trkA3All_exact : VPFPChaos.Tracking.Interface.trkA3All := by
  intro p hp hp_lt
  let q : ℝ := p / (p - 1)
  have hp1 : 0 < p - 1 := by linarith
  have hp_pos : 0 < p := by linarith
  have hqeq : q = p / (p - 1) := rfl
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 < q := by
    dsimp [q]
    rw [one_lt_div hp1]
    linarith
  have hq3 : 3 < q := by
    dsimp [q]
    rw [lt_div_iff₀ hp1]
    nlinarith
  have hq2 : 2 ≤ q := le_of_lt (by linarith)
  have hpfrac_pos : 0 < 1 / p := by positivity
  have hqfrac : (1 : ℝ) / q = 1 - 1 / p := by
    dsimp [q]
    field_simp [hp_pos.ne', hp1.ne']
  -- a fixed mollifier and the exact A2 constant
  obtain ⟨φ, hφ⟩ := trkA3_exists_mollifier
  obtain ⟨C_A2, hC_A2pos, hCA2⟩ := VPFPChaos.Tracking.A2.trkA2All_exact φ hφ
  let C : ℝ := 2 * (1024 / 3) * (2 : ℝ) ^ (1 / q) *
      (q * (2 ^ q * 125 / (q - 1))) ^ (1 / q) * (C_A2 * q)
  have hCpos : 0 < C := by
    dsimp [C]
    have h2 : 0 < (2 : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos (by norm_num) _
    have hq1pos : 0 < q - 1 := by linarith
    have hqbase : 0 < q * (2 ^ q * 125 / (q - 1)) := by positivity
    have hqpow : 0 < (q * (2 ^ q * 125 / (q - 1))) ^ (1 / q) :=
      Real.rpow_pos_of_pos hqbase _
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro M hM η η' hηprob hη'prob hηdens hη'dens
  haveI : IsProbabilityMeasure η := hηprob
  haveI : IsProbabilityMeasure η' := hη'prob
  let A1 : ℝ := 2 * (1024 / 3) * (2 * M) ^ (1 / q)
  let A2 : ℝ := (q * (2 ^ q * 125 / (q - 1))) ^ (1 / q) * (C_A2 * q)
  have hA1pos : 0 < A1 := by
    dsimp [A1]
    have h2M : 0 < (2 * M) ^ (1 / q) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hA2pos : 0 < A2 := by
    dsimp [A2]
    have hqbase : 0 < q * (2 ^ q * 125 / (q - 1)) := by
      have hq1pos : 0 < q - 1 := by linarith
      positivity
    have hqpow : 0 < (q * (2 ^ q * 125 / (q - 1))) ^ (1 / q) :=
      Real.rpow_pos_of_pos hqbase _
    positivity
  have hA1A2 : A1 * A2 = C * M ^ (1 - 1 / p) := by
    rw [← hqfrac]
    dsimp [A1, A2, C]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hM.le]
    ring
  have hCMpos : 0 < C * M ^ (1 - 1 / p) :=
    mul_pos hCpos (Real.rpow_pos_of_pos hM _)
  -- the field difference and a bounded measurable representative
  let F : Pos → Pos := fun x => trkA3_field η x - trkA3_field η' x
  obtain ⟨Cf, hCfpos, hCf⟩ := trkA3_field_bounded
  let bF : ℝ := 2 * (Cf * (1 + M))
  have hbF_nonneg : 0 ≤ bF := by
    dsimp [bF]
    have h1M : 0 ≤ 1 + M := by linarith
    positivity
  have hF_bound : ∀ x, ‖F x‖ ≤ bF := by
    intro x
    have h1 := hCf M hM η hηprob hηdens x
    have h2 := hCf M hM η' hη'prob hη'dens x
    calc ‖F x‖ = ‖trkA3_field η x - trkA3_field η' x‖ := rfl
      _ ≤ ‖trkA3_field η x‖ + ‖trkA3_field η' x‖ := norm_sub_le _ _
      _ ≤ Cf * (1 + M) + Cf * (1 + M) := add_le_add h1 h2
      _ = bF := by dsimp [bF]; ring
  have hF_ae : AEStronglyMeasurable F (volume : Measure Pos) := by
    have hfa : AEStronglyMeasurable (trkA3_field η) (volume : Measure Pos) :=
      trkA3_field_aestronglyMeasurable (φ := φ) hφ hM hηdens
    have hfa' : AEStronglyMeasurable (trkA3_field η') (volume : Measure Pos) :=
      trkA3_field_aestronglyMeasurable (φ := φ) hφ hM hη'dens
    exact hfa.sub hfa'
  let Fm : Pos → Pos := hF_ae.mk F
  have hFm_meas : Measurable Fm := hF_ae.measurable_mk
  have hFm_eq : F =ᵐ[volume] Fm := hF_ae.ae_eq_mk
  let Fb : Pos → Pos := fun x => if ‖Fm x‖ ≤ bF then Fm x else 0
  have hFb_meas : Measurable Fb := by
    classical
    exact Measurable.ite (measurableSet_le hFm_meas.norm measurable_const)
      hFm_meas measurable_const
  have hFb_eq : F =ᵐ[volume] Fb := by
    filter_upwards [hFm_eq] with x hx
    have hxb : ‖Fm x‖ ≤ bF := by rw [← hx]; exact hF_bound x
    simp [Fb, hxb]
    exact hx
  have hFb_bound : ∀ x, ‖Fb x‖ ≤ bF := by
    intro x
    simp only [Fb]
    split_ifs with h
    · exact h
    · simpa using hbF_nonneg
  have hFb_lp_eq : trkA3_lp p Fb = trkA3_lp p F := by
    unfold trkA3_lp
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hFb_eq] with x hx
    rw [← hx]
  have hpair_eq : ∀ Q : Pos → Pos,
      (∫ x : Pos, inner ℝ (F x) (Q x) ∂(volume : Measure Pos)) =
        ∫ x : Pos, inner ℝ (Fb x) (Q x) ∂(volume : Measure Pos) := by
    intro Q
    refine integral_congr_ae ?_
    filter_upwards [hFb_eq] with x hx
    rw [hx]
  -- the coupling cost
  let c : Pos → Pos → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖x - y‖ ^ p)
  let s : ℝ≥0∞ := couplingCost c η η'
  have hs_rpow : s ^ (1 / p) =
      ⨅ (π : Measure (Pos × Pos))
        (_ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
        (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / p) :=
    trkA3_couplingCost_rpow hpfrac_pos c η η'
  by_cases hs_top : s = ⊤
  · have hRHS_top : ENNReal.ofReal (C * M ^ (1 - 1 / p)) * s ^ (1 / p) = ⊤ := by
      rw [hs_top, ENNReal.top_rpow_of_pos hpfrac_pos]
      exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hCMpos))
    rw [hRHS_top]
    exact le_top
  · let t : ℝ := s.toReal
    have ht_nonneg : 0 ≤ t := ENNReal.toReal_nonneg
    have hs_eq : s = ENNReal.ofReal t := (ENNReal.ofReal_toReal hs_top).symm
    have hs_fin_rpow : s ^ (1 / p) = ENNReal.ofReal (t ^ (1 / p)) := by
      calc s ^ (1 / p) = (ENNReal.ofReal t) ^ (1 / p) :=
            congrArg (fun y : ℝ≥0∞ => y ^ (1 / p)) hs_eq
        _ = ENNReal.ofReal (t ^ (1 / p)) :=
            ENNReal.ofReal_rpow_of_nonneg ht_nonneg hpfrac_pos.le
    let Kreal : ℝ := A1 * A2 * t ^ (1 / p)
    have hKreal_nonneg : 0 ≤ Kreal := by
      dsimp [Kreal]
      exact mul_nonneg (mul_nonneg hA1pos.le hA2pos.le) (Real.rpow_nonneg ht_nonneg _)
    -- smooth-test bound extracted from the coupling-cost infimum
    have htest : ∀ g : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        ENNReal.ofReal |(∫ x : Pos, inner ℝ (Fb x) (g x) ∂(volume : Measure Pos))| ≤
          ENNReal.ofReal Kreal * trkA3_lp q g := by
      intro g hg hgs
      let L : ℝ≥0∞ := trkA3_lp q g
      have hLtop : L ≠ ⊤ :=
        trkA3_lp_ne_top_of_contDiff_hasCompactSupport hqpos hg hgs
      by_cases hL0 : L = 0
      · have hRHS0 : ENNReal.ofReal Kreal * trkA3_lp q g = 0 := by
          dsimp [L] at hL0
          simp [hL0]
        rw [hRHS0, ← hpair_eq g]
        have hπ0fst : (η.prod η').map Prod.fst = η := by simp
        have hπ0snd : (η.prod η').map Prod.snd = η' := by simp
        have hft0 := trkA3_field_test_bound hp hp_lt hqeq (φ := φ) hφ
          (C_A2 := C_A2) hCA2 hM hηdens hη'dens hπ0fst hπ0snd hg hgs
        have hL0' : trkA3_lp q g = 0 := hL0
        refine hft0.trans_eq ?_
        simp [hL0']
      · let a : ℝ≥0∞ := ENNReal.ofReal A1 * (ENNReal.ofReal A2 * L)
        have ha0 : a ≠ 0 := by
          dsimp [a]
          exact mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hA1pos))
            (mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hA2pos)) hL0)
        have hatop : a ≠ ⊤ := by
          dsimp [a]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop)
        have hpt_le : ∀ (π : Measure (Pos × Pos))
            (hπ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
            ENNReal.ofReal |(∫ x : Pos, inner ℝ (F x) (g x) ∂(volume : Measure Pos))| ≤
              a * (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / p) := by
          intro π hπ
          haveI : IsProbabilityMeasure π := ⟨by
            calc π univ = (π.map Prod.fst) univ := by
                  rw [Measure.map_apply measurable_fst MeasurableSet.univ]
                  simp
              _ = η univ := by rw [hπ.1]
              _ = 1 := by simp⟩
          have hft := trkA3_field_test_bound hp hp_lt hqeq (φ := φ) hφ
            (C_A2 := C_A2) hCA2 hM hηdens hη'dens hπ.1 hπ.2 hg hgs
          refine hft.trans_eq ?_
          dsimp [a, A1, A2, L, c]
          ring
        have hle_iInf : ENNReal.ofReal |(∫ x : Pos, inner ℝ (F x) (g x) ∂(volume : Measure Pos))| ≤
            ⨅ (π : Measure (Pos × Pos))
              (_ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
              a * (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / p) :=
          le_iInf fun π => le_iInf fun hπ => hpt_le π hπ
        have hmul_iInf : a * s ^ (1 / p) =
            ⨅ (π : Measure (Pos × Pos))
              (_ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
              a * (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / p) := by
          rw [hs_rpow, ENNReal.mul_iInf_of_ne ha0 hatop]
          simp_rw [ENNReal.mul_iInf_of_ne ha0 hatop]
        have ha_s_eq : a * s ^ (1 / p) = ENNReal.ofReal Kreal * L := by
          rw [hs_fin_rpow]
          dsimp [a, Kreal]
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ A1 * A2),
            ENNReal.ofReal_mul hA1pos.le]
          ring
        have hbound_F : ENNReal.ofReal |(∫ x : Pos, inner ℝ (F x) (g x) ∂(volume : Measure Pos))| ≤
            ENNReal.ofReal Kreal * trkA3_lp q g := by
          calc ENNReal.ofReal |(∫ x : Pos, inner ℝ (F x) (g x) ∂(volume : Measure Pos))|
              ≤ ⨅ (π : Measure (Pos × Pos))
                  (_ : π.map Prod.fst = η ∧ π.map Prod.snd = η'),
                  a * (∫⁻ z, c z.1 z.2 ∂π) ^ (1 / p) := hle_iInf
            _ = a * s ^ (1 / p) := hmul_iInf.symm
            _ = ENNReal.ofReal Kreal * L := ha_s_eq
            _ = ENNReal.ofReal Kreal * trkA3_lp q g := rfl
        rw [← hpair_eq g]
        exact hbound_F
    have hlp_Fb := trkA3_lp_le_of_smooth_pairing (p := p) hp hFb_meas hbF_nonneg
      hFb_bound hKreal_nonneg htest
    calc trkA3_lp p F
        = trkA3_lp p Fb := hFb_lp_eq.symm
      _ ≤ ENNReal.ofReal Kreal := hlp_Fb
      _ = ENNReal.ofReal (C * M ^ (1 - 1 / p)) * s ^ (1 / p) := by
          rw [hs_fin_rpow]
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C * M ^ (1 - 1 / p))]
          congr 1
          dsimp [Kreal]
          rw [hA1A2]

end VPFPChaos.Tracking.A3

#print axioms VPFPChaos.Tracking.A3.trkA3All_exact
