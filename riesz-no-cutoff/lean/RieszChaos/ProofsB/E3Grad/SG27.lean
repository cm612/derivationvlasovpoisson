module

public import RieszChaos.ProofsB.E3Grad.SG26

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
lemma integral_Pglob_mix_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 2 ≤ N)
    {Tau a : ℝ} (hTau : Tau ∈ softTimeInterval T0) (ha0 : 0 ≤ a) (haTau : a ≤ Tau)
    {Cp Csingle : ℝ} (hCp0 : 0 ≤ Cp) (hCsingle0 : 0 ≤ Csingle)
    (hgrad : ∀ u ∈ Set.Icc a Tau,
      gradL2 (vlasovMeasure f 0) (fun z z' => Pglob hb hΦ N Tau u z z') ≤
        Cp * (1 / softCutoffScale σ N) *
          min (Real.sqrt (Tau - u)) ((Tau - u) / Real.sqrt (softCutoffScale σ N)))
    (hrow : ∀ u ∈ Set.Icc a Tau,
      rowSupL2 (vlasovMeasure f 0) (fun z z' => Pglob hb hΦ N Tau u z z') ≤
        Csingle * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / softCutoffScale σ N))))
          ((Tau - u) / Real.sqrt (softCutoffScale σ N))) :
    ∫ u in a..Tau,
      ((1 + Real.log (1 / softCutoffScale σ N)) * rowSupL2 (vlasovMeasure f 0)
          (fun z z' => Pglob hb hΦ N Tau u z z') +
        gradL2 (vlasovMeasure f 0) (fun z z' => Pglob hb hΦ N Tau u z z')) ≤
      (Csingle * (6 * (1 + T0)) + Cp * T0) * (1 / softCutoffScale σ N) *
        min (Real.sqrt (Tau - a)) ((Tau - a) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hN1 : 1 ≤ N := by omega
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hL0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  let μ : Measure Phase := vlasovMeasure f 0
  let Q : ℝ → Phase → Phase → ℝ := fun u z z' => Pglob hb hΦ N Tau u z z'
  let δ : ℝ := Tau - a
  let mval : ℝ := min (Real.sqrt δ) (δ / Real.sqrt d)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr haTau
  have hδT : δ ≤ T0 := by dsimp [δ]; linarith [hTau.2, ha0]
  have hmval0 : 0 ≤ mval := by
    dsimp [mval]
    refine le_min (Real.sqrt_nonneg _) ?_
    positivity
  -- measurability / boundedness of rowSup and gradL2
  have hrowmeas : Measurable (fun u : ℝ => rowSupL2 μ (Q u)) := by
    have h := Pglob_rowSup_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
      hb hΦ hN1 Tau
    simpa [Q, μ] using h
  have hgradmeas : Measurable (fun u : ℝ => gradL2 μ (Q u)) := by
    have h := Pglob_gradL2_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
      hb hΦ hN1 hTau
    simpa [Q, μ] using h
  obtain ⟨Dglob, hDglob0, hDglob⟩ := Pglob_gradL2_le_global hb hΦ hN1 hTau
  let CRb : ℝ := Csingle * min (Real.sqrt (T0 * (1 + Real.log (1 / d))))
    (T0 / Real.sqrt d)
  have hCRb0 : 0 ≤ CRb := by
    dsimp [CRb]
    refine mul_nonneg hCsingle0 (le_min (Real.sqrt_nonneg _) ?_)
    positivity
  have hrowbdd_le : ∀ u ∈ Set.Icc a Tau, rowSupL2 μ (Q u) ≤ CRb := by
    intro u hu
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 hu.1, le_trans hu.2 hTau.2⟩
    have hu0 : 0 ≤ u := le_trans ha0 hu.1
    have hrowu : rowSupL2 μ (Q u) ≤
        Csingle * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
          ((Tau - u) / Real.sqrt d) := by
      have hPfun : (fun z z' => Pglob hb hΦ N Tau u z z') =
          fun z z' => m6CanonP hb hΦ N u Tau z z' := by
        funext z z'; exact Pglob_eq_on_soft hb hΦ huSoft z z'
      simpa [Q, μ, d, hPfun] using hrow u hu
    have hδle : Tau - u ≤ T0 := by linarith [hTau.2, hu0]
    have hmono := min_sqrt_div_monotone (d := d) hd0 (L := 1 + Real.log (1 / d))
      hL0 hδle
    calc rowSupL2 μ (Q u)
        ≤ Csingle * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) := hrowu
      _ ≤ Csingle * min (Real.sqrt (T0 * (1 + Real.log (1 / d))))
            (T0 / Real.sqrt d) := by
          refine mul_le_mul_of_nonneg_left hmono hCsingle0
      _ = CRb := rfl
  have hRowInt : IntervalIntegrable
      (fun u : ℝ => (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) volume a Tau := by
    obtain ⟨CPb, hCPb0, hCPbb⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
      (Φ := Φ) hb hΦ hN1 hTau
    let CQP : ℝ := CPb / d
    have hCQP0 : 0 ≤ CQP := div_nonneg hCPb0 hd0.le
    refine intervalIntegrable_of_aestronglyMeasurable_bound haTau
      (mul_nonneg hL0 hCRb0) (hrowmeas.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le haTau] at hu
    have huI : u ∈ Set.Icc a Tau := ⟨le_of_lt hu.1, hu.2⟩
    have h0 : 0 ≤ rowSupL2 μ (Q u) := by
      have hcont : Continuous (fun p : Phase × Phase => Q u p.1 p.2) := by
        have h := Pglob_contDiff_phase (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
          hb hΦ hN1 Tau u
        simpa [Q] using h.continuous
      refine rowSupL2_nonneg_of_abs_bound (μ := μ) (Q := Q u) hCQP0 hcont ?_
      intro z z'
      exact hCPbb u z z'
    rw [abs_of_nonneg (mul_nonneg hL0 h0)]
    exact mul_le_mul_of_nonneg_left (hrowbdd_le u huI) hL0
  have hGradInt : IntervalIntegrable (fun u : ℝ => gradL2 μ (Q u)) volume a Tau := by
    refine intervalIntegrable_of_aestronglyMeasurable_bound haTau hDglob0
      hgradmeas.aestronglyMeasurable ?_
    filter_upwards with u
    have h0 : 0 ≤ gradL2 μ (Q u) := Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    exact hDglob u
  -- row integral bound
  let g : ℝ → ℝ := fun v =>
    (1 + Real.log (1 / d)) *
      min (Real.sqrt (v * (1 + Real.log (1 / d)))) (v / Real.sqrt d)
  have hgcont : Continuous g := by
    dsimp [g]
    have h1 : Continuous (fun v : ℝ =>
        Real.sqrt (v * (1 + Real.log (1 / d)))) :=
      Real.continuous_sqrt.comp (continuous_id.mul continuous_const)
    have h2 : Continuous (fun v : ℝ => v / Real.sqrt d) :=
      continuous_id.div_const _
    exact continuous_const.mul (h1.min h2)
  have hRowBound :
      ∫ u in a..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) ≤
        Csingle * (6 * (1 + T0)) * (1 / d) * mval := by
    have hgint : IntervalIntegrable g volume a Tau := hgcont.intervalIntegrable a Tau
    have hpt : ∀ u ∈ Set.Icc a Tau,
        (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) ≤ Csingle * g (Tau - u) := by
      intro u hu
      have huSoft : u ∈ softTimeInterval T0 :=
        ⟨le_trans ha0 hu.1, le_trans hu.2 hTau.2⟩
      have hu0 : 0 ≤ u := le_trans ha0 hu.1
      have hrowu : rowSupL2 μ (Q u) ≤
          Csingle * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) := by
        have hPfun : (fun z z' => Pglob hb hΦ N Tau u z z') =
            fun z z' => m6CanonP hb hΦ N u Tau z z' := by
          funext z z'; exact Pglob_eq_on_soft hb hΦ huSoft z z'
        simpa [Q, μ, d, hPfun] using hrow u hu
      calc (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)
          ≤ (1 + Real.log (1 / d)) *
              (Csingle * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
                ((Tau - u) / Real.sqrt d)) :=
            mul_le_mul_of_nonneg_left hrowu hL0
        _ = Csingle * g (Tau - u) := by dsimp [g]; ring
    have hCrowg_int : IntervalIntegrable (fun u => Csingle * g (Tau - u)) volume a Tau := by
      have hshift : Continuous (fun u : ℝ => Csingle * g (Tau - u)) := by
        have hsub : Continuous (fun u : ℝ => Tau - u) := continuous_const.sub continuous_id
        exact continuous_const.mul (hgcont.comp hsub)
      exact hshift.intervalIntegrable a Tau
    have hmono := intervalIntegral.integral_mono_on haTau hRowInt hCrowg_int hpt
    have hshiftInt : (∫ u in a..Tau, Csingle * g (Tau - u)) =
        Csingle * ∫ v in (0 : ℝ)..(Tau - a), g v := by
      rw [intervalIntegral.integral_const_mul]
      have h := row_integral_shift_eq g a Tau
      rw [h]
    have hg_bound : ∫ v in (0 : ℝ)..(Tau - a), g v ≤
        (6 * (1 + T0)) * (1 / d) *
          min (Real.sqrt (Tau - a)) ((Tau - a) / Real.sqrt d) := by
      have hδa0 : 0 ≤ Tau - a := sub_nonneg.mpr haTau
      have hδaT : Tau - a ≤ T0 := by linarith [hTau.2, ha0]
      have hrowf := row_forcing_bound (T0 := T0) (d := d) (δ := Tau - a)
        hT0 hd0 hd1 hδa0 hδaT
      have hint_eq : ∫ v in (0 : ℝ)..(Tau - a), g v =
          (1 + Real.log (1 / d)) *
            ∫ v in (0 : ℝ)..(Tau - a),
              min (Real.sqrt (v * (1 + Real.log (1 / d)))) (v / Real.sqrt d) := by
        dsimp [g]
        rw [intervalIntegral.integral_const_mul]
      rw [hint_eq]
      exact hrowf
    have hminmono : min (Real.sqrt (Tau - a)) ((Tau - a) / Real.sqrt d) ≤ mval := by
      dsimp [mval, δ]
      rfl
    calc ∫ u in a..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)
        ≤ ∫ u in a..Tau, Csingle * g (Tau - u) := hmono
      _ = Csingle * ∫ v in (0 : ℝ)..(Tau - a), g v := hshiftInt
      _ ≤ Csingle * ((6 * (1 + T0)) * (1 / d) *
            min (Real.sqrt (Tau - a)) ((Tau - a) / Real.sqrt d)) := by
          refine mul_le_mul_of_nonneg_left hg_bound hCsingle0
      _ ≤ Csingle * ((6 * (1 + T0)) * (1 / d) * mval) := by
          refine mul_le_mul_of_nonneg_left ?_ hCsingle0
          have hfac0 : 0 ≤ (6 * (1 + T0)) * (1 / d) := by positivity
          exact mul_le_mul_of_nonneg_left hminmono hfac0
      _ = Csingle * (6 * (1 + T0)) * (1 / d) * mval := by ring
  -- gradient integral bound
  let gg : ℝ → ℝ := fun u => min (Real.sqrt (Tau - u)) ((Tau - u) / Real.sqrt d)
  have hggcont : Continuous gg := by
    dsimp [gg]
    have h1 : Continuous (fun u : ℝ => Real.sqrt (Tau - u)) :=
      Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun u : ℝ => (Tau - u) / Real.sqrt d) :=
      (continuous_const.sub continuous_id).div_const _
    exact h1.min h2
  have hGradBound : ∫ u in a..Tau, gradL2 μ (Q u) ≤ Cp * T0 * (1 / d) * mval := by
    have hggint : IntervalIntegrable gg volume a Tau := hggcont.intervalIntegrable a Tau
    have hconst : Continuous (fun u : ℝ => Cp * (1 / d) * gg u) :=
      continuous_const.mul hggcont
    have hRhsInt : IntervalIntegrable (fun u : ℝ => Cp * (1 / d) * gg u) volume a Tau :=
      hconst.intervalIntegrable a Tau
    have hpt : ∀ u ∈ Set.Icc a Tau, gradL2 μ (Q u) ≤ Cp * (1 / d) * gg u := by
      intro u hu
      have h := hgrad u hu
      simpa [Q, μ, gg, d] using h
    have hmono := intervalIntegral.integral_mono_on haTau hGradInt hRhsInt hpt
    have hconstInt : IntervalIntegrable (fun _ : ℝ => Cp * (1 / d) * mval) volume a Tau :=
      intervalIntegrable_const
    have hggle : ∀ u ∈ Set.Icc a Tau, gg u ≤ mval := by
      intro u hu
      dsimp [gg, mval, δ]
      exact min_sqrt_div_monotone' hd0 (by linarith [hu.1])
    have hggIntBound : ∫ u in a..Tau, gg u ≤ (Tau - a) * mval := by
      have hmono2 := intervalIntegral.integral_mono_on haTau hggint
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => mval) volume a Tau)
        hggle
      have hconstval : (∫ _u in a..Tau, mval) = (Tau - a) * mval := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      rwa [hconstval] at hmono2
    have hfac0 : 0 ≤ Cp * (1 / d) := by positivity
    have h1 : ∫ u in a..Tau, Cp * (1 / d) * gg u =
        Cp * (1 / d) * ∫ u in a..Tau, gg u := by
      rw [intervalIntegral.integral_const_mul]
    calc ∫ u in a..Tau, gradL2 μ (Q u)
        ≤ ∫ u in a..Tau, Cp * (1 / d) * gg u := hmono
      _ = Cp * (1 / d) * ∫ u in a..Tau, gg u := h1
      _ ≤ Cp * (1 / d) * ((Tau - a) * mval) :=
          mul_le_mul_of_nonneg_left hggIntBound hfac0
      _ ≤ Cp * (1 / d) * (T0 * mval) := by
          refine mul_le_mul_of_nonneg_left ?_ hfac0
          refine mul_le_mul_of_nonneg_right ?_ hmval0
          linarith [hTau.2, ha0]
      _ = Cp * T0 * (1 / d) * mval := by ring
  have hAddInt := intervalIntegral.integral_add hRowInt hGradInt
  calc ∫ u in a..Tau,
        ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u))
      = (∫ u in a..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
          ∫ u in a..Tau, gradL2 μ (Q u) := hAddInt
    _ ≤ Csingle * (6 * (1 + T0)) * (1 / d) * mval +
          Cp * T0 * (1 / d) * mval := add_le_add hRowBound hGradBound
    _ = (Csingle * (6 * (1 + T0)) + Cp * T0) * (1 / d) * mval := by ring
    _ = (Csingle * (6 * (1 + T0)) + Cp * T0) * (1 / softCutoffScale σ N) *
          min (Real.sqrt (Tau - a)) ((Tau - a) / Real.sqrt (softCutoffScale σ N)) := by
        dsimp [mval, δ, d]
