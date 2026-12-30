module

public import RieszChaos.ProofsB.CovarianceModulus.TwoEndpointPrimitive
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.ProofsB.SigmaReduction

/-!
# Uniform two-endpoint Hilbert--Schmidt modulus for the covariance defect

Uniform two-time propagator norm bound, and via `HSVolterra` and the cocycle
`U_{t,0} = U_{t,s} U_{s,0}` the modulus `covarianceDefect_modulus` on `[0,T]`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform two-endpoint Hilbert--Schmidt primitive bound for the linearised
generator, for any ordering of the endpoints. -/
theorem primitive_Tfam_HS_uniform2
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T,
        ∃ h : IsHilbertSchmidt (∫ r in s..t, D.Tfam r),
          hsNorm (∫ r in s..t, D.Tfam r) h ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC0, hC⟩ := primitive_Tfam_HS_uniform_ordered
    (f := f) (T := T) hbase hα hα2 D
  refine ⟨C, hC0, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hts
  · obtain ⟨h, hle⟩ := hC s hs t ht hst
    refine ⟨h, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle
  · obtain ⟨h, hle⟩ := hC t ht s hs hts
    let F : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
      ∫ r in t..s, D.Tfam r
    have hHSneg : IsHilbertSchmidt ((-1 : ℝ) • F) :=
      RieszChaos.isHilbertSchmidt_smul F h (-1)
    have hEq : (∫ r in s..t, D.Tfam r) = (-1 : ℝ) • F := by
      have hsymm := intervalIntegral.integral_symm (f := D.Tfam) (μ := volume) s t
      -- hsymm : ∫ x in t..s, ... = -∫ x in s..t, ...
      have : (∫ r in s..t, D.Tfam r) = -(∫ r in t..s, D.Tfam r) := by
        rw [hsymm, neg_neg]
      rw [this]
      change -(∫ r in t..s, D.Tfam r) = (-1 : ℝ) • (∫ r in t..s, D.Tfam r)
      exact (neg_one_smul ℝ (∫ r in t..s, D.Tfam r)).symm
    have hHS' : IsHilbertSchmidt (∫ r in s..t, D.Tfam r) := by
      rw [hEq]
      exact hHSneg
    refine ⟨hHS', ?_⟩
    have hcongr : hsNorm (∫ r in s..t, D.Tfam r) hHS' =
        hsNorm ((-1 : ℝ) • F) hHSneg :=
      hsNorm_congr_op hEq hHS' hHSneg
    rw [hcongr]
    have hsmul := sd_hsNorm_smul F h (-1)
    have habs : Real.sqrt |t - s| = Real.sqrt (s - t) := by
      congr 1
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hts)
    have hbound : |(-1 : ℝ)| * hsNorm F h ≤ C * Real.sqrt |t - s| := by
      rw [habs]
      simpa using hle
    calc hsNorm ((-1 : ℝ) • F) hHSneg
        = |(-1 : ℝ)| * hsNorm F h := hsmul
      _ ≤ C * Real.sqrt |t - s| := hbound

/-- Uniform operator-norm bound for the two-parameter linearised propagator
`U_{t,s}` on `profileTimeInterval T`, by scalar Grönwall in both time
directions. -/
theorem Ufam_two_time_opNorm_bound
    (D : LinearisedData α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, ‖D.Ufam t s‖ ≤ K := by
  obtain ⟨M, hM0, hM⟩ := Tfam_norm_bound D
  have hbound_vec : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
      ‖D.Ufam t s x‖ ≤ ‖x‖ * Real.exp (M * |t - s|) := by
    intro s hs t ht x
    rcases le_total s t with hst | hts
    · let g : ℝ → ℝ := fun u => ‖D.Ufam u s x‖
      have hInt : IntervalIntegrable (fun r => D.Tfam r (D.Ufam r s x)) volume s t :=
        D.propagator.integrable s hs t ht x
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt
        (Set.left_mem_uIcc (a := s) (b := t))
      rw [Set.uIcc_of_le hst] at hprim
      have hcont : ContinuousOn (fun u => D.Ufam u s x) (Set.Icc s t) :=
        ((continuousOn_const (c := x)).sub hprim).congr (fun u hu => by
          have hup : u ∈ profileTimeInterval T :=
            ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
          exact D.propagator.integral_eq s hs u hup x)
      have hgcont : ContinuousOn g (Set.Icc s t) := hcont.norm
      have hgnonneg : ∀ u ∈ Set.Icc s t, 0 ≤ g u := fun _ _ => norm_nonneg _
      have hstep : ∀ u ∈ Set.Icc s t, g u ≤ ‖x‖ + M * ∫ r in s..u, g r := by
        intro u hu
        have huprof : u ∈ profileTimeInterval T :=
          ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
        have hIu : IntervalIntegrable (fun r => D.Tfam r (D.Ufam r s x)) volume s u :=
          D.propagator.integrable s hs u huprof x
        have hIun : IntervalIntegrable (fun r => ‖D.Tfam r (D.Ufam r s x)‖) volume s u :=
          hIu.norm
        have hIg : IntervalIntegrable g volume s u :=
          (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
        have heq := D.propagator.integral_eq s hs u huprof x
        have h1 : g u ≤ ‖x‖ + ‖∫ r in s..u, D.Tfam r (D.Ufam r s x)‖ := by
          change ‖D.Ufam u s x‖ ≤ _
          rw [heq]
          simpa using norm_sub_le x (∫ r in s..u, D.Tfam r (D.Ufam r s x))
        have h2 : ‖∫ r in s..u, D.Tfam r (D.Ufam r s x)‖ ≤
            ∫ r in s..u, ‖D.Tfam r (D.Ufam r s x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.1
        have h3 : ∫ r in s..u, ‖D.Tfam r (D.Ufam r s x)‖ ≤ ∫ r in s..u, M * g r := by
          refine intervalIntegral.integral_mono_on hu.1 hIun (hIg.const_mul M) ?_
          intro r hr
          exact ((D.Tfam r).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right
              (hM r ⟨le_trans hs.1 hr.1, le_trans (hr.2.trans hu.2) ht.2⟩) (norm_nonneg _))
        have h4 : ∫ r in s..u, M * g r = M * ∫ r in s..u, g r :=
          intervalIntegral.integral_const_mul _ _
        calc g u ≤ ‖x‖ + ‖∫ r in s..u, D.Tfam r (D.Ufam r s x)‖ := h1
          _ ≤ ‖x‖ + ∫ r in s..u, ‖D.Tfam r (D.Ufam r s x)‖ := by linarith
          _ ≤ ‖x‖ + ∫ r in s..u, M * g r := by linarith
          _ = ‖x‖ + M * ∫ r in s..u, g r := by rw [h4]
      have hgron := hsvolterra_integral_gronwall_bound (g := g) (a := s) (b := t)
        (A := ‖x‖) (K := M) hst hM0 hgcont hgnonneg hstep
      have hgeom := hgron t ⟨hst, le_rfl⟩
      have habs : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
      simpa [g, habs] using hgeom
    · let g : ℝ → ℝ := fun u => ‖D.Ufam u s x‖
      have hInt : IntervalIntegrable (fun r => D.Tfam r (D.Ufam r s x)) volume t s :=
        (D.propagator.integrable s hs t ht x).symm
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt
        (Set.right_mem_uIcc (a := t) (b := s))
      rw [Set.uIcc_of_le hts] at hprim
      have hcont : ContinuousOn (fun u => D.Ufam u s x) (Set.Icc t s) :=
        ((continuousOn_const (c := x)).sub hprim).congr (fun u hu => by
          have hup : u ∈ profileTimeInterval T :=
            ⟨le_trans ht.1 hu.1, le_trans hu.2 hs.2⟩
          exact D.propagator.integral_eq s hs u hup x)
      have hgcont : ContinuousOn g (Set.Icc t s) := hcont.norm
      have hback : ∀ u ∈ Set.Icc t s, g u ≤ ‖x‖ + M * ∫ r in u..s, g r := by
        intro u hu
        have huprof : u ∈ profileTimeInterval T :=
          ⟨le_trans ht.1 hu.1, le_trans hu.2 hs.2⟩
        have hIu : IntervalIntegrable (fun r => D.Tfam r (D.Ufam r s x)) volume u s :=
          (D.propagator.integrable s hs u huprof x).symm
        have hIun : IntervalIntegrable (fun r => ‖D.Tfam r (D.Ufam r s x)‖) volume u s :=
          hIu.norm
        have hIg : IntervalIntegrable g volume u s :=
          (hgcont.mono (fun r (hr : r ∈ Set.Icc u s) =>
            ⟨le_trans hu.1 hr.1, hr.2⟩)).intervalIntegrable_of_Icc hu.2
        have heq := D.propagator.integral_eq s hs u huprof x
        have hrev : (∫ r in s..u, D.Tfam r (D.Ufam r s x)) =
            - (∫ r in u..s, D.Tfam r (D.Ufam r s x)) :=
          intervalIntegral.integral_symm (f := fun r => D.Tfam r (D.Ufam r s x)) (μ := volume) u s
        have h1 : g u ≤ ‖x‖ + ‖∫ r in u..s, D.Tfam r (D.Ufam r s x)‖ := by
          change ‖D.Ufam u s x‖ ≤ _
          rw [heq, hrev, sub_neg_eq_add]
          simpa using norm_add_le x (∫ r in u..s, D.Tfam r (D.Ufam r s x))
        have h2 : ‖∫ r in u..s, D.Tfam r (D.Ufam r s x)‖ ≤
            ∫ r in u..s, ‖D.Tfam r (D.Ufam r s x)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.2
        have h3 : ∫ r in u..s, ‖D.Tfam r (D.Ufam r s x)‖ ≤ ∫ r in u..s, M * g r := by
          refine intervalIntegral.integral_mono_on hu.2 hIun (hIg.const_mul M) ?_
          intro r hr
          exact ((D.Tfam r).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right
              (hM r ⟨le_trans ht.1 (le_trans hu.1 hr.1), hr.2.trans hs.2⟩) (norm_nonneg _))
        have h4 : ∫ r in u..s, M * g r = M * ∫ r in u..s, g r :=
          intervalIntegral.integral_const_mul _ _
        calc g u ≤ ‖x‖ + ‖∫ r in u..s, D.Tfam r (D.Ufam r s x)‖ := h1
          _ ≤ ‖x‖ + ∫ r in u..s, ‖D.Tfam r (D.Ufam r s x)‖ := by linarith
          _ ≤ ‖x‖ + ∫ r in u..s, M * g r := by linarith
          _ = ‖x‖ + M * ∫ r in u..s, g r := by rw [h4]
      let h : ℝ → ℝ := fun v => g (s - v)
      have hhcont : ContinuousOn h (Set.Icc 0 (s - t)) := by
        have hmap : ContinuousOn (fun v : ℝ => s - v) (Set.Icc 0 (s - t)) :=
          (continuous_const.sub continuous_id).continuousOn
        exact hgcont.comp hmap (fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      have hhnonneg : ∀ v ∈ Set.Icc 0 (s - t), 0 ≤ h v := fun _ _ => norm_nonneg _
      have hstep_h : ∀ v ∈ Set.Icc 0 (s - t), h v ≤ ‖x‖ + M * ∫ w in 0..v, h w := by
        intro v hv
        have hu : s - v ∈ Set.Icc t s := ⟨by linarith [hv.2], by linarith [hv.1]⟩
        have hbu := hback (s - v) hu
        have hsub : ∫ r in s - v..s, g r = ∫ w in 0..v, h w := by
          have hcomp := intervalIntegral.integral_comp_sub_left
            (f := g) (a := (0 : ℝ)) (b := v) s
          simpa only [h, sub_zero] using hcomp.symm
        change g (s - v) ≤ ‖x‖ + M * ∫ w in 0..v, h w
        rw [← hsub]
        exact hbu
      have hgron := hsvolterra_integral_gronwall_bound (g := h) (a := (0 : ℝ)) (b := s - t)
        (A := ‖x‖) (K := M) (by linarith) hM0 hhcont hhnonneg hstep_h
      have hgeom := hgron (s - t) ⟨by linarith, le_rfl⟩
      have hh_eq : h (s - t) = g t := by
        dsimp [h]
        congr 1
        ring
      have hval : s - t = |t - s| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      rw [sub_zero] at hgeom
      rw [hh_eq, hval] at hgeom
      exact hgeom
  refine ⟨Real.exp (M * (T + 1)), (Real.exp_pos _).le, fun s hs t ht => ?_⟩
  have hsT : |t - s| ≤ T + 1 := by
    have h1 := hs.1
    have h2 := hs.2
    have h3 := ht.1
    have h4 := ht.2
    rw [abs_le]
    constructor <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (fun x => ?_)
  have h := hbound_vec s hs t ht x
  calc ‖D.Ufam t s x‖ ≤ ‖x‖ * Real.exp (M * |t - s|) := h
    _ ≤ ‖x‖ * Real.exp (M * (T + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hM0)
    _ = Real.exp (M * (T + 1)) * ‖x‖ := by ring


/-- Ordered two-endpoint Hilbert--Schmidt modulus for the covariance defect. -/
theorem covarianceDefect_modulus_ordered
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, s ≤ t →
        ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
          hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * Real.sqrt (t - s) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  obtain ⟨Cp, hCp0, hCp⟩ := primitive_Tfam_HS_uniform2
    (f := f) (T := T) hbase hα hα2 D
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound (T := T) D
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_two_time_opNorm_bound (f := f) (T := T) D
  let C1 : ℝ := Real.sqrt 2 * Cp * Real.exp (MT ^ 2 * (T + 1) ^ 2)
  have hC10 : 0 ≤ C1 := by
    have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.exp (MT ^ 2 * (T + 1) ^ 2) := (Real.exp_pos _).le
    positivity
  let C : ℝ := C1 * (MU + 1) * MU ^ 2
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ MU + 1 := by linarith
    positivity
  refine ⟨C, hC0, fun s hs t ht hst => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hI : Set.Icc s t ⊆ profileTimeInterval T := fun r hr =>
    ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
  have hFB : ∀ u ∈ Set.Icc s t,
      ∃ h : IsHilbertSchmidt (∫ r in s..u, D.Tfam r),
        hsNorm (∫ r in s..u, D.Tfam r) h ≤ Cp * Real.sqrt (t - s) := by
    intro u hu
    have huprof : u ∈ profileTimeInterval T := hI hu
    obtain ⟨h, hle⟩ := hCp s hs u huprof
    have hle' : hsNorm (∫ r in s..u, D.Tfam r) h ≤ Cp * Real.sqrt (u - s) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hu.1)] using hle
    refine ⟨h, hle'.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hCp0
    exact Real.sqrt_le_sqrt (by linarith [hu.2])
  obtain ⟨hW, hWle⟩ := hsvolterra_isLinearisedPropagator_sub_one
    (μ := vlasovMeasure f 0) (S := profileTimeInterval T) (u := s) (v := t)
    hst hI D.propagator (D.T_continuous.mono hI)
    (fun r hr => hMT r (hI hr))
    (mul_nonneg hCp0 (Real.sqrt_nonneg _)) hFB
  have hWbound : hsNorm (D.Ufam t s - 1) hW ≤ C1 * Real.sqrt (t - s) := by
    have htsT : t - s ≤ T + 1 := by
      have h1 := ht.2
      have h2 := hs.1
      linarith
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hsq : (t - s) ^ 2 ≤ (T + 1) ^ 2 :=
      pow_le_pow_left₀ hts0 htsT 2
    have hexp : Real.exp (MT ^ 2 * (t - s) ^ 2) ≤
        Real.exp (MT ^ 2 * (T + 1) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq (sq_nonneg MT))
    have hfac : 0 ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) := by
      have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
      positivity
    calc hsNorm (D.Ufam t s - 1) hW
        ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) *
            Real.exp (MT ^ 2 * (t - s) ^ 2) := hWle
      _ ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) *
            Real.exp (MT ^ 2 * (T + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp hfac
      _ = C1 * Real.sqrt (t - s) := by
          dsimp [C1]
          ring
  let W : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    D.Ufam t s
  let Us : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    D.Ufam s 0
  have hUt : D.Ufam t 0 = W ∘L Us :=
    (D.propagator.composition t ht s hs 0 h0).symm
  let Wm : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    W - 1
  have hWm : IsHilbertSchmidt Wm := hW
  have hWmAdj : (Wm)† = (W)† - 1 := by
    change ContinuousLinearMap.adjoint (W - 1) = ContinuousLinearMap.adjoint W - 1
    simp
  have hWid : (Wm)† ∘L W + Wm = (W)† ∘L W - 1 := by
    rw [hWmAdj]
    ext x
    simp [Wm]
  let Eop : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    (Wm)† ∘L W + Wm
  have hAdjW : IsHilbertSchmidt ((Wm)†) :=
    ps_isHilbertSchmidt_adjoint Wm hWm
  have hleft : IsHilbertSchmidt ((Wm)† ∘L W) :=
    (isHilbertSchmidt_comp_bounded_right ((Wm)†) W hAdjW).1
  have hEop : IsHilbertSchmidt Eop :=
    ps_isHilbertSchmidt_add ((Wm)† ∘L W) Wm hleft hWm
  have hWnorm : ‖W‖ ≤ MU := hMU s hs t ht
  have hWbound' : hsNorm Wm hWm ≤ C1 * Real.sqrt (t - s) := by
    simpa [Wm, W] using hWbound
  have hEopNorm : hsNorm Eop hEop ≤ (MU + 1) * (C1 * Real.sqrt (t - s)) := by
    have h1 := hsNorm_add_le hleft hWm hEop
    have h2 : hsNorm ((Wm)† ∘L W) hleft ≤ ‖W‖ * hsNorm ((Wm)†) hAdjW :=
      hsNorm_comp_right_le hAdjW hleft
    have h3 : hsNorm ((Wm)†) hAdjW = hsNorm Wm hWm :=
      hsNorm_adjoint_eq Wm hWm
    have hWle' : ‖W‖ * hsNorm Wm hWm ≤ MU * (C1 * Real.sqrt (t - s)) := by
      refine mul_le_mul hWnorm hWbound' (hsNorm_nonneg _ _) hMU0
    calc hsNorm Eop hEop
        ≤ hsNorm ((Wm)† ∘L W) hleft + hsNorm Wm hWm := h1
      _ ≤ ‖W‖ * hsNorm ((Wm)†) hAdjW + hsNorm Wm hWm :=
          add_le_add h2 le_rfl
      _ = ‖W‖ * hsNorm Wm hWm + hsNorm Wm hWm := by rw [h3]
      _ ≤ MU * (C1 * Real.sqrt (t - s)) + C1 * Real.sqrt (t - s) := by
          linarith
      _ = (MU + 1) * (C1 * Real.sqrt (t - s)) := by ring
  have hL : IsHilbertSchmidt ((Us)† ∘L Eop) :=
    (isHilbertSchmidt_comp_bounded_left ((Us)†) Eop hEop).1
  have hR : IsHilbertSchmidt (((Us)† ∘L Eop) ∘L Us) :=
    (isHilbertSchmidt_comp_bounded_right ((Us)† ∘L Eop) Us hL).1
  have hdiff : A_t D.Ufam t - A_t D.Ufam s = ((Us)† ∘L Eop) ∘L Us := by
    simp only [A_t, U_t, hUt, Eop, W, Us, ContinuousLinearMap.adjoint_comp, hWid]
    ext x
    simp
  have hUs0 : ‖Us‖ ≤ MU := hMU 0 h0 s hs
  have hRnorm : hsNorm (((Us)† ∘L Eop) ∘L Us) hR ≤ C * Real.sqrt (t - s) := by
    have h1 : hsNorm (((Us)† ∘L Eop) ∘L Us) hR ≤ ‖Us‖ * hsNorm ((Us)† ∘L Eop) hL :=
      hsNorm_comp_right_le hL hR
    have h2 : hsNorm ((Us)† ∘L Eop) hL ≤ ‖((Us)†)‖ * hsNorm Eop hEop :=
      hsNorm_comp_left_le hEop hL
    have h3 : ‖((Us)†)‖ = ‖Us‖ := norm_adjoint_eq' Us
    have hEop0 : 0 ≤ hsNorm Eop hEop := hsNorm_nonneg _ _
    have hstep : ‖Us‖ * (‖Us‖ * hsNorm Eop hEop) ≤
        MU * (MU * ((MU + 1) * (C1 * Real.sqrt (t - s)))) := by
      have hinner : ‖Us‖ * hsNorm Eop hEop ≤
          MU * ((MU + 1) * (C1 * Real.sqrt (t - s))) :=
        mul_le_mul hUs0 hEopNorm hEop0 hMU0
      exact mul_le_mul hUs0 hinner (mul_nonneg (norm_nonneg Us) hEop0) hMU0
    calc hsNorm (((Us)† ∘L Eop) ∘L Us) hR
        ≤ ‖Us‖ * hsNorm ((Us)† ∘L Eop) hL := h1
      _ ≤ ‖Us‖ * (‖((Us)†)‖ * hsNorm Eop hEop) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg Us)
      _ = ‖Us‖ * (‖Us‖ * hsNorm Eop hEop) := by rw [h3]
      _ ≤ MU * (MU * ((MU + 1) * (C1 * Real.sqrt (t - s)))) := hstep
      _ = C * Real.sqrt (t - s) := by
          dsimp [C]
          ring
  have hHS : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s) := by
    rw [hdiff]
    exact hR
  refine ⟨hHS, ?_⟩
  have hEqnorm : hsNorm (A_t D.Ufam t - A_t D.Ufam s) hHS =
      hsNorm (((Us)† ∘L Eop) ∘L Us) hR :=
    hsNorm_congr_op hdiff hHS hR
  rw [hEqnorm]
  exact hRnorm

/-- Uniform two-endpoint Hilbert--Schmidt modulus for the covariance defect
`A_t D.Ufam t - A_t D.Ufam s` on `[0,T]`. -/
theorem covarianceDefect_modulus
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
          hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC0, hC⟩ := covarianceDefect_modulus_ordered
    (f := f) (T := T) hα1 hαmax hbase D
  refine ⟨C, hC0, fun s hs t ht => ?_⟩
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have htP : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  rcases le_total s t with hst | hts
  · obtain ⟨h, hle⟩ := hC s hsP t htP hst
    refine ⟨h, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle
  · obtain ⟨h, hle⟩ := hC t htP s hsP hts
    let X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
      A_t D.Ufam s - A_t D.Ufam t
    have hHSneg : IsHilbertSchmidt ((-1 : ℝ) • X) :=
      RieszChaos.isHilbertSchmidt_smul X h (-1)
    have hEq : A_t D.Ufam t - A_t D.Ufam s = (-1 : ℝ) • X := by
      change A_t D.Ufam t - A_t D.Ufam s =
        (-1 : ℝ) • (A_t D.Ufam s - A_t D.Ufam t)
      rw [neg_one_smul]
      abel
    have hHS' : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s) := by
      rw [hEq]
      exact hHSneg
    refine ⟨hHS', ?_⟩
    have hcongr : hsNorm (A_t D.Ufam t - A_t D.Ufam s) hHS' =
        hsNorm ((-1 : ℝ) • X) hHSneg :=
      hsNorm_congr_op hEq hHS' hHSneg
    rw [hcongr]
    have hsmul := sd_hsNorm_smul X h (-1)
    have habs : Real.sqrt |t - s| = Real.sqrt (s - t) := by
      congr 1
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hts)
    have hbound : |(-1 : ℝ)| * hsNorm X h ≤ C * Real.sqrt |t - s| := by
      rw [habs]
      simpa using hle
    calc hsNorm ((-1 : ℝ) • X) hHSneg
        = |(-1 : ℝ)| * hsNorm X h := hsmul
      _ ≤ C * Real.sqrt |t - s| := hbound

/-- Exponent-notation form of `covarianceDefect_modulus` with `|t - s|^{1/2}`. -/
theorem covarianceDefect_modulus_rpow
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
          hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * (|t - s|) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := covarianceDefect_modulus (f := f) (T := T) hα1 hαmax hbase D
  refine ⟨C, hC0, fun s hs t ht => ?_⟩
  obtain ⟨h, hle⟩ := hC s hs t ht
  refine ⟨h, ?_⟩
  simpa [Real.sqrt_eq_rpow] using hle


end RieszChaos.ProofsB
