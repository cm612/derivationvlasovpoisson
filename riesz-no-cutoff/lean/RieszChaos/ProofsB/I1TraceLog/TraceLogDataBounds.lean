module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.ClosingTerms
public import RieszChaos.ProofsB.EqUClosing
public import RieszChaos.ProofsB.EqUAssembly
public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.ProofsB.SigmaReduction
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb

/-!
# Uniform propagator, spectral gap and Hilbert–Schmidt bounds for `LinearisedData`

Elementary uniform bounds on the propagator `D.Ufam` and the covariance defect
`A_t = (D.Ufam t 0)† ∘L D.Ufam t 0 - 1` on `[0,T]`, obtained from the linearised
data interface alone:

* operator-norm bounds for `U_{t,s}`, including the inverse `U_{0,s}`;
* norm continuity of `s ↦ U_{s,0}` and `s ↦ U_{0,s}`;
* a uniform spectral gap `c ≤ 1 + λ` for every spectral resolution of `A_t`;
* a uniform Hilbert–Schmidt bound for `A_t`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.ProofsB

universe u

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Strong continuity of `s ↦ U_{s,0} x` on the profile interval, from the
forward integral equation. -/
lemma U_forward_continuousOn_apply (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- Uniform operator-norm bound for `U_{s,0}` on the profile interval
(scalar Grönwall on the forward integral equation). -/
lemma U_forward_norm_bound (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound D
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T :=
    ⟨by linarith [hbase.hT], le_rfl⟩
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have hsp : s ∈ profileTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) :=
      (U_forward_continuousOn_apply D hmem x).norm
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
        g u ≤ ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ profileTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, MT * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
        intro r hr
        exact (D.Tfam r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hMT r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, MT * g r := by linarith
        _ = ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T + 1) (A := ‖x‖) (K := MT)
      (by linarith [hbase.hT]) hMT0 hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (MT * s) := hs'
      _ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hMT0)
  refine ⟨Real.exp (MT * (T + 1)), (Real.exp_pos _).le, fun s hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s (by exact ⟨hs.1, hs.2⟩)
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := h
    _ = Real.exp (MT * (T + 1)) * ‖x‖ := by ring

/-- Norm Lipschitz continuity of `s ↦ U_{s,0}` on the profile interval. -/
lemma U_forward_norm_lipschitz (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.Ufam s 0 - D.Ufam u 0‖ ≤ L * |s - u| := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound D
  obtain ⟨MU, hMU0, hMU⟩ := U_forward_norm_bound hbase D
  refine ⟨MT * MU, mul_nonneg hMT0 hMU0, fun s hs u hu => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hkey : ∀ a ∈ profileTimeInterval T, ∀ b ∈ profileTimeInterval T, a ≤ b →
      ‖D.Ufam b 0 - D.Ufam a 0‖ ≤ MT * MU * (b - a) := by
    intro a ha b hb hab
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
    have hInta : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 a :=
      D.propagator.integrable 0 h0 a ha x
    have hIntb : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 b :=
      D.propagator.integrable 0 h0 b hb x
    have heq : D.Ufam b 0 x - D.Ufam a 0 x =
        -(∫ r in a..b, D.Tfam r (D.Ufam r 0 x)) := by
      have hb' := D.propagator.integral_eq 0 h0 b hb x
      have ha' := D.propagator.integral_eq 0 h0 a ha x
      have hsub := intervalIntegral.integral_interval_sub_left hIntb hInta
      rw [hb', ha', ← hsub]
      abel
    have hle : ‖D.Ufam b 0 x - D.Ufam a 0 x‖ ≤ (MT * MU) * |b - a| * ‖x‖ := by
      rw [heq, norm_neg]
      have hbound : ∀ r ∈ Set.uIoc a b,
          ‖D.Tfam r (D.Ufam r 0 x)‖ ≤ (MT * MU) * ‖x‖ := by
        intro r hr
        rw [Set.uIoc_of_le hab] at hr
        have hrprof : r ∈ profileTimeInterval T :=
          ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
        calc ‖D.Tfam r (D.Ufam r 0 x)‖ ≤ ‖D.Tfam r‖ * ‖D.Ufam r 0 x‖ :=
              (D.Tfam r).le_opNorm _
          _ ≤ MT * (MU * ‖x‖) := by
              refine mul_le_mul (hMT r hrprof) ?_ (norm_nonneg _) hMT0
              exact (D.Ufam r 0).le_opNorm x |>.trans
                (mul_le_mul_of_nonneg_right (hMU r hrprof) (norm_nonneg x))
          _ = (MT * MU) * ‖x‖ := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      calc ‖∫ r in a..b, D.Tfam r (D.Ufam r 0 x)‖
          ≤ ((MT * MU) * ‖x‖) * |b - a| := hint
        _ = (MT * MU) * |b - a| * ‖x‖ := by ring
    calc ‖(D.Ufam b 0 - D.Ufam a 0) x‖
        = ‖D.Ufam b 0 x - D.Ufam a 0 x‖ := rfl
      _ ≤ (MT * MU) * |b - a| * ‖x‖ := hle
      _ = MT * MU * (b - a) * ‖x‖ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_total s u with hsu | hus
  · have hb := hkey s hs u hu hsu
    have habs : |s - u| = u - s := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsu)]
    rw [habs, norm_sub_rev]
    exact hb
  · have hb := hkey u hu s hs hus
    have habs : |s - u| = s - u := abs_of_nonneg (sub_nonneg.mpr hus)
    rw [habs]
    exact hb

/-- Norm continuity of `s ↦ U_{s,0}` on the profile interval. -/
lemma U_forward_continuousOn (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0) (profileTimeInterval T) := by
  obtain ⟨L, hL0, hLip⟩ := U_forward_norm_lipschitz hbase D
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / (L + 1), by positivity, fun u hu hdist => ?_⟩
  have h1 := hLip s hs u hu
  have hL1 : 0 < L + 1 := by linarith
  have hdist' : |s - u| < ε / (L + 1) := by
    rw [Real.dist_eq] at hdist
    simpa [abs_sub_comm] using hdist
  calc dist (D.Ufam u 0) (D.Ufam s 0)
      = ‖D.Ufam u 0 - D.Ufam s 0‖ := dist_eq_norm _ _
    _ = ‖D.Ufam s 0 - D.Ufam u 0‖ := norm_sub_rev _ _
    _ ≤ L * |s - u| := h1
    _ ≤ (L + 1) * |s - u| := by nlinarith [abs_nonneg (s - u)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist' hL1
    _ = ε := by field_simp

/-- Norm continuity of the inverse family `s ↦ U_{0,s}` on the profile
interval, via continuity of ring inversion on the unit group. -/
lemma U_backward_continuousOn (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ContinuousOn (fun s : ℝ => D.Ufam 0 s) (profileTimeInterval T) := by
  have hf : ContinuousOn (fun s : ℝ => D.Ufam s 0) (profileTimeInterval T) :=
    U_forward_continuousOn hbase D
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv : ∀ s ∈ profileTimeInterval T,
      Ring.inverse (D.Ufam s 0) = D.Ufam 0 s := by
    intro s hs
    have hpinv := D.propagator.inverse h0 hs
    let u : (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))ˣ :=
      ⟨D.Ufam s 0, D.Ufam 0 s, hpinv.1, hpinv.2⟩
    have hu := Ring.inverse_unit u
    exact hu
  have hcont_inv : ContinuousOn (fun s : ℝ => Ring.inverse (D.Ufam s 0))
      (profileTimeInterval T) := by
    intro s hs
    have hpinv := D.propagator.inverse h0 hs
    let u : (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))ˣ :=
      ⟨D.Ufam s 0, D.Ufam 0 s, hpinv.1, hpinv.2⟩
    have hca : ContinuousAt Ring.inverse (D.Ufam s 0) :=
      NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp_continuousWithinAt (f := fun r : ℝ => D.Ufam r 0)
      (x := s) hca (hf s hs)
  exact hcont_inv.congr (fun s hs => (hinv s hs).symm)

/-- Uniform operator-norm bound for the inverse propagator `U_{0,s}`. -/
lemma U_backward_norm_bound (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam 0 s‖ ≤ N := by
  have hcont : ContinuousOn (fun s : ℝ => D.Ufam 0 s) (Set.Icc (0 : ℝ) (T + 1)) :=
    U_backward_continuousOn hbase D
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC s hs).trans (le_max_left _ _)

/-- Uniform operator-norm bound for all two-parameter propagators `U_{s,t}` on
the profile interval. -/
lemma U_general_norm_bound (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ‖D.Ufam s t‖ ≤ N := by
  obtain ⟨MU, hMU0, hMU⟩ := U_forward_norm_bound hbase D
  obtain ⟨N0, hN00, hN0⟩ := U_backward_norm_bound hbase D
  refine ⟨MU * N0, mul_nonneg hMU0 hN00, fun s hs t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hcomp : D.Ufam s t = D.Ufam s 0 ∘L D.Ufam 0 t :=
    (D.propagator.composition s hs 0 h0 t ht).symm
  calc ‖D.Ufam s t‖ = ‖D.Ufam s 0 ∘L D.Ufam 0 t‖ := by rw [hcomp]
    _ ≤ ‖D.Ufam s 0‖ * ‖D.Ufam 0 t‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ MU * N0 := mul_le_mul (hMU s hs) (hN0 t ht) (norm_nonneg _) hMU0

end PropagatorBounds

section SpectralGapAndHS

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform spectral gap `c ≤ 1 + λ` for the covariance defect `A_t`,
quantified over all `x` in the space. -/
lemma spectral_gap_uniform (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
        c * ‖x‖ ^ 2 ≤ ⟪(1 + A_t D.Ufam t) x, x⟫_ℝ := by
  obtain ⟨N, hN0, hN⟩ := U_backward_norm_bound hbase D
  have hmaxpos : 0 < max N 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := (1 / (max N 1)) ^ 2
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, fun t ht x => ?_⟩
  have htprof : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv := D.propagator.inverse h0 htprof
  have hright : D.Ufam 0 t (D.Ufam t 0 x) = x := by
    have h := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => L x) hinv.2
    simpa using h
  have hnormx : ‖x‖ ≤ N * ‖D.Ufam t 0 x‖ := by
    calc ‖x‖ = ‖D.Ufam 0 t (D.Ufam t 0 x)‖ := by rw [hright]
      _ ≤ ‖D.Ufam 0 t‖ * ‖D.Ufam t 0 x‖ := (D.Ufam 0 t).le_opNorm _
      _ ≤ N * ‖D.Ufam t 0 x‖ :=
          mul_le_mul_of_nonneg_right (hN t htprof) (norm_nonneg _)
  have hxle : ‖x‖ ≤ max N 1 * ‖D.Ufam t 0 x‖ := by
    have hNle : N ≤ max N 1 := le_max_left _ _
    have := mul_le_mul_of_nonneg_right hNle (norm_nonneg (D.Ufam t 0 x))
    linarith
  have hquad : ⟪(1 + A_t D.Ufam t) x, x⟫_ℝ = ‖D.Ufam t 0 x‖ ^ 2 := by
    rw [ps_one_add_A_t_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left (D.Ufam t 0) x ((D.Ufam t 0) x),
      real_inner_self_eq_norm_sq]
  rw [hquad]
  have hsq : ‖x‖ ^ 2 ≤ (max N 1) ^ 2 * ‖D.Ufam t 0 x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg x) hxle 2
    calc ‖x‖ ^ 2 ≤ (max N 1 * ‖D.Ufam t 0 x‖) ^ 2 := this
      _ = (max N 1) ^ 2 * ‖D.Ufam t 0 x‖ ^ 2 := by ring
  calc c * ‖x‖ ^ 2 = (1 / (max N 1)) ^ 2 * ‖x‖ ^ 2 := rfl
    _ ≤ (1 / (max N 1)) ^ 2 * ((max N 1) ^ 2 * ‖D.Ufam t 0 x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = ‖D.Ufam t 0 x‖ ^ 2 := by
        field_simp

/-- Every spectral resolution of `A_t` has eigenvalues above `c - 1`. -/
lemma spectral_gap_resolution {A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0)}
    (res : HasSpectralResolution A) {c : ℝ}
    (hgap : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪(1 + A) x, x⟫_ℝ) (i : res.ι) :
    c ≤ 1 + res.lam i := by
  have hb : ‖res.b i‖ = 1 := res.b.orthonormal.1 i
  have hin : ⟪(1 + A) (res.b i), res.b i⟫_ℝ = 1 + res.lam i := by
    have hnorm : ⟪res.b i, res.b i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hb]
      norm_num
    have hAin : ⟪A (res.b i), res.b i⟫_ℝ = res.lam i := by
      rw [res.eigen i, real_inner_smul_left, hnorm, mul_one]
    have h1 : (1 + A) (res.b i) = res.b i + A (res.b i) := rfl
    rw [h1, inner_add_left, hnorm, hAin, add_comm]
  have h := hgap (res.b i)
  rw [hin, hb] at h
  simpa using h

/-- Uniform Hilbert–Schmidt bound for the covariance defect `A_t` on `[0,T]`,
from the uniform shell estimate on the full profile interval `[0,T+1]`. -/
lemma hsNorm_A_uniform_bound
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∃ h : IsHilbertSchmidt (A_t D.Ufam t), hsNorm (A_t D.Ufam t) h ≤ K := by
  classical
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  have hTfull : (T + 1 : ℝ) ∈ profileTimeInterval T :=
    ⟨by linarith [hbase.hT], le_rfl⟩
  obtain ⟨C, hC0, hFBfull⟩ : ShellHSBound D (T + 1) :=
    shellHSBound_of_kernel hbase hα D hTfull
      (shellKernelBound_closed hbase hα hα2 D hTfull)
      (shellJointIntegrability_of_frame hbase hα D hTfull)
  obtain ⟨M, hM0, hM⟩ := Tfam_norm_bound D
  let KW : ℝ := Real.sqrt 2 * (C * Real.sqrt T) * Real.exp (M ^ 2 * T ^ 2)
  have hKW0 : 0 ≤ KW := by positivity
  refine ⟨KW ^ 2 + 2 * KW, by positivity, fun t ht => ?_⟩
  have htprof : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  have hsub : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨hr.1, by linarith [hr.2, ht.2, hbase.hT]⟩
  have hFBt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, D.Tfam r),
        hsNorm (∫ r in (0 : ℝ)..s, D.Tfam r) h ≤ C * Real.sqrt s := by
    intro s hs
    exact hFBfull s ⟨hs.1, by linarith [hs.2, ht.2, hbase.hT]⟩
  obtain ⟨hW, hWbound⟩ := hsvolterra_isLinearisedPropagator_sub_one_sqrt
    (μ := vlasovMeasure f 0) ht.1 hsub D.propagator (D.T_continuous.mono hsub)
    (fun r hr => hM r (hsub hr)) hC0 hFBt
  have hWle : hsNorm (D.Ufam t 0 - 1) hW ≤ KW := by
    refine hWbound.trans ?_
    have hsqrt : Real.sqrt t ≤ Real.sqrt T := Real.sqrt_le_sqrt ht.2
    have hexp : Real.exp (M ^ 2 * t ^ 2) ≤ Real.exp (M ^ 2 * T ^ 2) := by
      apply Real.exp_le_exp.mpr
      have htsq : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      exact mul_le_mul_of_nonneg_left htsq (sq_nonneg M)
    have h1 : C * Real.sqrt t ≤ C * Real.sqrt T :=
      mul_le_mul_of_nonneg_left hsqrt hC0
    have h2 : Real.sqrt 2 * (C * Real.sqrt t) ≤
        Real.sqrt 2 * (C * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    exact mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity)
  let W : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) := D.Ufam t 0 - 1
  have hW' : IsHilbertSchmidt W := hW
  have hWle' : hsNorm W hW' ≤ KW := hWle
  have hUeq : D.Ufam t 0 = 1 + W := by simp [W]
  have hAeq : A_t D.Ufam t = W + W† + W† ∘L W := by
    unfold A_t U_t
    rw [hUeq]
    have hadj : (1 + W)† = 1 + W† := by simp
    rw [hadj, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    noncomm_ring
  have hWadj : IsHilbertSchmidt (W†) := ps_isHilbertSchmidt_adjoint W hW'
  have hWW : IsHilbertSchmidt (W† ∘L W) :=
    ps_isHilbertSchmidt_comp_left (W†) W hW'
  have hAsum : IsHilbertSchmidt (W + W† + W† ∘L W) :=
    ps_isHilbertSchmidt_add (W + W†) (W† ∘L W)
      (ps_isHilbertSchmidt_add W (W†) hW' hWadj) hWW
  have hAHS : IsHilbertSchmidt (A_t D.Ufam t) := hAeq ▸ hAsum
  refine ⟨hAHS, ?_⟩
  have hnorm_eq : hsNorm (A_t D.Ufam t) hAHS =
      hsNorm (W + W† + W† ∘L W) hAsum :=
    sd_hsNorm_congr_op hAeq hAHS hAsum
  rw [hnorm_eq]
  have hsum1 : hsNorm (W + W†) (ps_isHilbertSchmidt_add W (W†) hW' hWadj) ≤
      hsNorm W hW' + hsNorm (W†) hWadj :=
    sd_hsNorm_add_le (A := W) (B := W†) hW' hWadj (ps_isHilbertSchmidt_add W (W†) hW' hWadj)
  have hsum2 : hsNorm (W + W† + W† ∘L W) hAsum ≤
      hsNorm (W + W†) (ps_isHilbertSchmidt_add W (W†) hW' hWadj) +
        hsNorm (W† ∘L W) hWW :=
    sd_hsNorm_add_le (A := W + W†) (B := W† ∘L W)
      (ps_isHilbertSchmidt_add W (W†) hW' hWadj) hWW hAsum
  have hnorm_adj : ‖W†‖ = ‖W‖ := ContinuousLinearMap.adjoint.norm_map W
  have hcomp : hsNorm (W† ∘L W) hWW ≤ ‖W†‖ * hsNorm W hW' :=
    sd_hsNorm_comp_left_le (A := W†) (B := W) hW' hWW
  have hop : ‖W‖ ≤ KW := (opNorm_le_hsNorm hW').trans hWle'
  have hcompKW : hsNorm (W† ∘L W) hWW ≤ KW * KW := by
    calc hsNorm (W† ∘L W) hWW ≤ ‖W†‖ * hsNorm W hW' := hcomp
      _ = ‖W‖ * hsNorm W hW' := by rw [hnorm_adj]
      _ ≤ KW * KW := mul_le_mul hop hWle' (hsNorm_nonneg _ _) hKW0
  have hadj_eq : hsNorm (W†) hWadj = hsNorm W hW' :=
    sd_hsNorm_adjoint_eq hW'
  have hstep : hsNorm (W + W†) (ps_isHilbertSchmidt_add W (W†) hW' hWadj) ≤
      KW + KW := by
    calc hsNorm (W + W†) (ps_isHilbertSchmidt_add W (W†) hW' hWadj)
        ≤ hsNorm W hW' + hsNorm (W†) hWadj := hsum1
      _ = hsNorm W hW' + hsNorm W hW' := by rw [hadj_eq]
      _ ≤ KW + KW := add_le_add hWle' hWle'
  have hfinal : hsNorm (W + W† + W† ∘L W) hAsum ≤ (KW + KW) + KW * KW :=
    hsum2.trans (add_le_add hstep hcompKW)
  have heq : (KW + KW) + KW * KW = KW ^ 2 + 2 * KW := by ring
  exact hfinal.trans_eq heq

end SpectralGapAndHS

end RieszChaos.I1
