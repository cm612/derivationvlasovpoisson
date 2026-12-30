module

public import RieszChaos.ProofsB.ZeroSub.ZscScalar
public import RieszChaos.Proofs.RegBackwardData

/-! # Propagator bounds and spectral gap from the common data alone

The forward, inverse and gap arguments of I1.TraceLogDataBounds only
use the time horizon of the profile. -/
@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos.I1 RieszChaos.Proofs
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform operator-norm bound for `U_{s,0}` on the profile interval
(scalar Grönwall on the forward integral equation). -/
lemma zsb_U_forward_norm_bound (hbase : 0 < T) (D : LinearisedData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound D
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T :=
    ⟨by linarith [hbase], le_rfl⟩
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase]⟩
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
      (by linarith [hbase]) hMT0 hgcont hgnonneg hbound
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
lemma zsb_U_forward_norm_lipschitz (hbase : 0 < T) (D : LinearisedData α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.Ufam s 0 - D.Ufam u 0‖ ≤ L * |s - u| := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound D
  obtain ⟨MU, hMU0, hMU⟩ := zsb_U_forward_norm_bound hbase D
  refine ⟨MT * MU, mul_nonneg hMT0 hMU0, fun s hs u hu => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase]⟩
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
lemma zsb_U_forward_continuousOn (hbase : 0 < T) (D : LinearisedData α T f) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0) (profileTimeInterval T) := by
  obtain ⟨L, hL0, hLip⟩ := zsb_U_forward_norm_lipschitz hbase D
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
lemma zsb_U_backward_continuousOn (hbase : 0 < T) (D : LinearisedData α T f) :
    ContinuousOn (fun s : ℝ => D.Ufam 0 s) (profileTimeInterval T) := by
  have hf : ContinuousOn (fun s : ℝ => D.Ufam s 0) (profileTimeInterval T) :=
    zsb_U_forward_continuousOn hbase D
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase]⟩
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
lemma zsb_U_backward_norm_bound (hbase : 0 < T) (D : LinearisedData α T f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam 0 s‖ ≤ N := by
  have hcont : ContinuousOn (fun s : ℝ => D.Ufam 0 s) (Set.Icc (0 : ℝ) (T + 1)) :=
    zsb_U_backward_continuousOn hbase D
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC s hs).trans (le_max_left _ _)

/-- Uniform operator-norm bound for all two-parameter propagators `U_{s,t}` on
the profile interval. -/
lemma zsb_U_general_norm_bound (hbase : 0 < T) (D : LinearisedData α T f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      ‖D.Ufam s t‖ ≤ N := by
  obtain ⟨MU, hMU0, hMU⟩ := zsb_U_forward_norm_bound hbase D
  obtain ⟨N0, hN00, hN0⟩ := zsb_U_backward_norm_bound hbase D
  refine ⟨MU * N0, mul_nonneg hMU0 hN00, fun s hs t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase]⟩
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
lemma zsb_spectral_gap_uniform (hbase : 0 < T) (D : LinearisedData α T f) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
        c * ‖x‖ ^ 2 ≤ ⟪(1 + A_t D.Ufam t) x, x⟫_ℝ := by
  obtain ⟨N, hN0, hN⟩ := zsb_U_backward_norm_bound hbase D
  have hmaxpos : 0 < max N 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ := (1 / (max N 1)) ^ 2
  have hcpos : 0 < c := by positivity
  refine ⟨c, hcpos, fun t ht x => ?_⟩
  have htprof : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase]⟩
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

end SpectralGapAndHS

#print axioms zsb_U_forward_norm_bound
#print axioms zsb_U_forward_norm_lipschitz
#print axioms zsb_U_forward_continuousOn
#print axioms zsb_U_backward_continuousOn
#print axioms zsb_U_backward_norm_bound
#print axioms zsb_U_general_norm_bound
#print axioms zsb_spectral_gap_uniform

end RieszChaos.ProofsB
