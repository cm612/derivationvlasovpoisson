module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedLintegral
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS11WeightedWeighted03

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.WeightedLintegral`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11
open RieszChaos
open RieszChaos.ProofsB.S7

lemma m7rf_lintegral_fiberGoodSingle_kernel_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {l : ℝ} (hl : (row.d : ℝ) < l) (ζ : Pos)
    (hα0 : 0 < α) (hαβ : α ≤ 2 - (row.d : ℝ)) (hd0 : 0 ≤ (row.d : ℝ))
    (hd1 : (row.d : ℝ) < 1 / 2) (hu : 0 < u) (hu1 : u < 1)
    (hR1 : 2 * signRstar row N < 1)
    {Ctp : ℝ} (hCtp_nn : 0 ≤ Ctp)
    (hCtp : ∀ {r c : ℝ}, 0 ≤ r → 0 ≤ c →
      oneParticleMeasure (lawD s)
        {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)))) :
    (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖
        ∂(oneParticleMeasure (lawD s))) ≤
      (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (lawD s))) +
      ENNReal.ofReal Ctp *
        ∑' m : ℕ, ENNReal.ofReal
          ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
              (-(l - (row.d : ℝ))) *
            (∑' q : ℕ, spatialSummand (row.d : ℝ)
              ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) := by
  classical
  set μ : Measure Phase := oneParticleMeasure (lawD s) with hμ
  set g : Phase → ℝ := m7rf_fiberGoodSingle l α χ row flow n s N i j u Z with hg
  have hgmeas : Measurable g :=
    m7rf_measurable_fiberGoodSingle l α χ row flow n s N i j u Z hS5 hN
  set βsp : ℝ := 2 - (row.d : ℝ) with hβsp
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (g z) * ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ≤
        ENNReal.ofReal (g z) * (ENNReal.ofReal (1 : ℝ) +
          ∑' q : ℕ,
            Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
              (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
              (position z - ζ)) := by
    intro z
    exact mul_le_mul_right (kernel_shell_pointwise_one hα0 hαβ hd1 (position z - ζ)) _
  have hstep1 : (∫⁻ z : Phase,
        ENNReal.ofReal (g z) * ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ) ≤
      ∫⁻ z : Phase, ENNReal.ofReal (g z) * (ENNReal.ofReal (1 : ℝ) +
          ∑' q : ℕ,
            Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
              (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
              (position z - ζ)) ∂μ :=
    lintegral_mono hpt
  have hofgmeas : Measurable (fun z : Phase => ENNReal.ofReal (g z)) :=
    ENNReal.measurable_ofReal.comp hgmeas
  have hBmeas : ∀ q : ℕ,
      MeasurableSet {z : Phase | ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q} := by
    intro q
    have hset : {z : Phase | ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q} =
        position ⁻¹' Metric.closedBall ζ ((1 / 2 : ℝ) ^ q) := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  let coeff : ℕ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp))
  let B : ℕ → Set Phase := fun q => {z : Phase | ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q}
  let Sfun : Phase → ℝ≥0∞ := fun z =>
    ∑' q : ℕ, coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z
  have hSfun_eq : ∀ z : Phase,
      (∑' q : ℕ,
        Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
          (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
          (position z - ζ)) = Sfun z := by
    intro z
    refine tsum_congr fun q => ?_
    by_cases h : ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q
    · have h1 : position z - ζ ∈ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := h
      have h2 : z ∈ B q := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
    · have h1 : position z - ζ ∉ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := h
      have h2 : z ∉ B q := h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  have hlin1 : (∫⁻ z : Phase, ENNReal.ofReal (g z) * (ENNReal.ofReal (1 : ℝ) +
        ∑' q : ℕ,
          Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
            (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
            (position z - ζ)) ∂μ) =
      (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ) +
        ∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ := by
    have hfun : (fun z : Phase => ENNReal.ofReal (g z) * (ENNReal.ofReal (1 : ℝ) +
          ∑' q : ℕ,
            Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
              (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
              (position z - ζ))) =
        fun z : Phase => ENNReal.ofReal (g z) + ENNReal.ofReal (g z) * Sfun z := by
      funext z
      rw [hSfun_eq z, ENNReal.ofReal_one, mul_add, mul_one]
    rw [hfun, lintegral_add_left hofgmeas]
  have hSint : (∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ) =
      ∑' q : ℕ, coeff q *
        ∫⁻ z : Phase, ENNReal.ofReal (g z) *
          (({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩ B q).indicator
            (fun _ => (1 : ℝ≥0∞)) z) ∂μ := by
    have hmul : ∀ z : Phase,
        ENNReal.ofReal (g z) * Sfun z =
          ∑' q : ℕ, ENNReal.ofReal (g z) *
            (coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
      intro z
      dsimp only [Sfun]
      rw [ENNReal.tsum_mul_left]
    have hcongr : (∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ) =
        ∫⁻ z : Phase, ∑' q : ℕ, ENNReal.ofReal (g z) *
          (coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) ∂μ := by
      apply lintegral_congr; intro z; exact hmul z
    rw [hcongr, lintegral_tsum]
    · apply tsum_congr; intro q
      have hmeas2 : Measurable (fun z : Phase =>
          ENNReal.ofReal (g z) * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) :=
        hofgmeas.mul ((measurable_const : Measurable fun _ : Phase => (1 : ℝ≥0∞)).indicator (hBmeas q))
      have hfac : ∀ z : Phase,
          ENNReal.ofReal (g z) * (coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) =
            coeff q * (ENNReal.ofReal (g z) * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
        intro z; ring
      rw [show (∫⁻ z : Phase, ENNReal.ofReal (g z) *
            (coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) ∂μ) =
          ∫⁻ z : Phase, coeff q * (ENNReal.ofReal (g z) *
            (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) ∂μ from lintegral_congr hfac]
      rw [lintegral_const_mul _ hmeas2]
      congr 1
      apply lintegral_congr; intro z
      rw [m7rf_ofReal_fiberGoodSingle_mul_ball_indicator (l := l) (Z := Z) (ζ := ζ) (c := (1 / 2 : ℝ) ^ q) z]
    · intro q
      have hmeas2 : Measurable (fun z : Phase =>
          ENNReal.ofReal (g z) * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) :=
        hofgmeas.mul ((measurable_const : Measurable fun _ : Phase => (1 : ℝ≥0∞)).indicator (hBmeas q))
      have hfac : (fun z : Phase =>
          ENNReal.ofReal (g z) * (coeff q * (B q).indicator (fun _ => (1 : ℝ≥0∞)) z)) =
          fun z : Phase => coeff q * (ENNReal.ofReal (g z) *
            (B q).indicator (fun _ => (1 : ℝ≥0∞)) z) := by
        funext z; ring
      rw [hfac]
      exact (measurable_const (a := (coeff q))).mul hmeas2 |>.aemeasurable
  have hshellbound : ∀ q : ℕ,
      (∫⁻ z : Phase, ENNReal.ofReal (g z) *
          (({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩ B q).indicator
            (fun _ => (1 : ℝ≥0∞)) z) ∂μ) ≤
        ∑' m : ℕ, ENNReal.ofReal
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
              (-(l - (row.d : ℝ)))) *
          ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
            (min (((1 / 2 : ℝ) ^ q) ^ 3)
              (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3 *
                ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3))) := by
    intro q
    have hc : 0 ≤ (1 / 2 : ℝ) ^ q := pow_nonneg (by norm_num) q
    have hCtp_q : ∀ {r : ℝ}, 0 ≤ r →
        μ {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3)
          (min (((1 / 2 : ℝ) ^ q) ^ 3) (r ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3))) := by
      intro r hr
      exact hCtp (c := (1 / 2 : ℝ) ^ q) hr hc
    have h := m7rf_lintegral_fiberGoodSingle_ball_le_gen (hf := hf) (row := row)
      (flow := flow) (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
      hN hs (u := u) (Z := Z) hS5 hl ζ hc hCtp_q
    simpa [hμ, hg, B] using h
  
  let rv : ℕ → ℝ := fun m =>
    (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
      (-(l - (row.d : ℝ)))
  let r : ℕ → ℝ := fun m => (2 * signRstar row N) * (1 / 2 : ℝ) ^ m
  let W : ℕ → ℝ := fun m => ∑' q : ℕ, spatialSummand (row.d : ℝ) (r m) u q
  have hrv_nn : ∀ m, 0 ≤ rv m := by
    intro m
    dsimp only [rv]
    refine Real.rpow_nonneg ?_ _
    exact add_nonneg (signA_pos row hN).le
      (mul_nonneg (mul_nonneg (by norm_num) (signRstar_nonneg row hN))
        (pow_nonneg (by norm_num) _))
  have hrpos : ∀ m, 0 < r m := by
    intro m
    dsimp only [r]
    have hR := signRstar_pos row hN
    positivity
  have hmin_nn : ∀ m q : ℕ, 0 ≤ min ((r m) ^ 3)
      (min (((1 / 2 : ℝ) ^ q) ^ 3) (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3)) := by
    intro m q
    have hr3 : 0 ≤ (r m) ^ 3 := pow_nonneg (hrpos m).le 3
    have hc3 : 0 ≤ ((1 / 2 : ℝ) ^ q) ^ 3 := pow_nonneg (pow_nonneg (by norm_num) q) 3
    have hdiv : 0 ≤ (r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3 := by positivity
    exact le_min hr3 (le_min hc3 hdiv)
  have hcoeff_eq : ∀ q : ℕ, coeff q =
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - (row.d : ℝ)))) := by
    intro q
    dsimp only [coeff]
  have hterm_eq : ∀ m q : ℕ,
      coeff q * (ENNReal.ofReal (rv m) * ENNReal.ofReal (Ctp * min ((r m) ^ 3)
          (min (((1 / 2 : ℝ) ^ q) ^ 3) (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3)))) =
        ENNReal.ofReal Ctp *
          (ENNReal.ofReal (rv m) *
            ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q)) := by
    intro m q
    have hspnn : 0 ≤ ((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - (row.d : ℝ))) :=
      Real.rpow_nonneg (pow_nonneg (by norm_num) (q + 1)) _
    have hmn := hmin_nn m q
    have hofmin : ENNReal.ofReal (Ctp * min ((r m) ^ 3)
          (min (((1 / 2 : ℝ) ^ q) ^ 3) (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))) =
        ENNReal.ofReal Ctp * ENNReal.ofReal (min ((r m) ^ 3)
          (min (((1 / 2 : ℝ) ^ q) ^ 3) (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))) :=
      ENNReal.ofReal_mul' hmn
    have hofsp : ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q) =
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - (row.d : ℝ)))) *
          ENNReal.ofReal (min ((r m) ^ 3)
            (min (((1 / 2 : ℝ) ^ q) ^ 3)
              (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))) := by
      unfold spatialSummand
      exact ENNReal.ofReal_mul hspnn
    calc coeff q * (ENNReal.ofReal (rv m) * ENNReal.ofReal (Ctp * min ((r m) ^ 3)
          (min (((1 / 2 : ℝ) ^ q) ^ 3) (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))))
        = ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - (row.d : ℝ)))) *
            (ENNReal.ofReal (rv m) *
              (ENNReal.ofReal Ctp * ENNReal.ofReal (min ((r m) ^ 3)
                (min (((1 / 2 : ℝ) ^ q) ^ 3)
                  (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))))) := by
            rw [hcoeff_eq q, hofmin]
        _ = ENNReal.ofReal Ctp *
            (ENNReal.ofReal (rv m) *
              (ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - (row.d : ℝ)))) *
                ENNReal.ofReal (min ((r m) ^ 3)
                  (min (((1 / 2 : ℝ) ^ q) ^ 3)
                    (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3))))) := by ring
        _ = ENNReal.ofReal Ctp *
            (ENNReal.ofReal (rv m) *
              ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q)) := by rw [hofsp]
  have hSbound : (∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ) ≤
      ∑' q : ℕ, coeff q *
        ∑' m : ℕ, ENNReal.ofReal
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
              (-(l - (row.d : ℝ)))) *
          ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
            (min (((1 / 2 : ℝ) ^ q) ^ 3)
              (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3 *
                ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3))) := by
    rw [hSint]
    apply ENNReal.tsum_le_tsum
    intro q
    exact mul_le_mul_right (hshellbound q) (coeff q)
  have hcomm : (∑' q : ℕ, coeff q *
        ∑' m : ℕ, ENNReal.ofReal
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
              (-(l - (row.d : ℝ)))) *
          ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
            (min (((1 / 2 : ℝ) ^ q) ^ 3)
              (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3 *
                ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3)))) =
      ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal (rv m * W m) := by
    calc (∑' q : ℕ, coeff q *
        ∑' m : ℕ, ENNReal.ofReal
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
              (-(l - (row.d : ℝ)))) *
          ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)
            (min (((1 / 2 : ℝ) ^ q) ^ 3)
              (((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3 *
                ((1 / 2 : ℝ) ^ q) ^ 3 / u ^ 3))))
        = ∑' q : ℕ, ∑' m : ℕ, coeff q *
            (ENNReal.ofReal (rv m) *
              ENNReal.ofReal (Ctp * min ((r m) ^ 3)
                (min (((1 / 2 : ℝ) ^ q) ^ 3)
                  (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3)))) := by
            apply tsum_congr; intro q
            rw [← ENNReal.tsum_mul_left]
      _ = ∑' m : ℕ, ∑' q : ℕ, coeff q *
            (ENNReal.ofReal (rv m) *
              ENNReal.ofReal (Ctp * min ((r m) ^ 3)
                (min (((1 / 2 : ℝ) ^ q) ^ 3)
                  (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3)))) :=
            ENNReal.tsum_comm
      _ = ∑' m : ℕ, ENNReal.ofReal Ctp *
            (ENNReal.ofReal (rv m) * ENNReal.ofReal (W m)) := by
            apply tsum_congr; intro m
            have hsum_nn : ∀ q : ℕ, 0 ≤ spatialSummand (row.d : ℝ) (r m) u q :=
              fun q => spatialSummand_nonneg (hrpos m).le hu q
            have hsumm : Summable (fun q : ℕ => spatialSummand (row.d : ℝ) (r m) u q) :=
              summable_spatialSummand hd0 hd1 (hrpos m) hu
            calc (∑' q : ℕ, coeff q *
                  (ENNReal.ofReal (rv m) *
                    ENNReal.ofReal (Ctp * min ((r m) ^ 3)
                      (min (((1 / 2 : ℝ) ^ q) ^ 3)
                        (((r m) ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3) / u ^ 3)))))
                = ∑' q : ℕ, ENNReal.ofReal Ctp *
                    (ENNReal.ofReal (rv m) *
                      ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q)) := by
                    apply tsum_congr; intro q; exact hterm_eq m q
              _ = ENNReal.ofReal Ctp *
                    ∑' q : ℕ, (ENNReal.ofReal (rv m) *
                      ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q)) := by
                    rw [ENNReal.tsum_mul_left]
              _ = ENNReal.ofReal Ctp *
                    (ENNReal.ofReal (rv m) *
                      ∑' q : ℕ, ENNReal.ofReal (spatialSummand (row.d : ℝ) (r m) u q)) := by
                    rw [ENNReal.tsum_mul_left]
              _ = ENNReal.ofReal Ctp *
                    (ENNReal.ofReal (rv m) * ENNReal.ofReal (W m)) := by
                    congr 2
                    exact (ENNReal.ofReal_tsum_of_nonneg hsum_nn hsumm).symm
      _ = ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal (rv m * W m) := by
            rw [ENNReal.tsum_mul_left]
            congr 1
            apply tsum_congr; intro m
            rw [ENNReal.ofReal_mul (hrv_nn m)]
  have hSfinal : (∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ) ≤
      ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal (rv m * W m) :=
    hSbound.trans hcomm.le
  have hWnn : ∀ m : ℕ, 0 ≤ W m := by
    intro m
    dsimp only [W]
    exact tsum_nonneg fun q => spatialSummand_nonneg (hrpos m).le hu q
  have hrv_le : ∀ m : ℕ, rv m ≤ (signA row N) ^ (-(l - (row.d : ℝ))) := by
    intro m
    dsimp only [rv]
    have ha := signA_pos row hN
    have hbase : signA row N ≤
        signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1) := by
      have hR := signRstar_nonneg row hN
      have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) (signRstar_nonneg row hN)) hp)
    exact Real.rpow_le_rpow_of_nonpos ha hbase (by linarith [hl])
  have hW_sum_le : ∀ m : ℕ, W m ≤ spatialShellConstant (row.d : ℝ) *
      ((r m) ^ 3 * u ^ (-(2 - (row.d : ℝ))) + (r m) ^ (1 + (row.d : ℝ))) := by
    intro m
    dsimp only [W]
    have hCspnn := spatialShellConstant_nonneg hd0 hd1
    by_cases hm : r m ≤ u
    · have h := tsum_spatial_shell_le_of_le_u (d := (row.d : ℝ)) (r := r m) (u := u)
        hd0 hd1 (hrpos m) hu hu1 hm
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hCspnn)
      exact le_add_of_nonneg_right (Real.rpow_nonneg (hrpos m).le _)
    · have hm' : u ≤ r m := le_of_not_ge hm
      have hrm1 : r m < 1 := by
        have hle : r m ≤ 2 * signRstar row N := by
          dsimp only [r]
          have hpowle : (1 / 2 : ℝ) ^ m ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          have h := mul_le_mul_of_nonneg_left hpowle
            (show (0 : ℝ) ≤ 2 * signRstar row N from by
              have hR := signRstar_pos row hN; positivity)
          simpa using h
        linarith
      have h := tsum_spatial_shell_le_of_ge_u (d := (row.d : ℝ)) (r := r m) (u := u)
        hd0 hd1 (hrpos m) hrm1 hu hm'
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hCspnn)
      exact le_add_of_nonneg_left
        (mul_nonneg (pow_nonneg (hrpos m).le 3) (Real.rpow_nonneg hu.le _))
  have hrvW_ofReal : (∑' m : ℕ, ENNReal.ofReal (rv m * W m)) =
      ENNReal.ofReal (∑' m : ℕ, rv m * W m) := by
    have hterm_nn : ∀ m : ℕ, 0 ≤ rv m * W m :=
      fun m => mul_nonneg (hrv_nn m) (hWnn m)
    have hsumm : Summable (fun m : ℕ => rv m * W m) := by
      let L : ℝ := 2 * signRstar row N
      let A0 : ℝ := (signA row N) ^ (-(l - (row.d : ℝ))) *
        spatialShellConstant (row.d : ℝ)
      let B1 : ℝ := L ^ 3 * u ^ (-(2 - (row.d : ℝ)))
      let B2 : ℝ := L ^ (1 + (row.d : ℝ))
      have hLnn : 0 ≤ L := by
        dsimp only [L]
        exact mul_nonneg (by norm_num) (signRstar_nonneg row hN)
      have hA0nn : 0 ≤ A0 := by
        dsimp only [A0]
        exact mul_nonneg (Real.rpow_nonneg (signA_pos row hN).le _)
          (spatialShellConstant_nonneg hd0 hd1)
      have hB1nn : 0 ≤ B1 := by dsimp only [B1]; positivity
      have hB2nn : 0 ≤ B2 := by dsimp only [B2]; positivity
      have hgeom1 : Summable (fun m : ℕ => (1 / 8 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hgeom2 : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) ^ m) := by
        apply summable_geometric_of_lt_one (half_rpow_nonneg _)
        exact half_rpow_lt_one (by linarith)
      have hmajor_summ : Summable (fun m : ℕ =>
          A0 * (B1 * (1 / 8 : ℝ) ^ m + B2 * ((1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) ^ m)) := by
        have h := ((hgeom1.mul_left B1).add (hgeom2.mul_left B2)).mul_left A0
        simpa [mul_add] using h
      refine Summable.of_nonneg_of_le hterm_nn (fun m => ?_) hmajor_summ
      have h1 : rv m * W m ≤ (signA row N) ^ (-(l - (row.d : ℝ))) * W m :=
        mul_le_mul_of_nonneg_right (hrv_le m) (hWnn m)
      have h2 : (signA row N) ^ (-(l - (row.d : ℝ))) * W m ≤
          (signA row N) ^ (-(l - (row.d : ℝ))) *
            (spatialShellConstant (row.d : ℝ) *
              ((r m) ^ 3 * u ^ (-(2 - (row.d : ℝ))) + (r m) ^ (1 + (row.d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hW_sum_le m) (Real.rpow_nonneg (signA_pos row hN).le _)
      have hr3 : (r m) ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ m := by
        dsimp only [r, L]
        rw [mul_pow, half_pow_cube]
      have hpow : (r m) ^ (1 + (row.d : ℝ)) =
          L ^ (1 + (row.d : ℝ)) * ((1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) ^ m := by
        dsimp only [r, L]
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * signRstar row N)
          (pow_nonneg (by norm_num) m), half_pow_rpow]
      calc rv m * W m
          ≤ (signA row N) ^ (-(l - (row.d : ℝ))) * W m := h1
        _ ≤ (signA row N) ^ (-(l - (row.d : ℝ))) *
              (spatialShellConstant (row.d : ℝ) *
                ((r m) ^ 3 * u ^ (-(2 - (row.d : ℝ))) + (r m) ^ (1 + (row.d : ℝ)))) := h2
        _ = A0 * (B1 * (1 / 8 : ℝ) ^ m +
              B2 * ((1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) ^ m) := by
            dsimp only [A0, B1, B2]
            rw [hr3, hpow]
            ring
    exact (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsumm).symm
  have hbound : (∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ) ≤
      ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal (rv m * W m) := by
    refine hSfinal.trans ?_
    rw [hrvW_ofReal, ← ENNReal.ofReal_mul hCtp_nn]
  calc (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂(oneParticleMeasure (lawD s)))
      = ∫⁻ z : Phase, ENNReal.ofReal (g z) * ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖ ∂μ := by
        rw [hμ, hg]
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (g z) * (ENNReal.ofReal (1 : ℝ) +
          ∑' q : ℕ,
            Set.indicator {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q}
              (fun _ => ENNReal.ofReal (((1 / 2 : ℝ) ^ (q + 1)) ^ (-βsp)))
              (position z - ζ)) ∂μ := hstep1
    _ = (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ) +
          ∫⁻ z : Phase, ENNReal.ofReal (g z) * Sfun z ∂μ := hlin1
    _ ≤ (∫⁻ z : Phase, ENNReal.ofReal (g z) ∂μ) +
          ENNReal.ofReal Ctp * ∑' m : ℕ, ENNReal.ofReal (rv m * W m) :=
        add_le_add le_rfl hbound
    _ = (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
          ∂(oneParticleMeasure (lawD s))) +
        ENNReal.ofReal Ctp *
          ∑' m : ℕ, ENNReal.ofReal
            ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (m + 1)) ^
                (-(l - (row.d : ℝ))) *
              (∑' q : ℕ, spatialSummand (row.d : ℝ)
                ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) u q)) := by
        rw [hμ, hg]
end RieszChaos.ProofsB.S11
