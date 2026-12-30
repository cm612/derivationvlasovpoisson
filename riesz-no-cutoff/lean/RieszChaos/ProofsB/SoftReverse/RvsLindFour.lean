module

public import RieszChaos.ProofsB.SoftReverse.RvsLindGauss
public import RieszChaos.ProofsB.SoftReverse.RvsLindMoment
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace RieszChaos.ProofsB

/-- Moment hypotheses for a mark: mean zero, covariance identity, fourth moments. -/
def RvsMom {m : ℕ} (ν : Measure (RvsV m)) : Prop :=
  (∀ c : RvsV m, ∫ y, inner ℝ c y ∂ν = 0) ∧
  (∀ c d : RvsV m, ∫ y, inner ℝ c y * inner ℝ d y ∂ν = inner ℝ c d) ∧
  (∀ c : RvsV m, Integrable (fun y => inner ℝ c y ^ 4) ν)

lemma rvsMom_gamma (m : ℕ) : RvsMom (rvsGamma m) :=
  ⟨rvsG_mean, fun c d => rvsG_cross c d, rvsG_int4⟩

variable {m N : ℕ}

lemma rvsMom_mean_swap {ν : Measure (RvsV m)} (hν : RvsMom ν) (w : RvsV m) :
    ∫ y, inner ℝ y w ∂ν = 0 := by
  simp only [real_inner_comm w]
  exact hν.1 w

lemma rvsMom_int4_swap {ν : Measure (RvsV m)} (hν : RvsMom ν) (w : RvsV m) :
    Integrable (fun y => inner ℝ y w ^ 4) ν :=
  (hν.2.2 w).congr (ae_of_all _ fun y => by simp only [real_inner_comm w])

lemma rvsMom_sq_swap {ν : Measure (RvsV m)} [IsProbabilityMeasure ν] (hν : RvsMom ν)
    (w : RvsV m) : ∫ y, inner ℝ y w ^ 2 ∂ν = ‖w‖ ^ 2 := by
  calc ∫ y, inner ℝ y w ^ 2 ∂ν = ∫ y, inner ℝ w y * inner ℝ w y ∂ν :=
        integral_congr_ae (ae_of_all _ fun y => by simp only [real_inner_comm w y, sq])
    _ = inner ℝ w w := hν.2.1 w w
    _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w

lemma rvs_pi_int_eval {ρ : Fin N → Measure (RvsV m)} [∀ j, IsProbabilityMeasure (ρ j)]
    (j : Fin N) (f : RvsV m → ℝ) (hf : Measurable f) :
    ∫ x, f (x j) ∂(Measure.pi ρ) = ∫ y, f y ∂(ρ j) :=
  integral_comp_eval (μ := ρ) (i := j) (f := f) hf.aestronglyMeasurable

/-- Fourth moment of a sum of coordinate-wise inner products under a product measure. -/
lemma rvsPi_four {ρ : Fin N → Measure (RvsV m)} [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, RvsMom (ρ j)) (F : Finset (Fin N)) (w : RvsV m) :
    ∫ x, (∑ j ∈ F, inner ℝ (x j) w) ^ 4 ∂(Measure.pi ρ)
      ≤ 3 * ((F.card : ℝ) * ‖w‖ ^ 2) ^ 2 + ∑ j ∈ F, ∫ y, inner ℝ y w ^ 4 ∂(ρ j) := by
  have hmeas : Measurable (fun y : RvsV m => inner ℝ y w) := by fun_prop
  have hind : iIndepFun (fun j (x : Fin N → RvsV m) => inner ℝ (x j) w) (Measure.pi ρ) :=
    iIndepFun_pi (μ := ρ) (X := fun _ (y : RvsV m) => inner ℝ y w)
      (fun _ => hmeas.aemeasurable)
  have h2 := rvs_sum_four (μ := Measure.pi ρ) (X := fun j (x : Fin N → RvsV m) => inner ℝ (x j) w)
    (fun j => by fun_prop) hind
    (fun j => by
      have := rvs_pi_int_eval (ρ := ρ) j (fun y => inner ℝ y w) hmeas
      rw [this]
      exact rvsMom_mean_swap (hρ j) w)
    (fun j => by
      have h4 := rvsMom_int4_swap (hρ j) w
      exact integrable_comp_eval (μ := ρ) (i := j) (f := fun y => inner ℝ y w ^ 4) h4) F
  have hsq : ∀ j, ∫ x, inner ℝ (x j) w ^ 2 ∂(Measure.pi ρ) = ‖w‖ ^ 2 := fun j => by
    rw [← rvsMom_sq_swap (hρ j) w]
    exact integral_comp_eval (μ := ρ) (i := j) (f := fun y => inner ℝ y w ^ 2)
      ((by fun_prop : Measurable (fun y : RvsV m => inner ℝ y w ^ 2)).aestronglyMeasurable)
  have h4eq : ∀ j, ∫ x, inner ℝ (x j) w ^ 4 ∂(Measure.pi ρ) = ∫ y, inner ℝ y w ^ 4 ∂(ρ j) :=
    fun j => integral_comp_eval (μ := ρ) (i := j) (f := fun y => inner ℝ y w ^ 4)
      ((by fun_prop : Measurable (fun y : RvsV m => inner ℝ y w ^ 4)).aestronglyMeasurable)
  simp only [hsq, h4eq, Finset.sum_const, nsmul_eq_mul] at h2
  exact h2

/-- Gaussian-free bound: `∫ ‖y‖⁴ dP`-type integrability for a mark with fourth moments. -/
lemma rvs_pi_norm4_int {ρ : Fin N → Measure (RvsV m)} [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, RvsMom (ρ j)) (j : Fin N) :
    Integrable (fun x : Fin N → RvsV m => ‖x j‖ ^ 4) (Measure.pi ρ) :=
  integrable_comp_eval (μ := ρ) (i := j) (f := fun y => ‖y‖ ^ 4)
    (rvs_norm4_integrable (ρ j) (hρ j).2.2)

/-- Mark `P`: `‖h x‖ ≤ R` a.e. gives `∫‖h x‖² ≤ R²` and `∫‖h x‖⁴ ≤ R⁴`. -/
lemma rvs_bdd_sq_int {P : Measure (RvsV m)} [IsProbabilityMeasure P]
    (h : RvsV m →L[ℝ] RvsV m) {R : ℝ} (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R) :
    Integrable (fun x => ‖h x‖ ^ 2) P := by
  refine (integrable_const (R ^ 2)).mono' (by fun_prop : Continuous fun x => ‖h x‖ ^ 2).aestronglyMeasurable ?_
  filter_upwards [hPR] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma rvsP_norm4 {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ x, ‖h x‖ ^ 4 ∂P ≤ R ^ 4 := by
  have hsq : Integrable (fun x => ‖h x‖ ^ 2) P := rvs_bdd_sq_int h hPR
  have hI2 : ∫ x, ‖h x‖ ^ 2 ∂P = ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 :=
    rvs_norm_sq_integral P hs (fun c => rvs_integrable_pow (by fun_prop) (hP.2.2 c) (by norm_num))
      hP.2.1
  have ptw : ∀ᵐ x ∂P, ‖h x‖ ^ 4 ≤ R ^ 2 * ‖h x‖ ^ 2 := by
    filter_upwards [hPR] with x hx
    have h0 := norm_nonneg (h x)
    have h2 : ‖h x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hx 2
    nlinarith [sq_nonneg (‖h x‖)]
  calc ∫ x, ‖h x‖ ^ 4 ∂P ≤ ∫ x, R ^ 2 * ‖h x‖ ^ 2 ∂P :=
        integral_mono_ae (rvs_norm4_integrable_lin P (hP.2.2) h) (hsq.const_mul _) ptw
    _ = R ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ R ^ 2 * R ^ 2 := by
        rw [hI2]
        exact mul_le_mul_of_nonneg_left hHS (by positivity)
    _ = R ^ 4 := by ring

/-- Symmetric-swapped a.e. bound: for `P ⊗ P`-a.e. `(x, y)`, `|⟪x, h y⟫| ≤ L` gives, for `P`-a.e. `y`,
`P`-a.e. `x`, the same bound. -/
lemma rvsP_ae_pair {P : Measure (RvsV m)} [IsProbabilityMeasure P] (h : RvsV m →L[ℝ] RvsV m)
    {L : ℝ} (hPL : ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h z.2)| ≤ L) :
    ∀ᵐ y ∂P, ∀ᵐ x ∂P, |inner ℝ x (h y)| ≤ L := by
  have hswap : ∀ᵐ z ∂(P.prod P), |inner ℝ z.2 (h z.1)| ≤ L :=
    (Measure.measurePreserving_swap (μ := P) (ν := P)).quasiMeasurePreserving.ae hPL
  exact Measure.ae_ae_of_ae_prod hswap

/-- `P`-`P` pair bound: `∫∫⟪x,h y⟫⁴ dP dP ≤ L² R²`. -/
lemma rvsP_pair_PP {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R)
    (hPL : ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h z.2)| ≤ L)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂P ∂P ≤ L ^ 2 * R ^ 2 := by
  have hae := rvsP_ae_pair h hPL
  have step1 : ∀ᵐ y ∂P, ∫ x, inner ℝ x (h y) ^ 4 ∂P ≤ L ^ 2 * ‖h y‖ ^ 2 := by
    filter_upwards [hae] with y hy
    have hI : ∫ x, inner ℝ x (h y) ^ 2 ∂P = ‖h y‖ ^ 2 := rvsMom_sq_swap hP (h y)
    calc ∫ x, inner ℝ x (h y) ^ 4 ∂P ≤ ∫ x, L ^ 2 * inner ℝ x (h y) ^ 2 ∂P := by
          refine integral_mono_ae (rvsMom_int4_swap hP (h y))
            ((rvs_integrable_pow (u := fun x => inner ℝ x (h y)) (by fun_prop)
              (rvsMom_int4_swap hP (h y)) (a := 2) (by norm_num)).const_mul _) ?_
          filter_upwards [hy] with x hx
          have hu : inner ℝ x (h y) ^ 2 ≤ L ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hx 2
            rwa [sq_abs] at this
          have hu4 : inner ℝ x (h y) ^ 4 = inner ℝ x (h y) ^ 2 * inner ℝ x (h y) ^ 2 := by ring
          rw [hu4]
          exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = L ^ 2 * ‖h y‖ ^ 2 := by rw [integral_const_mul, hI]
  have hint : Integrable (fun y => L ^ 2 * ‖h y‖ ^ 2) P :=
    (rvs_bdd_sq_int h hPR).const_mul _
  calc ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂P ∂P ≤ ∫ y, L ^ 2 * ‖h y‖ ^ 2 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun x => by positivity)
          hint step1
    _ = L ^ 2 * ∫ y, ‖h y‖ ^ 2 ∂P := integral_const_mul _ _
    _ = L ^ 2 * ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 := by
        rw [rvs_norm_sq_integral P hs (fun c => rvs_integrable_pow (by fun_prop) (hP.2.2 c)
          (by norm_num)) hP.2.1]
    _ ≤ L ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hHS (by positivity)

/-- Gaussian inner integral: `∫ ⟪x, h y⟫⁴ dγ(x) = gaussFourth ‖h y‖⁴`. -/
lemma rvsQ_gamma_inner (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) (ν : Measure (RvsV m)) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) ∂ν = ∫ y, Wiener.gaussFourth * ‖h y‖ ^ 4 ∂ν := by
  congr 1
  funext y
  calc ∫ x, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) = ∫ x, inner ℝ (h y) x ^ 4 ∂(rvsGamma m) :=
        integral_congr_ae (ae_of_all _ fun x => by simp only [real_inner_comm (h y) x])
    _ = Wiener.gaussFourth * ‖h y‖ ^ 4 := rvsG_four _

lemma rvsQ_PG {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂P ∂(rvsGamma m) ≤ Wiener.gaussFourth * R ^ 4 := by
  have hfst : ∀ᵐ z ∂(P.prod (rvsGamma m)), ‖h z.1‖ ≤ R :=
    (measurePreserving_fst (μ := P) (ν := rvsGamma m)).quasiMeasurePreserving.ae hPR
  have hg : Integrable (fun z : RvsV m × RvsV m => R ^ 4 * ‖z.2‖ ^ 4) (P.prod (rvsGamma m)) :=
    (integrable_const (R ^ 4)).mul_prod (rvs_norm4_integrable (rvsGamma m) (rvsMom_gamma m).2.2)
  have hmeas : AEStronglyMeasurable (fun z : RvsV m × RvsV m => inner ℝ z.1 (h z.2) ^ 4)
      (P.prod (rvsGamma m)) :=
    (by fun_prop : Continuous fun z : RvsV m × RvsV m => inner ℝ z.1 (h z.2) ^ 4).aestronglyMeasurable
  have hbd : ∀ᵐ z ∂(P.prod (rvsGamma m)), ‖inner ℝ z.1 (h z.2) ^ 4‖ ≤ R ^ 4 * ‖z.2‖ ^ 4 := by
    filter_upwards [hfst] with z hz
    have hu : |inner ℝ z.1 (h z.2)| ≤ R * ‖z.2‖ := by
      have e : inner ℝ (h z.1) z.2 = inner ℝ z.1 (h z.2) := hs z.1 z.2
      rw [← e]
      calc |inner ℝ (h z.1) z.2| ≤ ‖h z.1‖ * ‖z.2‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖z.2‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    calc ‖inner ℝ z.1 (h z.2) ^ 4‖ = |inner ℝ z.1 (h z.2)| ^ 4 := by rw [Real.norm_eq_abs, abs_pow]
      _ ≤ (R * ‖z.2‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hu 4
      _ = R ^ 4 * ‖z.2‖ ^ 4 := by ring
  have hint : Integrable (Function.uncurry fun x y : RvsV m => inner ℝ x (h y) ^ 4) (P.prod (rvsGamma m)) :=
    hg.mono' hmeas hbd
  rw [← integral_integral_swap hint]
  have hx : ∀ x : RvsV m, ∫ y, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) = Wiener.gaussFourth * ‖h x‖ ^ 4 :=
    fun x => by
      calc ∫ y, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) = ∫ y, inner ℝ (h x) y ^ 4 ∂(rvsGamma m) :=
            integral_congr_ae (ae_of_all _ fun y => by
              have e : inner ℝ (h x) y = inner ℝ x (h y) := hs x y
              simp only [← e])
        _ = Wiener.gaussFourth * ‖h x‖ ^ 4 := rvsG_four _
  simp only [hx]
  rw [integral_const_mul]
  have hK := Wiener.gaussFourth_nonneg
  exact mul_le_mul_of_nonneg_left (rvsP_norm4 hP h hs hR hPR hHS) hK

lemma rvsQ_GP {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) ∂P ≤ Wiener.gaussFourth * R ^ 4 := by
  rw [rvsQ_gamma_inner h hs P, integral_const_mul]
  have hK := Wiener.gaussFourth_nonneg
  exact mul_le_mul_of_nonneg_left (rvsP_norm4 hP h hs hR hPR hHS) hK

lemma rvsQ_GG (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R : ℝ} (hR : 0 ≤ R)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂(rvsGamma m) ∂(rvsGamma m)
      ≤ Wiener.gaussFourth * (Wiener.gaussFourth * R ^ 4) := by
  rw [rvsQ_gamma_inner h hs, integral_const_mul]
  have hK := Wiener.gaussFourth_nonneg
  exact mul_le_mul_of_nonneg_left (rvsG_norm4_le h hs hHS) hK

/-- All four mark combinations: `∫∫⟪x,h y⟫⁴ dρ(x) dν(y) ≤ (K²+K) R⁴ + L² R²`. -/
lemma rvs_Q_all {P : Measure (RvsV m)} [IsProbabilityMeasure P] (hP : RvsMom P)
    (h : RvsV m →L[ℝ] RvsV m) (hs : h.IsSymmetric) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hPR : ∀ᵐ x ∂P, ‖h x‖ ≤ R)
    (hPL : ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h z.2)| ≤ L)
    (hHS : ∑ a : Fin m, ‖h (EuclideanSpace.single a 1)‖ ^ 2 ≤ R ^ 2)
    (ρ ν : Measure (RvsV m)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : ρ = P ∨ ρ = rvsGamma m) (hν : ν = P ∨ ν = rvsGamma m) :
    ∫ y, ∫ x, inner ℝ x (h y) ^ 4 ∂ρ ∂ν ≤ (Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4
      + L ^ 2 * R ^ 2 := by
  have hK := Wiener.gaussFourth_nonneg
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hR2 : 0 ≤ L ^ 2 * R ^ 2 := by positivity
  have hbig : 0 ≤ (Wiener.gaussFourth ^ 2 + Wiener.gaussFourth) * R ^ 4 := by positivity
  rcases hρ with rfl | rfl <;> rcases hν with rfl | rfl
  · have := rvsP_pair_PP hP h hs hR hL hPR hPL hHS
    linarith
  · have := rvsQ_PG hP h hs hR hPR hHS
    nlinarith [this, hK, hR4]
  · have := rvsQ_GP hP h hs hR hPR hHS
    nlinarith [this, hK, hR4]
  · have := rvsQ_GG h hs hR hHS
    nlinarith [this, hK, hR4]

end RieszChaos.ProofsB
