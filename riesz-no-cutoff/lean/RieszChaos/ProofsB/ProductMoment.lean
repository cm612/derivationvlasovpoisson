module

public import RieszChaos.ProofsB.GaussianCLTInstantiation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Second moment of a normalised iid sum in a Euclidean space

Used to control the empirical `Y` vector under the initial product law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

/-- Integrability of the identity from an L² moment. -/
lemma integrable_id_of_integral_norm_sq {μ : Measure (Euc l)} [IsFiniteMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => z) μ := by
  have hb : Integrable (fun z : Euc l => (1 : ℝ) + ‖z‖ ^ 2) μ :=
    (integrable_const (1 : ℝ)).add h2
  refine Integrable.mono' hb (continuous_id.aestronglyMeasurable) ?_
  filter_upwards with z
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- Coordinate functions are integrable for the product measure. -/
lemma integrable_coord_eval_pi {n : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (h1 : Integrable (fun z : Euc l => z) μ)
    (i : Fin (n + 1)) (a : Fin l) :
    Integrable (fun x : Fin (n + 1) → Euc l => (x i).ofLp a)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  have hint : Integrable (fun z : Euc l => z.ofLp a) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) a).integrable_comp h1
  exact integrable_comp_eval (μ := fun _ : Fin (n + 1) => μ) (i := i) hint

/-- Product of two coordinate functions on distinct coordinates factors. -/
lemma integrable_two_coord_mul_pi {n : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (h1 : Integrable (fun z : Euc l => z) μ)
    {i j : Fin (n + 1)} (hij : i ≠ j) (a : Fin l) :
    Integrable (fun x : Fin (n + 1) → Euc l => (x i).ofLp a * (x j).ofLp a)
      (Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  classical
  let ca : Euc l → ℝ := fun z => z.ofLp a
  have hca : Integrable ca μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) a).integrable_comp h1
  let f : (k : Fin (n + 1)) → Euc l → ℝ := fun k z =>
    if k = i then ca z else if k = j then ca z else 1
  have hf : ∀ k, Integrable (f k) μ := by
    intro k
    by_cases hki : k = i
    · simpa [f, hki] using hca
    · by_cases hkj : k = j
      · have hji : j ≠ i := by intro h; exact hki (hkj.trans h)
        simpa [f, hkj, hji] using hca
      · simpa [f, hki, hkj] using (integrable_const (1 : ℝ) (μ := μ))
  have hprod := Integrable.fintype_prod (μ := fun _ : Fin (n + 1) => μ) (f := f) hf
  have hfun : (fun x : Fin (n + 1) → Euc l =>
      (x i).ofLp a * (x j).ofLp a) =
      fun x => ∏ k, f k (x k) := by
    funext x
    have hsplit : ∏ k : Fin (n + 1), f k (x k) = f i (x i) * f j (x j) := by
      refine Finset.prod_eq_mul (s := Finset.univ) (f := fun k => f k (x k))
        (a := i) (b := j) hij ?_ (by simp) (by simp)
      intro c _ hc
      have hci : c ≠ i := hc.1
      have hcj : c ≠ j := hc.2
      simp [f, hci, hcj]
    rw [hsplit]
    simp [f, ca]
  rw [hfun]
  exact hprod

/-- Integral of product of two coordinate functions on distinct coordinates. -/
lemma integral_two_coord_mul_pi {n : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (h1 : Integrable (fun z : Euc l => z) μ)
    {i j : Fin (n + 1)} (hij : i ≠ j) (a : Fin l) :
    (∫ x : Fin (n + 1) → Euc l, (x i).ofLp a * (x j).ofLp a
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
      (∫ z : Euc l, z.ofLp a ∂μ) * (∫ z : Euc l, z.ofLp a ∂μ) := by
  classical
  let ca : Euc l → ℝ := fun z => z.ofLp a
  have hca : Integrable ca μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin l) a).integrable_comp h1
  let f : (k : Fin (n + 1)) → Euc l → ℝ := fun k z =>
    if k = i then ca z else if k = j then ca z else 1
  have hf : ∀ k, Integrable (f k) μ := by
    intro k
    by_cases hki : k = i
    · simpa [f, hki] using hca
    · by_cases hkj : k = j
      · have hji : j ≠ i := by intro h; exact hki (hkj.trans h)
        simpa [f, hkj, hji] using hca
      · simpa [f, hki, hkj] using (integrable_const (1 : ℝ) (μ := μ))
  have hfun : (fun x : Fin (n + 1) → Euc l =>
      (x i).ofLp a * (x j).ofLp a) =
      fun x => ∏ k, f k (x k) := by
    funext x
    have hsplit : ∏ k : Fin (n + 1), f k (x k) = f i (x i) * f j (x j) := by
      refine Finset.prod_eq_mul (s := Finset.univ) (f := fun k => f k (x k))
        (a := i) (b := j) hij ?_ (by simp) (by simp)
      intro c _ hc
      have hci : c ≠ i := hc.1
      have hcj : c ≠ j := hc.2
      simp [f, hci, hcj]
    rw [hsplit]
    simp [f, ca]
  calc
    (∫ x : Fin (n + 1) → Euc l, (x i).ofLp a * (x j).ofLp a
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ)))
        = ∫ x : Fin (n + 1) → Euc l, ∏ k, f k (x k)
            ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by rw [hfun]
    _ = ∏ k : Fin (n + 1), ∫ z : Euc l, f k z ∂μ :=
          integral_fintype_prod_eq_prod (fun k z => f k z)
    _ = (∫ z : Euc l, ca z ∂μ) * (∫ z : Euc l, ca z ∂μ) := by
          have hfi : ∫ z : Euc l, f i z ∂μ = ∫ z : Euc l, ca z ∂μ := by simp [f]
          have hfj : ∫ z : Euc l, f j z ∂μ = ∫ z : Euc l, ca z ∂μ := by
            simp [f, hij.symm]
          have hsplit : (∏ k : Fin (n + 1), ∫ z : Euc l, f k z ∂μ) =
              (∫ z : Euc l, f i z ∂μ) * (∫ z : Euc l, f j z ∂μ) := by
            refine Finset.prod_eq_mul (s := Finset.univ)
              (f := fun k => ∫ z : Euc l, f k z ∂μ) (a := i) (b := j) hij ?_ (by simp) (by simp)
            intro c _ hc
            have hci : c ≠ i := hc.1
            have hcj : c ≠ j := hc.2
            have hfc : f c = fun _ => (1 : ℝ) := by
              funext z; simp [f, hci, hcj]
            simp [hfc]
          rw [hsplit, hfi, hfj]

/-- Inner product of two distinct iid product coordinates has zero integral. -/
lemma integral_inner_eval_pi_ne {n : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (h1 : Integrable (fun z : Euc l => z) μ)
    (hmean : ∫ z : Euc l, z ∂μ = 0)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    (∫ x : Fin (n + 1) → Euc l, ⟪x i, x j⟫_ℝ
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 0 := by
  classical
  have hcoord_mean : ∀ a : Fin l, ∫ z : Euc l, z.ofLp a ∂μ = 0 := by
    intro a
    have h := integral_euc_coord h1 a
    have hzero : ((∫ z : Euc l, z ∂μ).ofLp a) = 0 := by
      rw [hmean]; simp
    have h' : ∫ z : Euc l, z.ofLp a ∂μ = ((∫ z : Euc l, z ∂μ).ofLp a) := h.symm
    rw [h', hzero]
  have hcoord_inner : ∀ x : Fin (n + 1) → Euc l,
      ⟪x i, x j⟫_ℝ = ∑ a : Fin l, (x i).ofLp a * (x j).ofLp a := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hterm : ∀ a : Fin l,
      (∫ x : Fin (n + 1) → Euc l, (x i).ofLp a * (x j).ofLp a
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 0 := by
    intro a
    rw [integral_two_coord_mul_pi h1 hij a, hcoord_mean a, mul_zero]
  have hprod_int : ∀ a : Fin l,
      Integrable (fun x : Fin (n + 1) → Euc l =>
        (x i).ofLp a * (x j).ofLp a) (Measure.pi (fun _ : Fin (n + 1) => μ)) :=
    fun a => integrable_two_coord_mul_pi h1 hij a
  calc
    (∫ x : Fin (n + 1) → Euc l, ⟪x i, x j⟫_ℝ
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ)))
        = ∫ x : Fin (n + 1) → Euc l,
            ∑ a : Fin l, (x i).ofLp a * (x j).ofLp a
            ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
            apply integral_congr_ae
            filter_upwards with x
            exact hcoord_inner x
    _ = ∑ a : Fin l, ∫ x : Fin (n + 1) → Euc l,
            (x i).ofLp a * (x j).ofLp a
            ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
            exact integral_finsetSum _ (fun a _ => hprod_int a)
    _ = 0 := by simp [hterm]

/-- Second moment of the normalised sum of iid centred vectors:
`∫ ‖s ∑_i x_i‖² = ∫ ‖z‖²` when `s² (n+1) = 1`. -/
lemma second_moment_sumNorm_v3 {n : ℕ} {μ : Measure (Euc l)}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ]
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hmean : ∫ z : Euc l, z ∂μ = 0)
    (s : ℝ) (hs : s ^ 2 * ((n + 1 : ℕ) : ℝ) = 1) :
    Integrable (fun x : Fin (n + 1) → Euc l => ‖sumNorm_v3 n s x‖ ^ 2)
        (Measure.pi (fun _ : Fin (n + 1) => μ)) ∧
      (∫ x : Fin (n + 1) → Euc l, ‖sumNorm_v3 n s x‖ ^ 2
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) =
        ∫ z : Euc l, ‖z‖ ^ 2 ∂μ := by
  classical
  let ν : Measure (Fin (n + 1) → Euc l) := Measure.pi (fun _ : Fin (n + 1) => μ)
  have h1 : Integrable (fun z : Euc l => z) μ := integrable_id_of_integral_norm_sq h2
  have hcoord2 : ∀ i : Fin (n + 1),
      Integrable (fun x : Fin (n + 1) → Euc l => ‖x i‖ ^ 2) ν := by
    intro i
    have hfun : (fun x : Fin (n + 1) → Euc l => ‖x i‖ ^ 2) =
        fun x => (fun z : Euc l => ‖z‖ ^ 2) (x i) := rfl
    rw [hfun]
    exact integrable_comp_eval (μ := fun _ : Fin (n + 1) => μ) (i := i) h2
  -- integrability of the squared norm of the finite sum
  have hsum_norm2 : Integrable (fun x : Fin (n + 1) → Euc l =>
      ‖∑ i : Fin (n + 1), x i‖ ^ 2) ν := by
    have hb : Integrable (fun x : Fin (n + 1) → Euc l =>
        ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), ‖x i‖ ^ 2) ν := by
      refine Integrable.const_mul ?_ _
      exact integrable_finsetSum _ (fun i _ => hcoord2 i)
    have hcont : Continuous (fun x : Fin (n + 1) → Euc l =>
        ‖∑ i : Fin (n + 1), x i‖ ^ 2) := by
      have hsum : Continuous (fun x : Fin (n + 1) → Euc l => ∑ i : Fin (n + 1), x i) :=
        continuous_finsetSum _ (fun i _ => continuous_apply i)
      fun_prop
    refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord_sum : ∀ a : Fin l,
        ((∑ i : Fin (n + 1), x i).ofLp a) = ∑ i : Fin (n + 1), (x i).ofLp a := by
      intro a
      simp
    calc ∑ a : Fin l, ((∑ i : Fin (n + 1), x i).ofLp a) ^ 2
        = ∑ a : Fin l, (∑ i : Fin (n + 1), (x i).ofLp a) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hcoord_sum a]
      _ ≤ ∑ a : Fin l, ((n + 1 : ℕ) : ℝ) *
            ∑ i : Fin (n + 1), ((x i).ofLp a) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            simpa [mul_comm] using sq_sum_le_card_mul_sum_sq
              (s := (Finset.univ : Finset (Fin (n + 1))))
              (f := fun i => (x i).ofLp a)
      _ = ((n + 1 : ℕ) : ℝ) *
            ∑ i : Fin (n + 1), ‖x i‖ ^ 2 := by
            calc ∑ a : Fin l, ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), ((x i).ofLp a) ^ 2
                = ((n + 1 : ℕ) : ℝ) * ∑ a : Fin l, ∑ i : Fin (n + 1), ((x i).ofLp a) ^ 2 := by
                    rw [Finset.mul_sum]
                _ = ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), ∑ a : Fin l, ((x i).ofLp a) ^ 2 := by
                    rw [Finset.sum_comm]
                _ = ((n + 1 : ℕ) : ℝ) * ∑ i : Fin (n + 1), ‖x i‖ ^ 2 := by
                    congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [EuclideanSpace.real_norm_sq_eq]
  have hsumNorm_meas : AEStronglyMeasurable
      (fun x : Fin (n + 1) → Euc l => ‖sumNorm_v3 n s x‖ ^ 2) ν := by
    have hcont : Continuous (fun x : Fin (n + 1) → Euc l => ‖sumNorm_v3 n s x‖ ^ 2) := by
      unfold sumNorm_v3
      fun_prop
    exact hcont.aestronglyMeasurable
  have hsumNorm_int : Integrable
      (fun x : Fin (n + 1) → Euc l => ‖sumNorm_v3 n s x‖ ^ 2) ν := by
    refine Integrable.mono' (hsum_norm2.const_mul (s ^ 2)) hsumNorm_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold sumNorm_v3
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hsumNorm_int, ?_⟩
  have hinner_term : ∀ i j : Fin (n + 1),
      Integrable (fun x : Fin (n + 1) → Euc l => ⟪x i, x j⟫_ℝ) ν := by
    intro i j
    have hcoord_term : ∀ a : Fin l,
        Integrable (fun x : Fin (n + 1) → Euc l =>
          (x i).ofLp a * (x j).ofLp a) ν := by
      intro a
      by_cases hij : i = j
      · subst hij
        have hfun : (fun x : Fin (n + 1) → Euc l =>
            (x i).ofLp a * (x i).ofLp a) =
            fun x => ((x i).ofLp a) ^ 2 := by funext x; ring
        rw [hfun]
        have hcont : Continuous (fun z : Euc l => (z.ofLp a) ^ 2) := by fun_prop
        have hmb : Integrable (fun z : Euc l => (z.ofLp a) ^ 2) μ := by
          refine Integrable.mono' h2 hcont.aestronglyMeasurable ?_
          filter_upwards with z
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hcoord : |z.ofLp a| ≤ ‖z‖ := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x := z) a)
          rw [← sq_abs (z.ofLp a)]
          exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
        exact integrable_comp_eval (μ := fun _ : Fin (n + 1) => μ) (i := i) hmb
      · exact integrable_two_coord_mul_pi h1 hij a
    have hinner_fun : (fun x : Fin (n + 1) → Euc l => ⟪x i, x j⟫_ℝ) =
        fun x => ∑ a : Fin l, (x i).ofLp a * (x j).ofLp a := by
      funext x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hinner_fun]
    exact integrable_finsetSum _ fun a _ => hcoord_term a
  have hinner_diag : ∀ i : Fin (n + 1),
      (∫ x : Fin (n + 1) → Euc l, ⟪x i, x i⟫_ℝ ∂ν) =
        ∫ z : Euc l, ‖z‖ ^ 2 ∂μ := by
    intro i
    have hfun : (fun x : Fin (n + 1) → Euc l => ⟪x i, x i⟫_ℝ) =
        fun x => (fun z : Euc l => ‖z‖ ^ 2) (x i) := by
      funext x
      rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    exact integral_comp_eval (μ := fun _ : Fin (n + 1) => μ) (i := i)
      (continuous_norm.pow 2).aestronglyMeasurable
  have hexpand : ∀ x : Fin (n + 1) → Euc l,
      ‖∑ i : Fin (n + 1), x i‖ ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ⟪x i, x j⟫_ℝ := by
    intro x
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have hInt_sum : (∫ x : Fin (n + 1) → Euc l,
      ‖∑ i : Fin (n + 1), x i‖ ^ 2 ∂ν) =
      ((n + 1 : ℕ) : ℝ) * (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) := by
    calc
      (∫ x : Fin (n + 1) → Euc l, ‖∑ i : Fin (n + 1), x i‖ ^ 2 ∂ν)
          = ∫ x : Fin (n + 1) → Euc l,
              ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ⟪x i, x j⟫_ℝ ∂ν := by
              apply integral_congr_ae
              filter_upwards with x
              exact hexpand x
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ∫ x : Fin (n + 1) → Euc l, ⟪x i, x j⟫_ℝ ∂ν := by
              rw [integral_finsetSum _ (fun i _ =>
                integrable_finsetSum _ (fun j _ => hinner_term i j))]
              refine Finset.sum_congr rfl fun i _ => ?_
              exact integral_finsetSum _ (fun j _ => hinner_term i j)
      _ = ∑ i : Fin (n + 1), ∫ x : Fin (n + 1) → Euc l, ⟪x i, x i⟫_ℝ ∂ν := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · intro j _ hji
                exact integral_inner_eval_pi_ne h1 hmean (Ne.symm hji)
              · intro hi; simp at hi
      _ = ∑ i : Fin (n + 1), ∫ z : Euc l, ‖z‖ ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun i _ => hinner_diag i
      _ = ((n + 1 : ℕ) : ℝ) * (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
  have hnorm_eq : (fun x : Fin (n + 1) → Euc l => ‖sumNorm_v3 n s x‖ ^ 2) =
      fun x => s ^ 2 * ‖∑ i : Fin (n + 1), x i‖ ^ 2 := by
    funext x
    unfold sumNorm_v3
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_eq, integral_const_mul, hInt_sum, ← mul_assoc, hs, one_mul]

end

end RieszChaos.PathLossMixture
