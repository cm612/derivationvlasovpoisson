module

public import RieszChaos.ProofsB.SoftReverse.RvsSamDefs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Gaussian.Fernique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The form over `S` as a double sum with the diagonal removed. -/
lemma rvsForm_eq_sub {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N))
    (x : Fin N → RvsV m) :
    rvsForm h S x = (1 / 2 : ℝ) * ((S.card : ℝ)⁻¹ *
      (∑ i ∈ S, ∑ j ∈ S, inner ℝ (x i) (h (x j)) - ∑ i ∈ S, inner ℝ (x i) (h (x i)))) := by
  unfold rvsForm
  have hh : ∀ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (x i) (h (x j))
      = ∑ j ∈ S, inner ℝ (x i) (h (x j)) - inner ℝ (x i) (h (x i)) :=
    fun i hi => Finset.sum_erase_eq_sub hi
  rw [Finset.sum_congr rfl hh, Finset.sum_sub_distrib]

/-- Reindexing a finset sum along the increasing enumeration of `S`. -/
lemma sum_orderEmb {β : Type*} [AddCommMonoid β] {N n : ℕ} (S : Finset (Fin N))
    (hS : S.card = n) (F : Fin N → β) :
    ∑ i ∈ S, F i = ∑ j : Fin n, F (S.orderEmbOfFin hS j) := by
  have hmap := Finset.map_orderEmbOfFin_univ S hS
  calc ∑ i ∈ S, F i = ∑ i ∈ (univ : Finset (Fin n)).map (S.orderEmbOfFin hS).toEmbedding,
        F i := by
        rw [hmap]
    _ = ∑ j : Fin n, F (S.orderEmbOfFin hS j) := Finset.sum_map _ _ _

/-- The form over `S` equals the form over all labels of the enumerated sub-family. -/
lemma rvsForm_transfer {m N n : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N))
    (hS : S.card = n) (x : Fin N → RvsV m) :
    rvsForm h S x = rvsForm h univ (fun j => x (S.orderEmbOfFin hS j)) := by
  rw [rvsForm_eq_sub, rvsForm_eq_sub, Finset.card_univ, Fintype.card_fin, hS]
  simp only [sum_orderEmb S hS]

/-- Marginal of the product Gaussian on the labels `S` (enumerated increasingly). -/
lemma rvs_samg_marg {m N n : ℕ} (S : Finset (Fin N)) (hS : S.card = n) :
    (Measure.pi fun _ : Fin N => rvsGamma m).map
        (fun x : Fin N → RvsV m => fun j : Fin n => x (S.orderEmbOfFin hS j))
      = Measure.pi fun _ : Fin n => rvsGamma m := by
  classical
  set ι := S.orderEmbOfFin hS with hι
  have hinj : Function.Injective ι := ι.injective
  have hΦ : Measurable (fun x : Fin N → RvsV m => fun j : Fin n => x (ι j)) := by
    fun_prop
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  set t : Fin N → Set (RvsV m) := fun i =>
    if hi : ∃ j, ι j = i then s hi.choose else univ with ht
  have hex : ∀ j : Fin n, ∃ j', ι j' = ι j := fun j => ⟨j, rfl⟩
  have hts : ∀ j : Fin n, t (ι j) = s j := by
    intro j
    simp only [ht]
    rw [dif_pos (hex j)]
    congr 1
    exact hinj (Exists.choose_spec (hex j))
  have hpre : (fun x : Fin N → RvsV m => fun j : Fin n => x (ι j)) ⁻¹' univ.pi s
      = univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hx i
      by_cases hi : ∃ j, ι j = i
      · have h1 : x (ι hi.choose) ∈ s hi.choose := hx hi.choose
        rw [hi.choose_spec] at h1
        simp only [ht, dif_pos hi]
        exact h1
      · simp only [ht, dif_neg hi, Set.mem_univ]
    · intro hx j
      have h1 := hx (ι j)
      simp only [ht] at h1
      rw [dif_pos (hex j)] at h1
      have hc : (hex j).choose = j := hinj (Exists.choose_spec (hex j))
      rw [hc] at h1
      exact h1
  rw [hpre, Measure.pi_pi]
  have hc : ∏ i ∈ (univ : Finset (Fin n)).map ι.toEmbedding, rvsGamma m (t i)
      = ∏ i : Fin N, rvsGamma m (t i) := by
    refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hni : ¬ ∃ j, ι j = i := fun ⟨j, hj⟩ =>
      hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
    have htu : t i = univ := by
      rw [ht]
      exact dif_neg hni
    rw [htu, measure_univ]
  rw [← hc, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ => congrArg (rvsGamma m) (hts j)

/-- Operator bound for a single pairing `⟪u, h v⟫`. -/
lemma rvs_inner_h_le {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (u v : RvsV m) :
    |inner ℝ u (h v)| ≤ ‖h‖ * ‖u‖ * ‖v‖ := by
  have h1 := abs_real_inner_le_norm u (h v)
  have h2 : ‖h v‖ ≤ ‖h‖ * ‖v‖ := h.le_opNorm v
  calc |inner ℝ u (h v)| ≤ ‖u‖ * ‖h v‖ := h1
    _ ≤ ‖u‖ * (‖h‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg u)
    _ = ‖h‖ * ‖u‖ * ‖v‖ := by ring

lemma nat_inv_sqrt_le_one (n : ℕ) : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hn1
    exact inv_le_one_of_one_le₀ this

lemma nat_inv_le_one (n : ℕ) : (n : ℝ)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

/-- Bound on the form over all labels: `|rvsForm h univ y| ≤ ‖h‖ T²`, `T = Σ ‖y_i‖`. -/
lemma rvs_form_univ_bound {m n : ℕ} (h : RvsV m →L[ℝ] RvsV m) (y : Fin n → RvsV m) :
    |rvsForm h univ y| ≤ ‖h‖ * (∑ i, ‖y i‖) ^ 2 := by
  rw [rvsForm_eq_sub, Finset.card_univ, Fintype.card_fin]
  set T := ∑ i, ‖y i‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hEq : ∑ i, ∑ j, ‖h‖ * ‖y i‖ * ‖y j‖ = ‖h‖ * T ^ 2 := by
    rw [sq, hT, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : |∑ i, ∑ j, inner ℝ (y i) (h (y j))| ≤ ‖h‖ * T ^ 2 := by
    calc |∑ i, ∑ j, inner ℝ (y i) (h (y j))| ≤ ∑ i, |∑ j, inner ℝ (y i) (h (y j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ‖h‖ * ‖y i‖ * ‖y j‖ := Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            rvs_inner_h_le h _ _)
      _ = ‖h‖ * T ^ 2 := hEq
  have hB : |∑ i, inner ℝ (y i) (h (y i))| ≤ ‖h‖ * T ^ 2 := by
    calc |∑ i, inner ℝ (y i) (h (y i))| ≤ ∑ i, |inner ℝ (y i) (h (y i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ‖h‖ * ‖y i‖ * ‖y j‖ := by
          refine Finset.sum_le_sum fun i _ => (rvs_inner_h_le h _ _).trans ?_
          exact Finset.single_le_sum (f := fun j => ‖h‖ * ‖y i‖ * ‖y j‖)
            (fun j _ => by positivity) (Finset.mem_univ i)
      _ = ‖h‖ * T ^ 2 := hEq
  have hc0 : 0 ≤ ‖h‖ * T ^ 2 := by positivity
  have hA' := abs_le.1 hA
  have hB' := abs_le.1 hB
  have hinv0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hinv1 := nat_inv_le_one n
  set X := ∑ i, ∑ j, inner ℝ (y i) (h (y j)) - ∑ i, inner ℝ (y i) (h (y i)) with hX
  have hXl : -(2 * (‖h‖ * T ^ 2)) ≤ X := by rw [hX]; linarith [hA'.1, hB'.2]
  have hXu : X ≤ 2 * (‖h‖ * T ^ 2) := by rw [hX]; linarith [hA'.2, hB'.1]
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hinv0 (by linarith : (0 : ℝ) ≤ X + 2 * (‖h‖ * T ^ 2)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (n : ℝ)⁻¹) hc0]
  · nlinarith [mul_nonneg hinv0 (by linarith : (0 : ℝ) ≤ 2 * (‖h‖ * T ^ 2) - X),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (n : ℝ)⁻¹) hc0]

/-- Bound on the quadratic term at the normalised sum. -/
lemma rvs_quad_bound {m n : ℕ} (h : RvsV m →L[ℝ] RvsV m) (y : Fin n → RvsV m) :
    |rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)|
      ≤ ‖h‖ * (∑ i, ‖y i‖) ^ 2 + |LinearMap.trace ℝ (RvsV m) h.toLinearMap| := by
  set T := ∑ i, ‖y i‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => norm_nonneg _
  set z := (Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i with hz
  have hzn : ‖z‖ ≤ T := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖∑ i, y i‖ ≤ T := norm_sum_le _ _
    have h2 := nat_inv_sqrt_le_one n
    have h3 : (Real.sqrt (n : ℝ))⁻¹ * ‖∑ i, y i‖ ≤ 1 * T :=
      mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
    linarith
  have hzz : ‖z‖ * ‖z‖ ≤ T ^ 2 := by
    nlinarith [norm_nonneg z]
  have hin := rvs_inner_h_le h z z
  have hq : |inner ℝ z (h z)| ≤ ‖h‖ * T ^ 2 := by
    calc |inner ℝ z (h z)| ≤ ‖h‖ * ‖z‖ * ‖z‖ := hin
      _ = ‖h‖ * (‖z‖ * ‖z‖) := by ring
      _ ≤ ‖h‖ * T ^ 2 := mul_le_mul_of_nonneg_left hzz (norm_nonneg _)
  unfold rvsQuad
  have hq' := abs_le.1 hq
  have hT2 : 0 ≤ ‖h‖ * T ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (LinearMap.trace ℝ (RvsV m) h.toLinearMap),
    neg_abs_le (LinearMap.trace ℝ (RvsV m) h.toLinearMap),
    le_abs_self (LinearMap.trace ℝ (RvsV m) h.toLinearMap)]

/-- Fourth moment of the standard Gaussian on `V`. -/
lemma rvs_gauss_pow4_int {m : ℕ} : Integrable (fun v : RvsV m => ‖v‖ ^ 4) (rvsGamma m) := by
  have h := ProbabilityTheory.IsGaussian.memLp_id (rvsGamma m) ((4 : ℕ) : ENNReal) (by simp)
  simpa using h.integrable_norm_pow'

/-- Sum of fourth moments of the coordinates under the product Gaussian. -/
lemma rvs_pi_pow4_int {m n : ℕ} :
    Integrable (fun y : Fin n → RvsV m => ∑ i, ‖y i‖ ^ 4)
      (Measure.pi fun _ : Fin n => rvsGamma m) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have h1 : Integrable (fun v : RvsV m => ‖v‖ ^ 4)
      (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => rvsGamma m)) := by
    rw [(measurePreserving_eval (fun _ : Fin n => rvsGamma m) i).map_eq]
    exact rvs_gauss_pow4_int
  exact (integrable_map_measure
    (by fun_prop : Measurable (fun v : RvsV m => ‖v‖ ^ 4)).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 h1

lemma rvs_diag_cont {m n : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Continuous (fun y : Fin n → RvsV m => (rvsForm h univ y
      - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)) ^ 2) := by
  unfold rvsForm rvsQuad
  fun_prop

/-- The squared discrepancy over all labels is integrable under the product Gaussian. -/
lemma rvs_diag_int {m n : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Integrable (fun y : Fin n → RvsV m => (rvsForm h univ y
      - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)) ^ 2)
      (Measure.pi fun _ : Fin n => rvsGamma m) := by
  refine Integrable.mono' (g := fun y : Fin n → RvsV m =>
      8 * ‖h‖ ^ 2 * (n : ℝ) ^ 3 * (∑ i, ‖y i‖ ^ 4)
        + 2 * (LinearMap.trace ℝ (RvsV m) h.toLinearMap) ^ 2)
    ((rvs_pi_pow4_int (m := m) (n := n)).const_mul _ |>.add (integrable_const _))
    (rvs_diag_cont h).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  set T := ∑ i, ‖y i‖ with hT
  set G := ∑ i, ‖y i‖ ^ 4 with hG
  set tr := LinearMap.trace ℝ (RvsV m) h.toLinearMap with htr
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hD : |rvsForm h univ y - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)|
      ≤ 2 * (‖h‖ * T ^ 2) + |tr| := by
    have h2 := abs_le.1 (rvs_form_univ_bound h y)
    have h3 := abs_le.1 (rvs_quad_bound h y)
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hsq : (rvsForm h univ y - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)) ^ 2
      ≤ (2 * (‖h‖ * T ^ 2) + |tr|) ^ 2 := by
    rw [← sq_abs (rvsForm h univ y - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i))]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set Q := ∑ i, ‖y i‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => by positivity
  have hT2 : T ^ 2 ≤ (n : ℝ) * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => ‖y i‖)
    simpa [Finset.card_univ, Fintype.card_fin, hT, hQ] using this
  have hQ2 : Q ^ 2 ≤ (n : ℝ) * G := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun i => ‖y i‖ ^ 2)
    have hG' : ∑ i, (‖y i‖ ^ 2) ^ 2 = G := Finset.sum_congr rfl fun i _ => by ring
    simpa [Finset.card_univ, Fintype.card_fin, hQ, hG', hG] using this
  have hT4 : T ^ 4 ≤ (n : ℝ) ^ 3 * G := by
    calc T ^ 4 = (T ^ 2) ^ 2 := by ring
      _ ≤ ((n : ℝ) * Q) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hT2 2
      _ = (n : ℝ) ^ 2 * Q ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * G) := mul_le_mul_of_nonneg_left hQ2 (sq_nonneg _)
      _ = (n : ℝ) ^ 3 * G := by ring
  have hA : ‖h‖ ^ 2 * T ^ 4 ≤ ‖h‖ ^ 2 * ((n : ℝ) ^ 3 * G) :=
    mul_le_mul_of_nonneg_left hT4 (sq_nonneg _)
  have hfin : (2 * (‖h‖ * T ^ 2) + |tr|) ^ 2 ≤ 8 * ‖h‖ ^ 2 * (n : ℝ) ^ 3 * G + 2 * tr ^ 2 := by
    nlinarith [sq_nonneg (2 * (‖h‖ * T ^ 2) - |tr|), sq_abs tr]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

/-- Transfer of the diagonal estimate to a finite label set `S` of size `n ≥ 1`. -/
lemma rvs_samg_diag {m M : ℕ} (hD : RvsDiagStmt) (S : Finset (Fin M))
    (h : RvsV m →L[ℝ] RvsV m) (hsym : RvsSymm h) (hS : 0 < S.card) :
    Integrable (fun x : Fin M → RvsV m => (rvsForm h S x
        - rvsQuad h ((Real.sqrt (S.card : ℝ))⁻¹ • ∑ i ∈ S, x i)) ^ 2)
      (Measure.pi fun _ : Fin M => rvsGamma m) ∧
    ∫ x, (rvsForm h S x
        - rvsQuad h ((Real.sqrt (S.card : ℝ))⁻¹ • ∑ i ∈ S, x i)) ^ 2
      ∂(Measure.pi fun _ : Fin M => rvsGamma m) ≤ rvsHS h / (S.card : ℝ) := by
  obtain ⟨n, hSn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
  rw [hSn] at hS ⊢
  have hFc := rvs_diag_cont (m := m) (n := n) h
  have hΦ : Measurable (fun x : Fin M → RvsV m => fun j : Fin n => x (S.orderEmbOfFin hSn j)) := by
    fun_prop
  have hmarg := rvs_samg_marg (m := m) S hSn
  have hmap : Integrable (fun y : Fin n → RvsV m => (rvsForm h univ y
      - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)) ^ 2)
      (Measure.map (fun x : Fin M → RvsV m => fun j : Fin n => x (S.orderEmbOfFin hSn j))
        (Measure.pi fun _ : Fin M => rvsGamma m)) := by
    rw [hmarg]
    exact rvs_diag_int h
  have hfun : (fun x : Fin M → RvsV m => (rvsForm h S x
      - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ S, x i)) ^ 2)
      = fun x => (rvsForm h univ (fun j : Fin n => x (S.orderEmbOfFin hSn j))
        - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ j : Fin n, x (S.orderEmbOfFin hSn j))) ^ 2 := by
    funext x
    rw [rvsForm_transfer h S hSn x, sum_orderEmb S hSn x]
  have hval : ∫ x, (rvsForm h S x
      - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ S, x i)) ^ 2
      ∂(Measure.pi fun _ : Fin M => rvsGamma m)
      = ∫ y, (rvsForm h univ y - rvsQuad h ((Real.sqrt (n : ℝ))⁻¹ • ∑ i, y i)) ^ 2
        ∂(Measure.pi fun _ : Fin n => rvsGamma m) := by
    rw [hfun, ← hmarg, integral_map hΦ.aemeasurable hFc.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact (integrable_map_measure hFc.aestronglyMeasurable hΦ.aemeasurable).1 hmap
  · rw [hval]
    exact hD m n h hsym hS

end RieszChaos.ProofsB
