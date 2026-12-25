module

public import ChaosF.Section6.PredDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Generic analytic lemmas for `marker_mean`. -/

@[expose] public section

namespace ChaosF.S7

open Set MeasureTheory
open CoulombCutoff (Pos)
open scoped ContDiff

theorem mkr_bernoulli (q : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + (q : ℝ) * x ^ (q - 1) * y ≤ (x + y) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [← pow_succ] at h1
    cases q with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel] at h1 ⊢
      refine le_trans ?_ h1
      have h2 : 0 ≤ ((r + 1 : ℕ) : ℝ) * x ^ r * y * y := by positivity
      push_cast at h2 ⊢
      have h3 : (x ^ (r + 1) + ((r:ℝ) + 1) * x ^ r * y) * (x + y) =
          x ^ (r + 1 + 1) + ((r:ℝ) + 1 + 1) * x ^ (r + 1) * y + ((r:ℝ) + 1) * x ^ r * y * y := by ring
      rw [h3]
      linarith

/-- Jets of a finite product of functions with values in `[0,1]`. -/
theorem mkr_prod_jets {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (f : ι → E → ℝ) (a : ι → ℝ)
    (hf : ∀ k ∈ S, ContDiff ℝ ∞ (f k)) (h01 : ∀ k ∈ S, ∀ x, 0 ≤ f k x ∧ f k x ≤ 1)
    (ha : ∀ k ∈ S, 0 ≤ a k)
    (x : E) (hj : ∀ k ∈ S, ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i (f k) x‖ ≤ a k) :
    ContDiff ℝ ∞ (fun x => ∏ k ∈ S, f k x) ∧
    ∀ m ≤ 8, ‖iteratedFDeriv ℝ m (fun x => ∏ k ∈ S, f k x) x‖ ≤
      (1 + 256 * ∑ k ∈ S, a k) ^ m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const, fun m hm => ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero, add_zero, one_pow]
    cases m with
    | zero => simp
    | succ m => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp
  | insert k S hk ih =>
    have hf' := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have h01' := fun l hl => h01 l (Finset.mem_insert_of_mem hl)
    have ha' := fun l hl => ha l (Finset.mem_insert_of_mem hl)
    have hj' := fun l hl => hj l (Finset.mem_insert_of_mem hl)
    obtain ⟨hP, hPj⟩ := ih hf' h01' ha' hj'
    have hfk := hf k (Finset.mem_insert_self _ _)
    have hak := ha k (Finset.mem_insert_self _ _)
    have he : (fun x => ∏ l ∈ insert k S, f l x) = fun x => (∏ l ∈ S, f l x) * f k x := by
      funext x
      rw [Finset.prod_insert hk, mul_comm]
    rw [he, Finset.sum_insert hk]
    refine ⟨hP.mul hfk, fun m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [norm_iteratedFDeriv_zero, pow_zero]
      have h1 := h01 k (Finset.mem_insert_self _ _) x
      have h2 : 0 ≤ ∏ l ∈ S, f l x := Finset.prod_nonneg fun l hl => (h01' l hl x).1
      have h3 : ∏ l ∈ S, f l x ≤ 1 :=
        Finset.prod_le_one₀ (fun l hl => (h01' l hl x).1) (fun l hl => (h01' l hl x).2)
      rw [Real.norm_of_nonneg (mul_nonneg h2 h1.1)]
      exact (mul_le_of_le_one_left h1.1 h3).trans h1.2
    set A := ∑ l ∈ S, a l with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg ha'
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hP hfk x (n := m)
      (by exact_mod_cast le_top)
    refine hmul.trans ?_
    rw [Finset.sum_range_succ]
    have hlast : (m.choose m : ℝ) * ‖iteratedFDeriv ℝ m (fun x => ∏ l ∈ S, f l x) x‖ *
        ‖iteratedFDeriv ℝ (m - m) (f k) x‖ ≤ (1 + 256 * A) ^ m := by
      rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, norm_iteratedFDeriv_zero]
      have h1 := h01 k (Finset.mem_insert_self _ _) x
      have : ‖f k x‖ ≤ 1 := by rw [Real.norm_of_nonneg h1.1]; exact h1.2
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (hPj m hm)
    have hrest : ∑ i ∈ Finset.range m, (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x => ∏ l ∈ S, f l x) x‖ * ‖iteratedFDeriv ℝ (m - i) (f k) x‖
        ≤ (2 ^ m * a k) * (1 + 256 * A) ^ (m - 1) := by
      have hterm : ∀ i ∈ Finset.range m, (m.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun x => ∏ l ∈ S, f l x) x‖ * ‖iteratedFDeriv ℝ (m - i) (f k) x‖
          ≤ (m.choose i : ℝ) * ((1 + 256 * A) ^ (m - 1) * a k) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
        · exact (hPj i (by omega)).trans (pow_le_pow_right₀ (by linarith) (by omega))
        · exact hj k (Finset.mem_insert_self _ _) (m - i) (by omega) (by omega)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hc : ∑ i ∈ Finset.range m, (m.choose i : ℝ) ≤ 2 ^ m := by
        have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (m.choose i : ℝ))
          (Finset.range_mono (Nat.le_succ m)) (fun _ _ _ => by positivity)
        refine h.trans (le_of_eq ?_)
        exact_mod_cast Nat.sum_range_choose m
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    refine (add_le_add hrest hlast).trans ?_
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    ·
      rw [Nat.add_sub_cancel]
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 256 * ((n + 1 : ℕ) : ℝ) := by
        have : n ≤ 7 := by omega
        interval_cases n <;> norm_num
      have hB : 0 ≤ 1 + 256 * A := by linarith
      have hbern := mkr_bernoulli (n + 1) (1 + 256 * A) (256 * a k) hB (by positivity)
      rw [Nat.add_sub_cancel] at hbern
      rw [show 1 + 256 * (a k + A) = 1 + 256 * A + 256 * a k by ring]
      refine le_trans ?_ hbern
      have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hak (pow_nonneg hB n))
      nlinarith [h5]

/-- Difference of two products of numbers in `[0,1]`. -/
theorem mkr_prod_diff {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ k ∈ S, 0 ≤ a k ∧ a k ≤ 1) (hb : ∀ k ∈ S, 0 ≤ b k ∧ b k ≤ 1) :
    |∏ k ∈ S, a k - ∏ k ∈ S, b k| ≤ ∑ k ∈ S, |a k - b k| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have ha' := fun l hl => ha l (Finset.mem_insert_of_mem hl)
    have hb' := fun l hl => hb l (Finset.mem_insert_of_mem hl)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    have h1 := ha k (Finset.mem_insert_self _ _)
    have hQ0 : 0 ≤ ∏ l ∈ S, b l := Finset.prod_nonneg fun l hl => (hb' l hl).1
    have hQ1 : ∏ l ∈ S, b l ≤ 1 :=
      Finset.prod_le_one₀ (fun l hl => (hb' l hl).1) (fun l hl => (hb' l hl).2)
    have he : a k * ∏ l ∈ S, a l - b k * ∏ l ∈ S, b l =
        a k * (∏ l ∈ S, a l - ∏ l ∈ S, b l) + (a k - b k) * ∏ l ∈ S, b l := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg hQ0, add_comm (|a k - b k|)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h1.2).trans (ih ha' hb'))
      (mul_le_of_le_one_right (abs_nonneg _) hQ1)

/-! ## The residual of the finite-difference affine interpolation -/

/-- The three unit vectors. -/
noncomputable def mkr_unit (k : Fin 3) : Pos := EuclideanSpace.single k 1

theorem mkr_unit_norm (k : Fin 3) : ‖mkr_unit k‖ = 1 := by
  simp [mkr_unit]

/-- The linear part of the finite-difference interpolation of `f`. -/
noncomputable def mkr_lin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pos → V) : Pos →L[ℝ] V :=
  ∑ k : Fin 3, (EuclideanSpace.proj k : Pos →L[ℝ] ℝ).smulRight (f (mkr_unit k) - f 0)

theorem mkr_lin_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pos → V) (x : Pos) :
    mkr_lin f x = ∑ k : Fin 3, x k • (f (mkr_unit k) - f 0) := by
  unfold mkr_lin
  simp [ContinuousLinearMap.smulRight_apply]

theorem mkr_coord_le (x : Pos) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k

theorem mkr_lin_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pos → V) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ k, ‖f (mkr_unit k) - f 0‖ ≤ c) : ‖mkr_lin f‖ ≤ 3 * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [mkr_lin_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ‖x k • (f (mkr_unit k) - f 0)‖ ≤ ‖x‖ * c := by
    intro k _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (mkr_coord_le x k) (h k) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The residual of the interpolation. -/
noncomputable def mkr_res {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pos → V) (x : Pos) : V :=
  f x - f 0 - mkr_lin f x

/-- If `f` is `ε`-close to affine on the ball, the residual is at most `10 ε`. -/
theorem mkr_res_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Pos → V) (A : Pos →L[ℝ] V)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ y : Pos, ‖y‖ < 3 → ‖f y - f 0 - A y‖ ≤ ε) (x : Pos) (hx : ‖x‖ < 3) :
    ‖mkr_res f x‖ ≤ 10 * ε := by
  have hA : A x = ∑ k : Fin 3, x k • A (mkr_unit k) := by
    have hx' : x = ∑ k : Fin 3, x k • mkr_unit k := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
      simpa [mkr_unit] using this.symm
    conv_lhs => rw [hx']
    rw [map_sum]
    simp only [map_smul]
  have he : mkr_res f x = (f x - f 0 - A x) -
      ∑ k : Fin 3, x k • (f (mkr_unit k) - f 0 - A (mkr_unit k)) := by
    unfold mkr_res
    rw [mkr_lin_apply, hA]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hs : ‖∑ k : Fin 3, x k • (f (mkr_unit k) - f 0 - A (mkr_unit k))‖ ≤ 9 * ε := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        ‖x k • (f (mkr_unit k) - f 0 - A (mkr_unit k))‖ ≤ 3 * ε := by
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((mkr_coord_le x k).trans hx.le)
        (h _ (by rw [mkr_unit_norm]; norm_num)) (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum this).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  linarith [h x hx]

/-! ## The one-sided comparison -/

/-- `∫ A ⟨D,S⟩` against an approximating amplitude `b` below the bump `ψ`. -/
theorem mkr_one_side (A b ψ : Pos → ℝ) (D S : Pos → Pos) (S₀ : Pos) (E C δ E₀ L : ℝ)
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hψ : ∀ x, 0 ≤ ψ x)
    (hA : Measurable A) (hb : Measurable b) (hD : Measurable D) (hS : Measurable S)
    (hb0 : ∀ x, 0 ≤ b x) (hbψ : ∀ x, b x ≤ ψ x) (hAb : ∀ x, |A x - b x| ≤ E * ψ x)
    (hSb : ∀ x, ‖S x‖ ≤ C) (hSd : ∀ x, ‖S x - S₀‖ ≤ δ)
    (hI : Integrable (fun x => ψ x * ‖D x‖)) (hL : ∫ x, ψ x * ‖D x‖ ≤ L)
    (hsign : ‖∫ x, b x • D x‖ ≤ E₀) :
    |∫ x, A x * inner ℝ (D x) (S x)| ≤ E₀ * ‖S₀‖ + (E * C + δ) * L := by
  have hbD : Integrable (fun x => b x • D x) := by
    refine hI.mono' (hb.smul hD).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hb0 x)]
    exact mul_le_mul_of_nonneg_right (hbψ x) (norm_nonneg _)
  have hmain : Integrable (fun x => b x * inner ℝ (D x) S₀) := by
    have := (hbD.inner_const (𝕜 := ℝ) S₀)
    simpa only [real_inner_smul_left] using this
  have hrem : ∀ x, ‖A x * inner ℝ (D x) (S x) - b x * inner ℝ (D x) S₀‖ ≤
      (E * C + δ) * (ψ x * ‖D x‖) := by
    intro x
    have he : A x * inner ℝ (D x) (S x) - b x * inner ℝ (D x) S₀ =
        (A x - b x) * inner ℝ (D x) (S x) + b x * inner ℝ (D x) (S x - S₀) := by
      rw [inner_sub_right]; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hb0 x)]
    have h1 : |A x - b x| * ‖inner ℝ (D x) (S x)‖ ≤ (E * ψ x) * (‖D x‖ * C) :=
      mul_le_mul (hAb x) ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hSb x) (norm_nonneg _))) (norm_nonneg _) (mul_nonneg hE (hψ x))
    have h2 : b x * ‖inner ℝ (D x) (S x - S₀)‖ ≤ ψ x * (‖D x‖ * δ) :=
      mul_le_mul (hbψ x) ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hSd x) (norm_nonneg _))) (norm_nonneg _) (hψ x)
    refine (add_le_add h1 h2).trans_eq (by ring)
  have hrI : Integrable (fun x => A x * inner ℝ (D x) (S x) - b x * inner ℝ (D x) S₀) := by
    refine (hI.const_mul (E * C + δ)).mono' ?_ (ae_of_all _ hrem)
    exact ((hA.mul (hD.inner hS)).sub (hb.mul (hD.inner measurable_const))).aestronglyMeasurable
  have hsplit : (∫ x, A x * inner ℝ (D x) (S x)) = (∫ x, b x * inner ℝ (D x) S₀) +
      ∫ x, (A x * inner ℝ (D x) (S x) - b x * inner ℝ (D x) S₀) := by
    rw [← integral_add hmain hrI]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hm : (∫ x, b x * inner ℝ (D x) S₀) = inner ℝ (∫ x, b x • D x) S₀ := by
    rw [real_inner_comm, ← integral_inner hbD S₀]
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [real_inner_smul_right, real_inner_comm])
  rw [hsplit, hm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsign (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hI.const_mul (E * C + δ)) (ae_of_all _ hrem)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hL (by positivity)

end ChaosF.S7
