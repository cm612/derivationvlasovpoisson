module
public import ThermalChaos.Infra.OneSided.Martingale
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-- OD helper: column facts `x ↦ centred(x, y)` (symmetry of `centered`). -/
theorem oa_col_facts {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (y : α) :
    Integrable (fun x => centered ν h x y) ν ∧ (∫ x, centered ν h x y ∂ν) = 0 ∧
      Integrable (fun x => centered ν h x y ^ 2) ν ∧ (∫ x, centered ν h x y ^ 2 ∂ν) ≤ 16 * v ∧
      (∫ x, |centered ν h x y| ∂ν) ≤ 4 * b := by
  have hsym : (fun x => centered ν h x y) = centered ν h y :=
    funext fun x => ((ob_centered_basic ν h b v hh).2 x y).1
  have hsym2 : (fun x => centered ν h x y ^ 2) = fun x => centered ν h y x ^ 2 :=
    funext fun x => by rw [((ob_centered_basic ν h b v hh).2 x y).1]
  have hsym3 : (fun x => |centered ν h x y|) = fun x => |centered ν h y x| :=
    funext fun x => by rw [((ob_centered_basic ν h b v hh).2 x y).1]
  have hcol := ob_centered_row ν h b v hh y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsym]; exact hcol.1
  · rw [hsym]; exact hcol.2.1
  · rw [hsym2]; exact hcol.2.2.2.1
  · rw [hsym2]; exact hcol.2.2.2.2
  · rw [hsym3]; exact hcol.2.2.1

/-- OD helper: a product of two column terms on `Fin n → α` is integrable and its integral is at most
`16 v` on the diagonal and `0` off it. -/
theorem oa_pi_prod_term {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (n : ℕ) (y : α) (i j : Fin n) :
    Integrable (fun X : Fin n → α => centered ν h (X i) y * centered ν h (X j) y) (Measure.pi fun _ : Fin n => ν) ∧
      ∫ X, centered ν h (X i) y * centered ν h (X j) y ∂(Measure.pi fun _ : Fin n => ν)
        ≤ if i = j then 16 * v else 0 := by
  obtain ⟨hc1, hc0, hc2, hc2v, -⟩ := oa_col_facts ν h b v hh y
  let g : Fin n → α → ℝ := fun k x =>
    (if k = i then centered ν h x y else 1) * (if k = j then centered ν h x y else 1)
  have hprodeq : ∀ X : Fin n → α, centered ν h (X i) y * centered ν h (X j) y = ∏ k, g k (X k) := by
    intro X
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have hgi : ∀ k, Integrable (g k) ν := by
    intro k
    by_cases hki : k = i
    · by_cases hkj : k = j
      · have e : g k = fun x => centered ν h x y ^ 2 := by
          funext x; simp only [g]; rw [if_pos hki, if_pos hkj, sq]
        rw [e]; exact hc2
      · have e : g k = fun x => centered ν h x y := by
          funext x; simp only [g]; rw [if_pos hki, if_neg hkj, mul_one]
        rw [e]; exact hc1
    · by_cases hkj : k = j
      · have e : g k = fun x => centered ν h x y := by
          funext x; simp only [g]; rw [if_neg hki, if_pos hkj, one_mul]
        rw [e]; exact hc1
      · have e : g k = fun _ => (1 : ℝ) := by
          funext x; simp only [g]; rw [if_neg hki, if_neg hkj, mul_one]
        rw [e]; exact integrable_const 1
  have hint : Integrable (fun X : Fin n → α => ∏ k, g k (X k)) (Measure.pi fun _ : Fin n => ν) :=
    Integrable.fintype_prod (fun k => hgi k)
  have hfun : (fun X : Fin n → α => centered ν h (X i) y * centered ν h (X j) y)
      = fun X => ∏ k, g k (X k) := funext hprodeq
  refine ⟨hfun ▸ hint, ?_⟩
  rw [hfun, integral_fintype_prod_eq_prod g]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.prod_eq_single i]
    · have e : g i = fun x => centered ν h x y ^ 2 := by
        funext x; simp [g, sq]
      rw [e]; exact hc2v
    · intro k _ hk
      have e : g k = fun _ => (1 : ℝ) := by
        funext x; simp [g, hk]
      rw [e]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    apply le_of_eq
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have e : g i = fun x => centered ν h x y := by
      funext x; simp [g, hij]
    rw [e]; exact hc0

/-- OD helper: `E (Σ_{i∈T} c(X_i, y))² ≤ 16 v |T|` with integrability (cross terms vanish by independence). -/
theorem oa_sumsq_general {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (n : ℕ) (T : Finset (Fin n)) (y : α) :
    Integrable (fun X : Fin n → α => (∑ i ∈ T, centered ν h (X i) y) ^ 2) (Measure.pi fun _ : Fin n => ν) ∧
      ∫ X, (∑ i ∈ T, centered ν h (X i) y) ^ 2 ∂(Measure.pi fun _ : Fin n => ν) ≤ 16 * v * T.card := by
  have hfun : (fun X : Fin n → α => (∑ i ∈ T, centered ν h (X i) y) ^ 2)
      = fun X => ∑ i ∈ T, ∑ j ∈ T, centered ν h (X i) y * centered ν h (X j) y := by
    funext X; rw [sq, Finset.sum_mul_sum]
  rw [hfun]
  refine ⟨integrable_finsetSum T (fun i _ => integrable_finsetSum T
    (fun j _ => (oa_pi_prod_term ν h b v hh n y i j).1)), ?_⟩
  rw [integral_finsetSum T (fun i _ => integrable_finsetSum T
    (fun j _ => (oa_pi_prod_term ν h b v hh n y i j).1))]
  calc ∑ i ∈ T, ∫ X, ∑ j ∈ T, centered ν h (X i) y * centered ν h (X j) y ∂(Measure.pi fun _ : Fin n => ν)
      = ∑ i ∈ T, ∑ j ∈ T, ∫ X, centered ν h (X i) y * centered ν h (X j) y ∂(Measure.pi fun _ : Fin n => ν) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum T (fun j _ => (oa_pi_prod_term ν h b v hh n y i j).1)]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, (if i = j then 16 * v else 0) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (oa_pi_prod_term ν h b v hh n y i j).2))
    _ = ∑ i ∈ T, 16 * v := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_ite_eq]
        simp [hi]
    _ = 16 * v * T.card := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- OD2 (plan statement). Cross terms vanish, the diagonal is at most `16 v`, and the index set has `m` elements. -/
theorem od_sum_sq {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (n m : ℕ) (hm : m ≤ n) (y : α) :
    ∫ X : Fin n → α, (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), centered ν h (X i) y) ^ 2
      ∂(Measure.pi fun _ : Fin n => ν) ≤ 16 * v * m := by
  have hcard : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)).card ≤ m := by
    have := Finset.card_le_card_of_injOn (fun i : Fin n => (i : ℕ))
      (s := Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)) (t := Finset.range m)
      (fun i hi => by simpa using hi) (fun i _ j _ hij => Fin.ext hij)
    simpa using this
  have hv : 0 ≤ v := hh.v_nonneg
  refine le_trans (oa_sumsq_general ν h b v hh n _ y).2 ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact_mod_cast hcard

/-- OD helper: `|zStep|` has `L¹` norm at most `8 |lam| b q m`. -/
theorem oa_zStep_abs_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (m : Fin n) :
    ∫ y, |zStep ν h N lam X m y| ∂ν ≤ 8 * |lam| * b * q N * ((m : ℕ) : ℝ) := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hb0 := hh.b_nonneg
  have hpt : ∀ y, |zStep ν h N lam X m y| ≤ (2 * |lam| * q N) * ∑ i ∈ Finset.Iio m, |centered ν h (X i) y| := by
    intro y
    unfold zStep
    have hc : |2 * lam * q N| = 2 * |lam| * q N := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0]; norm_num
    rw [abs_mul, hc]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hZ : Integrable (fun y => |zStep ν h N lam X m y|) ν :=
    ((oc_zStep ν h b v hh N n lam).2.1 m X).1.abs
  have hR : Integrable (fun y => (2 * |lam| * q N) * ∑ i ∈ Finset.Iio m, |centered ν h (X i) y|) ν :=
    (integrable_finsetSum _ (fun i _ => (ob_centered_row ν h b v hh (X i)).1.abs)).const_mul _
  calc ∫ y, |zStep ν h N lam X m y| ∂ν
      ≤ ∫ y, (2 * |lam| * q N) * ∑ i ∈ Finset.Iio m, |centered ν h (X i) y| ∂ν := integral_mono hZ hR hpt
    _ = (2 * |lam| * q N) * ∑ i ∈ Finset.Iio m, ∫ y, |centered ν h (X i) y| ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => (ob_centered_row ν h b v hh (X i)).1.abs)]
    _ ≤ (2 * |lam| * q N) * ∑ i ∈ Finset.Iio m, 4 * b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (ob_centered_row ν h b v hh (X i)).2.2.1))
          (by positivity)
    _ = 8 * |lam| * b * q N * ((m : ℕ) : ℝ) := by
        rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]; ring

/-- OD helper: `0 ≤ F_m ≤ 8 |lam| b q m`, where `F_m(X) = ∫ψ(zStep X m y) dy`. -/
theorem oa_F_bound {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (m : Fin n) :
    0 ≤ ∫ y, psi (zStep ν h N lam X m y) ∂ν ∧
      ∫ y, psi (zStep ν h N lam X m y) ∂ν ≤ 8 * |lam| * b * q N * ((m : ℕ) : ℝ) := by
  refine ⟨integral_nonneg (fun y => (oa_psi_basic _).1), ?_⟩
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => (oa_psi_basic _).1)
    ((oc_zStep ν h b v hh N n lam).2.1 m X).1.abs
    (Filter.Eventually.of_forall fun y => (oa_psi_basic _).2.1)) (oa_zStep_abs_int ν h b v hh N n lam X m)

/-- OD helper: `F_m` is measurable in `X`. -/
theorem oa_F_measurable {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (m : Fin n) :
    Measurable (fun X : Fin n → α => ∫ y, psi (zStep ν h N lam X m y) ∂ν) := by
  have hJ : Measurable (fun p : (Fin n → α) × α => psi (zStep ν h N lam p.1 m p.2)) :=
    oa_psi_smooth_convex.2.1.continuous.measurable.comp ((oc_zStep ν h b v hh N n lam).1 m)
  exact (hJ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- OD1. Pointwise bounds: `0 ≤ remainder ≤ 8 n |lam| b` (`ψ ≤ |·|`, `∫|z_m| ≤ 2|lam| q N 4b m`, `Σ_m m = n(n−1)/2`, `q n ≤ 1`),
measurability of `remainder` (`Measurable.integral_prod_right'`).  `n ≤ N` is used (`q N n ≤ 1`).  50 lines. -/
theorem od_remainder_bounds {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Measurable (remainder ν h N lam (n := n)) ∧
      ∀ X : Fin n → α, 0 ≤ remainder ν h N lam X ∧ remainder ν h N lam X ≤ 8 * (n : ℝ) * |lam| * b := by
  have hnq : (n : ℝ) * q N ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold q
    rw [← div_eq_mul_inv, div_le_one hNpos]
    exact_mod_cast hn
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hb0 := hh.b_nonneg
  refine ⟨?_, fun X => ?_⟩
  · show Measurable (fun X : Fin n → α => ∑ m, ∫ y, psi (zStep ν h N lam X m y) ∂ν)
    exact Finset.measurable_sum _ (fun m _ => oa_F_measurable ν h b v hh N n lam m)
  · refine ⟨Finset.sum_nonneg (fun m _ => (oa_F_bound ν h b v hh N n lam X m).1), ?_⟩
    show ∑ m, ∫ y, psi (zStep ν h N lam X m y) ∂ν ≤ 8 * (n : ℝ) * |lam| * b
    have hnn : 0 ≤ 8 * |lam| * b * (n : ℝ) := by positivity
    calc ∑ m, ∫ y, psi (zStep ν h N lam X m y) ∂ν
        ≤ ∑ m : Fin n, 8 * |lam| * b * q N * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro m _
          refine le_trans (oa_F_bound ν h b v hh N n lam X m).2 ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast (le_of_lt m.isLt)
      _ = 8 * |lam| * b * (n : ℝ) * ((n : ℝ) * q N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 8 * |lam| * b * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hnq hnn
      _ = 8 * (n : ℝ) * |lam| * b := by ring

/-- OD helper: `E F_m ≤ 32 lam² q² m v` for each coordinate `m` (Fubini on `Measure.pi × ν`, then `ψ(z) ≤ z²/2` and OD2). -/
theorem oa_F_integral_le {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (m : Fin n) :
    ∫ X, (∫ y, psi (zStep ν h N lam X m y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v := by
  have hpsi : Measurable psi := oa_psi_smooth_convex.2.1.continuous.measurable
  have hzj := (oc_zStep ν h b v hh N n lam).1
  have hJ : Measurable (Function.uncurry (fun X y => psi (zStep ν h N lam X m y))) :=
    hpsi.comp (hzj m)
  have hF_int : Integrable (Function.uncurry (fun X y => psi (zStep ν h N lam X m y)))
      ((Measure.pi fun _ : Fin n => ν).prod ν) := by
    rw [integrable_prod_iff hJ.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall (fun X => ?_)
      have hyz : Measurable (fun y => zStep ν h N lam X m y) :=
        (hzj m).comp (measurable_const.prodMk measurable_id)
      refine Integrable.mono' ((oc_zStep ν h b v hh N n lam).2.1 m X).1.abs
        (hpsi.comp hyz).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      show ‖psi (zStep ν h N lam X m y)‖ ≤ |zStep ν h N lam X m y|
      rw [Real.norm_eq_abs, abs_of_nonneg (oa_psi_basic _).1]
      exact (oa_psi_basic _).2.1
    · have hnorm : Measurable (fun p : (Fin n → α) × α => ‖psi (zStep ν h N lam p.1 m p.2)‖) :=
        hJ.norm
      refine Integrable.mono' (integrable_const (8 * |lam| * b * q N * ((m : ℕ) : ℝ)))
        ((hnorm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun X => ?_)
      have e : (fun y => ‖psi (zStep ν h N lam X m y)‖) = fun y => psi (zStep ν h N lam X m y) :=
        funext fun y => Real.norm_of_nonneg (oa_psi_basic _).1
      show ‖∫ y, ‖psi (zStep ν h N lam X m y)‖ ∂ν‖ ≤ _
      rw [e, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun y => (oa_psi_basic _).1))]
      exact (oa_F_bound ν h b v hh N n lam X m).2
  rw [integral_integral_swap hF_int]
  have hv : 0 ≤ v := hh.v_nonneg
  have hcardI : ((Finset.Iio m).card : ℝ) = ((m : ℕ) : ℝ) := by rw [Fin.card_Iio]
  calc ∫ y, ∫ X, psi (zStep ν h N lam X m y) ∂(Measure.pi fun _ : Fin n => ν) ∂ν
      ≤ ∫ y, 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v ∂ν := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun y => integral_nonneg (fun X => (oa_psi_basic _).1)
        · exact integrable_const _
        · refine Filter.Eventually.of_forall (fun y => ?_)
          have hz2 : ∀ X, psi (zStep ν h N lam X m y) ≤ (1 / 2 : ℝ) * (zStep ν h N lam X m y) ^ 2 := fun X => by
            have := (oa_psi_basic (zStep ν h N lam X m y)).2.2
            linarith
          have hzsq : ∀ X, (zStep ν h N lam X m y) ^ 2
              = (2 * lam * q N) ^ 2 * (∑ i ∈ Finset.Iio m, centered ν h (X i) y) ^ 2 := fun X => by
            unfold zStep; ring
          have hS := oa_sumsq_general ν h b v hh n (Finset.Iio m) y
          have hZ2 : Integrable (fun X => (1 / 2 : ℝ) * (zStep ν h N lam X m y) ^ 2)
              (Measure.pi fun _ : Fin n => ν) := by
            simp_rw [hzsq]
            exact (hS.1.const_mul _).const_mul _
          have hZ0 : ∀ X, 0 ≤ psi (zStep ν h N lam X m y) := fun X => (oa_psi_basic _).1
          calc ∫ X, psi (zStep ν h N lam X m y) ∂(Measure.pi fun _ : Fin n => ν)
              ≤ ∫ X, (1 / 2 : ℝ) * (zStep ν h N lam X m y) ^ 2 ∂(Measure.pi fun _ : Fin n => ν) :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall hZ0) hZ2 (Filter.Eventually.of_forall hz2)
            _ = (1 / 2 : ℝ) * (2 * lam * q N) ^ 2 * ∫ X, (∑ i ∈ Finset.Iio m, centered ν h (X i) y) ^ 2
                  ∂(Measure.pi fun _ : Fin n => ν) := by
                simp_rw [hzsq]
                rw [integral_const_mul, integral_const_mul]
                ring
            _ ≤ (1 / 2 : ℝ) * (2 * lam * q N) ^ 2 * (16 * v * ((m : ℕ) : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [← hcardI]
                exact hS.2
            _ = 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v := by ring
    _ = 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v := by simp

/-- OD3. Expectation `E remainder ≤ 32 lam² v` and integrability: `ψ ≤ z²/2`, Tonelli, OD2:
`E ∫ z_m² = 4 lam² q² E_y E_X (Σ_{i<m} c)² ≤ 64 lam² q² m v`; `Σ_{m<n} m ≤ n²/2`, `q² n² ≤ 1`: `E remainder ≤ 32 lam² v`.  60 lines. -/
theorem od_expectation {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) ∧
      (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν)) ≤ 32 * lam ^ 2 * v := by
  have hnq : (n : ℝ) * q N ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold q
    rw [← div_eq_mul_inv, div_le_one hNpos]
    exact_mod_cast hn
  have hnq0 : 0 ≤ (n : ℝ) * q N := by unfold q; positivity
  have hv : 0 ≤ v := hh.v_nonneg
  have hFint : ∀ m : Fin n, Integrable (fun X : Fin n → α => ∫ y, psi (zStep ν h N lam X m y) ∂ν)
      (Measure.pi fun _ : Fin n => ν) := fun m =>
    Integrable.mono' (integrable_const (8 * |lam| * b * q N * ((m : ℕ) : ℝ)))
      (oa_F_measurable ν h b v hh N n lam m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (oa_F_bound ν h b v hh N n lam X m).1]
        exact (oa_F_bound ν h b v hh N n lam X m).2)
  have hRe : (remainder ν h N lam (n := n)) = fun X : Fin n → α => ∑ m : Fin n, ∫ y, psi (zStep ν h N lam X m y) ∂ν := rfl
  have hint : Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) := by
    rw [hRe]
    exact integrable_finsetSum _ (fun m _ => hFint m)
  refine ⟨hint, ?_⟩
  rw [hRe, integral_finsetSum _ (fun m _ => hFint m)]
  have hS : ∑ m : Fin n, ((m : ℕ) : ℝ) ≤ (n : ℝ) * n := by
    calc ∑ m : Fin n, ((m : ℕ) : ℝ) ≤ ∑ _m : Fin n, (n : ℝ) :=
          Finset.sum_le_sum (fun m _ => by exact_mod_cast (le_of_lt m.isLt))
      _ = (n : ℝ) * n := by simp
  have hsplit : ∑ m : Fin n, 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v
      = (32 * lam ^ 2 * (q N) ^ 2 * v) * ∑ m : Fin n, ((m : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  calc ∑ m : Fin n, ∫ X, (∫ y, psi (zStep ν h N lam X m y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ ∑ m : Fin n, 32 * lam ^ 2 * (q N) ^ 2 * ((m : ℕ) : ℝ) * v :=
        Finset.sum_le_sum (fun m _ => oa_F_integral_le ν h b v hh N n lam m)
    _ = (32 * lam ^ 2 * (q N) ^ 2 * v) * ∑ m : Fin n, ((m : ℕ) : ℝ) := hsplit
    _ ≤ (32 * lam ^ 2 * (q N) ^ 2 * v) * ((n : ℝ) * n) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 32 * lam ^ 2 * v * ((n : ℝ) * q N) ^ 2 := by ring
    _ ≤ 32 * lam ^ 2 * v * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = 32 * lam ^ 2 * v := mul_one _

/-- P2: bounded remainder and quadratic mean, from degeneracy of independent rows. -/
theorem remainder_expectation_proof {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Measurable (remainder ν h N lam (n := n)) ∧
    (∀ X : Fin n → α, 0 ≤ remainder ν h N lam X ∧
      remainder ν h N lam X ≤ 8*(n:ℝ)*|lam| *b) ∧
    Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) ∧
    (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν)) ≤ 32*lam^2*v := by
  obtain ⟨hm, hb⟩ := od_remainder_bounds ν h b v hh N n hN hn lam
  obtain ⟨hi, he⟩ := od_expectation ν h b v hh N n hN hn lam
  exact ⟨hm, hb, hi, he⟩

end ThermalChaos.OneSidedProofs
