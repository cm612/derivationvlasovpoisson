module

public import ThermalChaos.Stop.Flux.TwoPairsPoint
public import ThermalChaos.Stop.Flux.Crossing

/-! Gate E2b, block A.  Plan lemma `annulus_pointwise` (spatial part of A8a, TeX L638-651): the stopped expectation of
the annulus speed `annulusSpeed g b` (pairs with `b ≤ r ≤ 2b`) is `≤ C e^{β(M+K)} (N² b³ + N b²)`.
Route as in `tpp_speed`: velocity expansion (`velocity_integration`, clause 2) with constant test fields `tppD`,
then the spatial integral of one pair indicator against `P · S` (`tpp_S_ennreal`), using `tpp_pair_step`
(one pair) and `tpp_two` (two pairs); the diagonal weight `q/r` is bounded on the annulus by `q/b`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Indicator of the annulus `b ≤ r ≤ 2b` on positions (ℝ≥0∞ kernel). -/
noncomputable def cr_ann (g : Geometry) (b : ℝ) (x y : Position g) : ℝ≥0∞ :=
  if b ≤ distance g x.val y.val ∧ distance g x.val y.val ≤ 2 * b then 1 else 0

/-- Indicator of the ball `r ≤ 2b` on positions. -/
noncomputable def cr_ball (g : Geometry) (b : ℝ) (x y : Position g) : ℝ≥0∞ :=
  if distance g x.val y.val ≤ 2 * b then 1 else 0

/-- Diagonal weight `(q/b) 1_{r ≤ 2b}`: bounds `pairWeight · 1_{annulus}` (`r ≥ b` there). -/
noncomputable def cr_dw (g : Geometry) (N : ℕ) (b : ℝ) (x y : Position g) : ℝ≥0∞ :=
  ENNReal.ofReal (q N / b) * cr_ball g b x y

theorem cr_dist_meas (g : Geometry) :
    Measurable (fun z : Position g × Position g => distance g z.1.val z.2.val) := by
  have h1 : Measurable (fun z : Position g × Position g => ((z.1.val : Pos), (z.2.val : Pos))) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
    (f := fun z : Position g × Position g => ((z.1.val : Pos), (z.2.val : Pos)))
    (dist_measurable_pos g) h1

theorem cr_ann_meas (g : Geometry) (b : ℝ) : Measurable (Function.uncurry (cr_ann g b)) := by
  have hd := cr_dist_meas g
  have hset : MeasurableSet {z : Position g × Position g |
      b ≤ distance g z.1.val z.2.val ∧ distance g z.1.val z.2.val ≤ 2 * b} :=
    (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)
  show Measurable (fun z : Position g × Position g => cr_ann g b z.1 z.2)
  unfold cr_ann
  exact Measurable.ite hset measurable_const measurable_const

theorem cr_ball_meas (g : Geometry) (b : ℝ) : Measurable (Function.uncurry (cr_ball g b)) := by
  have hd := cr_dist_meas g
  have hset : MeasurableSet {z : Position g × Position g | distance g z.1.val z.2.val ≤ 2 * b} :=
    measurableSet_le hd measurable_const
  show Measurable (fun z : Position g × Position g => cr_ball g b z.1 z.2)
  unfold cr_ball
  exact Measurable.ite hset measurable_const measurable_const

theorem cr_dw_meas (g : Geometry) (N : ℕ) (b : ℝ) : Measurable (Function.uncurry (cr_dw g N b)) := by
  have hfun : Function.uncurry (cr_dw g N b) = fun z => ENNReal.ofReal (q N / b) *
      Function.uncurry (cr_ball g b) z := by
    funext z
    rfl
  rw [hfun]
  exact measurable_const.mul (cr_ball_meas g b)

theorem cr_ball_symm (g : Geometry) (b : ℝ) (x y : Position g) : cr_ball g b x y = cr_ball g b y x := by
  unfold cr_ball
  rw [show distance g y.val x.val = distance g x.val y.val from GreenProofs.gf_symm g y.val x.val]

theorem cr_ann_symm (g : Geometry) (b : ℝ) (x y : Position g) : cr_ann g b x y = cr_ann g b y x := by
  unfold cr_ann
  rw [show distance g y.val x.val = distance g x.val y.val from GreenProofs.gf_symm g y.val x.val]

theorem cr_dw_symm (g : Geometry) (N : ℕ) (b : ℝ) (x y : Position g) :
    cr_dw g N b x y = cr_dw g N b y x := by
  unfold cr_dw
  rw [cr_ball_symm g b x y]

theorem cr_ann_le_ball (g : Geometry) (b : ℝ) (x y : Position g) : cr_ann g b x y ≤ cr_ball g b x y := by
  unfold cr_ann cr_ball
  split_ifs <;> simp_all

/-- `pairWeight · 1_{annulus} ≤ (q/b) 1_{r ≤ 2b}` (on the annulus `r ≥ b`, so `q/r ≤ q/b`). -/
theorem cr_W1_ann (g : Geometry) (N : ℕ) (b : ℝ) (hb : 0 < b) (x y : Position g) :
    tppW1 g N x y * cr_ann g b x y ≤ cr_dw g N b x y := by
  unfold tppW1 pairWeight cr_ann cr_dw cr_ball
  by_cases h : b ≤ distance g x.val y.val ∧ distance g x.val y.val ≤ 2 * b
  · rw [if_pos h, mul_one, if_pos h.2, mul_one]
    have hq0 : 0 ≤ q N := by unfold q; positivity
    by_cases hq : distance g x.val y.val < q N
    · rw [if_pos hq, Real.rpow_one]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_left hq0 hb h.1
    · rw [if_neg hq]
      simp
  · rw [if_neg h, mul_zero]
    exact zero_le

/-- Ball bound for the annulus kernel: `∫ 1_{r ≤ 2b} dμ ≤ K b³` for `b ≤ 1/4`. -/
theorem cr_ball_ball (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ b : ℝ, 0 < b → b ≤ 1/4 →
      ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ ENNReal.ofReal (K * b ^ 3) := by
  obtain ⟨C, hC, hb⟩ := ball_integral g hg Cρ hCρ 0 le_rfl (by norm_num)
  refine ⟨8 * C, by positivity, ?_⟩
  intro ρ hρ b hb0 hb4 x
  have hb3 := hb ρ hρ (2 * b) (by positivity) (by linarith) x
  have hfun : ∀ y, cr_ball g b x y = Set.indicator {y : Position g | distance g x.val y.val ≤ 2 * b}
      (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ)))) y := by
    intro y
    unfold cr_ball Set.indicator
    simp only [Set.mem_setOf_eq, neg_zero, Real.rpow_zero, ENNReal.ofReal_one]
  simp_rw [hfun]
  refine hb3.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show (3:ℝ) - 0 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem cr_natmul (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (n : ℝ≥0∞) * n * ENNReal.ofReal c = ENNReal.ofReal (n * n * c) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

theorem cr_natsum_ite (N : ℕ) (i j : Fin N) (d : ℝ≥0∞) :
    ∑ p : Fin N, ∑ r : Fin N, (if p = i ∧ r = j then d else 0) = d := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      simp [hr]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro p _ hp
    simp [hp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Pointwise expansion of `ofReal(P S √2) · A` with `S ≤ 1 + ∑_{p<r} pairWeight`. -/
theorem cr_pt_expand (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) (A : ℝ≥0∞) :
    ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * A ≤
      ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Pfun g s β a ρ X) * A +
        ∑ p : Fin N, ∑ r : Fin N, ENNReal.ofReal (Pfun g s β a ρ X) *
          (if p < r then tppW1 g N (X p) (X r) else 0) * A) := by
  have hPnn := tpp_Pfun_nonneg g s β a ρ X
  have hS := tpp_S_ennreal g N X
  have hS1 : (1:ℝ) ≤ Sfun g X := le_max_left _ _
  have e1 : ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2)
      = ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Pfun g s β a ρ X) * ENNReal.ofReal (Sfun g X)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hPnn (by linarith)), ENNReal.ofReal_mul hPnn]
    ring
  rw [e1]
  calc ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Pfun g s β a ρ X) * ENNReal.ofReal (Sfun g X)) * A
      ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Pfun g s β a ρ X) * (1 + ∑ p : Fin N, ∑ r : Fin N,
          (if p < r then tppW1 g N (X p) (X r) else 0))) * A := by
        gcongr
    _ = _ := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_mul, mul_one, add_mul, mul_assoc]

/-- Diagonal pair: `∫ P · W1(p,r) · 1_{annulus(p,r)} ≤ R · (q/b) · B` (`r ≥ b` on the annulus). -/
theorem cr_diag (g : Geometry) (N : ℕ) (b : ℝ) (hb : 0 < b) (ρ : Position g → ℝ) (Cρ : ℝ)
    (hρ : probabilityDensity g Cρ ρ) (P : (Fin N → Position g) → ℝ≥0∞) (hmP : Measurable P)
    (R B : ℝ≥0∞) (x0 : Position g) (p r : Fin N) (hpr : p < r)
    (hR : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x, ∫⁻ X, P X ∂markLawOn g ρ T x ≤ R)
    (hB : ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ B) :
    ∫⁻ X, P X * tppW1 g N (X p) (X r) * cr_ann g b (X p) (X r) ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ R * (ENNReal.ofReal (q N / b) * B) := by
  have hcard : (insert r (insert p (∅ : Finset (Fin N)))).card ≤ 6 := tpp_card6 p r ∅ (by simp)
  calc _ ≤ ∫⁻ X, P X * cr_dw g N b (X p) (X r) ∂markLawOn g ρ ∅ (fun _ => x0) := by
        refine lintegral_mono fun X => ?_
        rw [mul_assoc]
        gcongr
        exact cr_W1_ann g N b hb (X p) (X r)
    _ ≤ R * (ENNReal.ofReal (q N / b) * B) := by
        refine tpp_pair_step g Cρ ρ hρ P (cr_dw g N b) hmP (cr_dw_meas g N b) (cr_dw_symm g N b) R
          (ENNReal.ofReal (q N / b) * B) p r hpr.ne ∅ (fun _ => x0) (by simp)
          (fun x => hR _ hcard x) ?_
        intro x
        unfold cr_dw
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact hB x

/-- Real-number bookkeeping for the constant of `cr_J`. -/
theorem cr_real_ineq (N : ℕ) (R K0 C1 q b : ℝ) (hR : 0 < R) (hK0 : 0 < K0) (hC1 : 0 < C1)
    (hq : 0 < q) (hqle : q ≤ 1) (hb : 0 < b) (hNq : (N:ℝ) * q = 1) :
    R * (K0 * b ^ 3) + ((N:ℝ) * N * (R * (C1 * q ^ 3) * (K0 * b ^ 3)) + R * ((q / b) * (K0 * b ^ 3)))
      ≤ R * K0 * (2 + C1) * (b ^ 3 + q * b ^ 2) := by
  have hN2q3 : (N:ℝ) * N * q ^ 3 = q := by
    calc (N:ℝ) * N * q ^ 3 = ((N:ℝ) * q) * ((N:ℝ) * q) * q := by ring
      _ = q := by rw [hNq]; ring
  have hdq : (q / b) * b ^ 3 = q * b ^ 2 := by
    field_simp
  have h1 : (N:ℝ) * N * (R * (C1 * q ^ 3) * (K0 * b ^ 3)) = R * C1 * K0 * b ^ 3 * q := by
    calc (N:ℝ) * N * (R * (C1 * q ^ 3) * (K0 * b ^ 3))
        = R * C1 * K0 * b ^ 3 * ((N:ℝ) * N * q ^ 3) := by ring
      _ = R * C1 * K0 * b ^ 3 * q := by rw [hN2q3]
  have h2 : R * ((q / b) * (K0 * b ^ 3)) = R * K0 * (q * b ^ 2) := by
    calc R * ((q / b) * (K0 * b ^ 3)) = R * K0 * ((q / b) * b ^ 3) := by ring
      _ = R * K0 * (q * b ^ 2) := by rw [hdq]
  rw [h1, h2]
  have hq3 : q * b ^ 3 ≤ b ^ 3 + q * b ^ 2 := by
    have : q * b ^ 3 ≤ 1 * b ^ 3 := mul_le_mul_of_nonneg_right hqle (by positivity)
    have : 0 ≤ q * b ^ 2 := by positivity
    linarith
  have hRK : 0 ≤ R * K0 := by positivity
  have hRCK : 0 ≤ R * C1 * K0 := by positivity
  have hqb2 : 0 ≤ q * b ^ 2 := by positivity
  have hb3 : 0 ≤ b ^ 3 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hq3 hRCK
  have e2 : R * K0 * b ^ 3 ≤ R * K0 * (b ^ 3 + q * b ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hRK
  have e3 : R * K0 * (q * b ^ 2) ≤ R * K0 * (b ^ 3 + q * b ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hRK
  have e4 : R * C1 * K0 * b ^ 3 * q = R * C1 * K0 * (q * b ^ 3) := by ring
  nlinarith [e1, e2, e3, e4]

theorem cr_sum_pairs (N : ℕ) (i j : Fin N) (c d : ℝ≥0∞) :
    ∑ p : Fin N, ∑ r : Fin N, (c + (if p = i ∧ r = j then d else 0)) = (N : ℝ≥0∞) * N * c + d := by
  have h1 : ∀ p : Fin N, ∑ r : Fin N, (c + (if p = i ∧ r = j then d else 0))
      = (N : ℝ≥0∞) * c + ∑ r : Fin N, (if p = i ∧ r = j then d else 0) := fun p => by
    rw [Finset.sum_add_distrib]
    simp
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_add_distrib, cr_natsum_ite N i j d]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_assoc]

theorem cr_ofReal2 (a b : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) :=
  (ENNReal.ofReal_mul ha).symm

theorem cr_ofReal3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c = ENNReal.ofReal (a * b * c) := by
  rw [cr_ofReal2 a b ha, cr_ofReal2 (a * b) c (mul_nonneg ha hb)]

/-- Integrand bound for one annulus pair: the `(p,r)`-terms of `S` (pointwise `cr_pt_expand`). -/
theorem cr_hF (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (Cρ : ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (b : ℝ) (hb : 0 < b) (i j : Fin N) (hij : i < j)
    (R K0 C1 : ℝ) (x0 : Position g)
    (hR' : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ T x ≤ ENNReal.ofReal R)
    (hB : ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * b ^ 3))
    (hB1 : ∀ x : Position g, ∫⁻ y, tppW1 g N x y ∂mu g ρ ≤ ENNReal.ofReal (C1 * q N ^ 3))
    (hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X))) (p r : Fin N) :
    ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * (if p < r then tppW1 g N (X p) (X r) else 0)
          * cr_ann g b (X i) (X j) ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ENNReal.ofReal R * ENNReal.ofReal (C1 * q N ^ 3) * ENNReal.ofReal (K0 * b ^ 3)
          + (if p = i ∧ r = j then ENNReal.ofReal R * (ENNReal.ofReal (q N / b) * ENNReal.ofReal (K0 * b ^ 3))
            else 0) := by
  by_cases hpr : p < r
  · simp only [if_pos hpr]
    by_cases hpq : p = i ∧ r = j
    · rw [if_pos hpq, hpq.1, hpq.2]
      exact le_trans (cr_diag g N b hb ρ Cρ hρ _ hmP _ _ x0 i j hij hR' hB) le_add_self
    · rw [if_neg hpq, add_zero]
      have h1 : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tppW1 g N (X p) (X r) * cr_ann g b (X i) (X j)
            ∂markLawOn g ρ ∅ (fun _ => x0)
          ≤ ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * tppW1 g N (X p) (X r) * cr_ball g b (X i) (X j)
            ∂markLawOn g ρ ∅ (fun _ => x0) := by
        refine lintegral_mono fun X => ?_
        exact mul_le_mul_of_nonneg_left (cr_ann_le_ball g b (X i) (X j)) zero_le
      refine h1.trans (tpp_two g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X)) (cr_ball g b) (tppW1 g N)
        hmP (cr_ball_meas g b) (tppW1_meas g N) (cr_ball_symm g b) (tppW1_symm g N)
        (ENNReal.ofReal R) (ENNReal.ofReal (K0 * b ^ 3)) (ENNReal.ofReal (C1 * q N ^ 3))
        i j p r hij.ne hpr.ne (tpp_sub_ne hij hpr (fun h => hpq ⟨h.1.symm, h.2.symm⟩))
        (fun T hT x => hR' T hT x) hB hB1 (fun _ => x0))
  · simp [if_neg hpr]

theorem cr_hA (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (Cρ : ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (b : ℝ) (i j : Fin N) (hij : i < j)
    (R K0 : ℝ) (x0 : Position g)
    (hR' : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ T x ≤ ENNReal.ofReal R)
    (hB : ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * b ^ 3))
    (hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X))) :
    ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * cr_ann g b (X i) (X j) ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ENNReal.ofReal R * ENNReal.ofReal (K0 * b ^ 3) := by
  have hcard : (insert j (insert i (∅ : Finset (Fin N)))).card ≤ 6 := tpp_card6 i j ∅ (by simp)
  have h1 : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * cr_ann g b (X i) (X j) ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * cr_ball g b (X i) (X j) ∂markLawOn g ρ ∅ (fun _ => x0) := by
    refine lintegral_mono fun X => ?_
    exact mul_le_mul_of_nonneg_left (cr_ann_le_ball g b (X i) (X j)) zero_le
  exact h1.trans (tpp_pair_step g Cρ ρ hρ (fun X => ENNReal.ofReal (Pfun g s β a ρ X)) (cr_ball g b)
    hmP (cr_ball_meas g b) (cr_ball_symm g b) (ENNReal.ofReal R) (ENNReal.ofReal (K0 * b ^ 3))
    i j hij.ne ∅ (fun _ => x0) (by simp) (fun x => hR' _ hcard x) hB)

/-- Expansion of the annulus integrand against `S` (`lintegral` of the pointwise bound `cr_pt_expand`). -/
theorem cr_hmain (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (Cρ : ℝ)
    {N : ℕ} (b : ℝ) (i j : Fin N) (x0 : Position g)
    (hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)))
    (hmAnn : Measurable (fun X : Fin N → Position g => cr_ann g b (X i) (X j)))
    (hmPE : ∀ p r : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * (if p < r then tppW1 g N (X p) (X r) else 0)
        * cr_ann g b (X i) (X j))) :
    ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * cr_ann g b (X i) (X j)
        ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ENNReal.ofReal (Real.sqrt 2) * (∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) * cr_ann g b (X i) (X j)
          ∂markLawOn g ρ ∅ (fun _ => x0)
        + ∑ p : Fin N, ∑ r : Fin N, ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) *
            (if p < r then tppW1 g N (X p) (X r) else 0) * cr_ann g b (X i) (X j)
            ∂markLawOn g ρ ∅ (fun _ => x0)) := by
  have hint : ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * cr_ann g b (X i) (X j)
        ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ∫⁻ X, ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal (Pfun g s β a ρ X) * cr_ann g b (X i) (X j)
          + ∑ p : Fin N, ∑ r : Fin N, ENNReal.ofReal (Pfun g s β a ρ X) *
            (if p < r then tppW1 g N (X p) (X r) else 0) * cr_ann g b (X i) (X j))
          ∂markLawOn g ρ ∅ (fun _ => x0) :=
    lintegral_mono fun X => cr_pt_expand g s β a ρ X _
  refine hint.trans (le_of_eq ?_)
  have hm1 : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X) * cr_ann g b (X i) (X j)) :=
    hmP.mul hmAnn
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
    lintegral_finsetSum _ (fun p _ => Finset.measurable_sum _ (fun r _ => hmPE p r))]
  rw [Finset.sum_congr rfl (fun p _ => lintegral_finsetSum _ (fun r _ => hmPE p r))]

theorem cr_ann_comp_meas (g : Geometry) (b : ℝ) {N : ℕ} (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => cr_ann g b (X i) (X j)) := by
  have h1 : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact Measurable.comp (g := Function.uncurry (cr_ann g b)) (f := fun X : Fin N → Position g => (X i, X j))
    (cr_ann_meas g b) h1

theorem cr_W1_comp_meas (g : Geometry) (N : ℕ) {M : ℕ} (p r : Fin M) :
    Measurable (fun X : Fin M → Position g => if p < r then tppW1 g N (X p) (X r) else 0) := by
  by_cases h : p < r
  · simp only [if_pos h]
    exact Measurable.comp (g := Function.uncurry (tppW1 g N))
      (f := fun X : Fin M → Position g => (X p, X r)) (tppW1_meas g N)
      ((measurable_pi_apply p).prodMk (measurable_pi_apply r))
  · simp only [if_neg h]; exact measurable_const

/-- Core bound for one annulus pair, with the constants of the single-pair integrals left explicit. -/
theorem cr_J_core (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) (Cρ : ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (b : ℝ) (hb : 0 < b) (i j : Fin N) (hij : i < j)
    (R K0 C1 : ℝ) (x0 : Position g)
    (hR' : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ T x ≤ ENNReal.ofReal R)
    (hB : ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * b ^ 3))
    (hB1 : ∀ x : Position g, ∫⁻ y, tppW1 g N x y ∂mu g ρ ≤ ENNReal.ofReal (C1 * q N ^ 3))
    (hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X))) :
    ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * cr_ann g b (X i) (X j)
        ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal R * ENNReal.ofReal (K0 * b ^ 3)
          + ((N : ℝ≥0∞) * N * (ENNReal.ofReal R * ENNReal.ofReal (C1 * q N ^ 3) * ENNReal.ofReal (K0 * b ^ 3))
            + ENNReal.ofReal R * (ENNReal.ofReal (q N / b) * ENNReal.ofReal (K0 * b ^ 3)))) := by
  have hmAnn := cr_ann_comp_meas g b (N := N) i j
  have hmPE : ∀ p r : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X) * (if p < r then tppW1 g N (X p) (X r) else 0)
        * cr_ann g b (X i) (X j)) := fun p r => (hmP.mul (cr_W1_comp_meas g N p r)).mul hmAnn
  have hsumle : ∑ p : Fin N, ∑ r : Fin N, ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) *
            (if p < r then tppW1 g N (X p) (X r) else 0) * cr_ann g b (X i) (X j)
            ∂markLawOn g ρ ∅ (fun _ => x0)
      ≤ ∑ p : Fin N, ∑ r : Fin N, (ENNReal.ofReal R * ENNReal.ofReal (C1 * q N ^ 3) * ENNReal.ofReal (K0 * b ^ 3)
          + (if p = i ∧ r = j then ENNReal.ofReal R * (ENNReal.ofReal (q N / b) * ENNReal.ofReal (K0 * b ^ 3))
            else 0)) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ =>
      cr_hF g s β a ρ Cρ hρ b hb i j hij R K0 C1 x0 hR' hB hB1 hmP p r
  rw [cr_sum_pairs N i j] at hsumle
  refine (cr_hmain g s β a ρ Cρ b i j x0 hmP hmAnn hmPE).trans ?_
  have hsq0 : (0:ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt 2) := zero_le
  exact mul_le_mul_of_nonneg_left (add_le_add (cr_hA g s β a ρ Cρ hρ b i j hij R K0 x0 hR' hB hmP) hsumle) hsq0

theorem cr_conv (N : ℕ) (R K0 C1 Q b : ℝ) (hR : 0 < R) (hK0 : 0 < K0) (hC1 : 0 < C1) (hQ : 0 < Q)
    (hQle : Q ≤ 1) (hb : 0 < b) (hNQ : (N:ℝ) * Q = 1) :
    ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal R * ENNReal.ofReal (K0 * b ^ 3)
        + ((N : ℝ≥0∞) * N * (ENNReal.ofReal R * ENNReal.ofReal (C1 * Q ^ 3) * ENNReal.ofReal (K0 * b ^ 3))
          + ENNReal.ofReal R * (ENNReal.ofReal (Q / b) * ENNReal.ofReal (K0 * b ^ 3))))
      ≤ ENNReal.ofReal (Real.sqrt 2 * (R * K0 * (2 + C1)) * (b ^ 3 + Q * b ^ 2)) := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hRK : 0 ≤ R * (K0 * b ^ 3) := by positivity
  have hRCK : 0 ≤ R * (C1 * Q ^ 3) * (K0 * b ^ 3) := by positivity
  have hC : 0 ≤ (N:ℝ) * N * (R * (C1 * Q ^ 3) * (K0 * b ^ 3)) := by positivity
  have hD : 0 ≤ R * ((Q / b) * (K0 * b ^ 3)) := by positivity
  rw [cr_ofReal3 R (C1 * Q ^ 3) (K0 * b ^ 3) hR.le (by positivity), cr_natmul N _ hRCK,
    cr_ofReal2 (Q / b) (K0 * b ^ 3) (by positivity), cr_ofReal2 R ((Q / b) * (K0 * b ^ 3)) hR.le,
    cr_ofReal2 R (K0 * b ^ 3) hR.le, ← ENNReal.ofReal_add hC hD,
    ← ENNReal.ofReal_add hRK (add_nonneg hC hD), ← ENNReal.ofReal_mul hsq.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := cr_real_ineq N R K0 C1 Q b hR hK0 hC1 hQ hQle hb hNQ
  calc _ ≤ Real.sqrt 2 * (R * K0 * (2 + C1) * (b ^ 3 + Q * b ^ 2)) :=
        mul_le_mul_of_nonneg_left key hsq.le
    _ = _ := by ring

theorem cr_J (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : ℝ, 0 < b → b ≤ q N → ∀ i j : Fin N, i < j →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * cr_ann g b (X i) (X j)
          ∂(Measure.pi fun _ : Fin N => mu g ρ)
        ≤ ENNReal.ofReal (K * (b ^ 3 + q N * b ^ 2)) := by
  obtain ⟨R, hR, NR, hRow⟩ := tpp_row g hg s β Cρ a hβ hCρ hrow
  obtain ⟨K0, hK0, hB0⟩ := cr_ball_ball g hg Cρ hCρ
  obtain ⟨C1, hC1, hW1⟩ := pairWeight_ball g hg Cρ 1 zero_le_one (by norm_num) hCρ
  refine ⟨Real.sqrt 2 * (R * K0 * (2 + C1)), by positivity, max NR 4, ?_⟩
  intro ρ hρ N hN hN2 b hb hbq i j hij
  have hN1 : NR ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hqpos : 0 < q N := by unfold q; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hqle : q N ≤ 1 := by
    unfold q; exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hNq : (N:ℝ) * q N = 1 := by
    unfold q
    have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have hq4 : q N ≤ 1/4 := by
    unfold q; rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN4)
  have hb4 : b ≤ 1/4 := le_trans hbq hq4
  obtain ⟨x0⟩ := tpp_nonempty g Cρ ρ hρ
  have hpi : Measure.pi (fun _ : Fin N => mu g ρ) = markLawOn g ρ ∅ (fun _ => x0) := by
    unfold markLawOn; simp
  rw [hpi]
  have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a hrow.1 hrow.2.1 N).1
  have hmP : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Pfun g s β a ρ X)) :=
    (Pfun_meas_of g s β Cρ a ρ hρ N hK).ennreal_ofReal
  have hR' : ∀ T : Finset (Fin N), T.card ≤ 6 → ∀ x : Fin N → Position g,
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X) ∂markLawOn g ρ T x ≤ ENNReal.ofReal R :=
    fun T hT x => hRow ρ hρ N hN1 hN2 T hT x
  have hB : ∀ x : Position g, ∫⁻ y, cr_ball g b x y ∂mu g ρ ≤ ENNReal.ofReal (K0 * b ^ 3) :=
    fun x => hB0 ρ hρ b hb hb4 x
  have hB1 : ∀ x : Position g, ∫⁻ y, tppW1 g N x y ∂mu g ρ ≤ ENNReal.ofReal (C1 * q N ^ 3) :=
    fun x => hW1 ρ hρ N hN2 x
  refine (cr_J_core g s β a ρ Cρ hρ b hb i j hij R K0 C1 x0 hR' hB hB1 hmP).trans ?_
  exact cr_conv N R K0 C1 (q N) b hR hK0 hC1 hqpos hqle hb hNq

/-- One pair's annulus term bounded by its velocity expansion (constant test fields `tppD i j m`). -/
theorem cr_pt_pair (g : Geometry) (N : ℕ) (b : ℝ) (Z : Config g N) (i j : Fin N) (h : i < j) :
    cr_ann_term g b Z i j ≤ ∑ m : Fin 3, tppTerm g N i j m
      (fun X => if i < j then cr_ann g b (X i) (X j) else 0) Z := by
  have hw : ∀ m : Fin 3, |((Z i).2 - (Z j).2) m| = |∑ n, inner ℝ (tppD i j m n) (Z n).2| := fun m => by
    rw [tpp_inner_tppD i j m (fun n => (Z n).2)]
    simp
  unfold cr_ann_term tppTerm
  simp only
  by_cases hc : b ≤ pairDist g (configPos Z) i j ∧ pairDist g (configPos Z) i j ≤ 2 * b
  · rw [if_pos hc]
    have hY : (if i < j then cr_ann g b (configPos Z i) (configPos Z j) else 0) = 1 := by
      rw [if_pos h]
      unfold cr_ann
      exact if_pos hc
    simp only [hY, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖(Z i).2 - (Z j).2‖ ≤ ∑ m : Fin 3, |((Z i).2 - (Z j).2) m| := tpp_norm_le _
      _ = ∑ m : Fin 3, |∑ n, inner ℝ (tppD i j m n) (Z n).2| :=
          Finset.sum_congr rfl fun m _ => hw m
  · rw [if_neg hc]
    exact zero_le

theorem cr_pt_speed (g : Geometry) (N : ℕ) (b : ℝ) (Z : Config g N) :
    annulusSpeed g b Z ≤ ∑ x : Fin N × Fin N × Fin 3, tppTerm g N x.1 x.2.1 x.2.2
      (fun X => if x.1 < x.2.1 then cr_ann g b (X x.1) (X x.2.1) else 0) Z := by
  unfold annulusSpeed
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (Finset.sum_le_sum fun j hj => cr_pt_pair g N b Z i j (Finset.mem_Ioi.1 hj)).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem cr_sum_final (N : ℕ) (Cv K e b Q : ℝ) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hQ : 0 ≤ Q) (hNQ : (N:ℝ) * Q = 1) :
    ((N * (N * 3) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (Cv * e) * ENNReal.ofReal (K * (b ^ 3 + Q * b ^ 2)))
      ≤ ENNReal.ofReal (3 * Cv * K * e * ((N:ℝ) ^ 2 * b ^ 3 + N * b ^ 2)) := by
  have h1 : ((N * (N * 3) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((N:ℝ) * (N * 3)) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  rw [h1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h2 : (N:ℝ) * N * (b ^ 3 + Q * b ^ 2) = (N:ℝ) ^ 2 * b ^ 3 + N * b ^ 2 := by
    linear_combination (N:ℝ) * b ^ 2 * hNQ
  calc (N:ℝ) * (N * 3) * (Cv * e * (K * (b ^ 3 + Q * b ^ 2)))
      = 3 * Cv * K * e * ((N:ℝ) * N * (b ^ 3 + Q * b ^ 2)) := by ring
    _ = 3 * Cv * K * e * ((N:ℝ) ^ 2 * b ^ 3 + N * b ^ 2) := by rw [h2]

/-- `annulus_pointwise` (plan, A8a spatial part): velocity expansion of the annulus speed, then `cr_J`. -/
theorem annulus_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
      ∀ b : ℝ, 0 < b → b ≤ q N →
        stoppedExpect g s β a ρ M A N t (annulusSpeed g b) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * ((N:ℝ)^2 * b^3 + N * b^2)) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨Cv, hCv, hV⟩ := ThermalChaos.velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N1, hVN⟩ := hV a ha ha'
  obtain ⟨K, hK, N2, hJ⟩ := cr_J g hg s β Cρ a hβ hCρ hrow
  refine ⟨3 * Cv * K, by positivity, max N1 N2, ?_⟩
  intro ρ heq N hN hN2 M A hM hA t ht b hb hbq
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hρ := heq.density
  have hcl := (hVN ρ heq N hN1 hN2 M A hM hA t ht).2
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN2 A hA).2.2.2.1 M
  have hS : MeasurableSet {Z : Config g N | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    measurableSet_lt measurable_const hτ
  have hflow : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (FlowProofs.flow_measurable_proof g hg s N hN2).2.1.comp (measurable_const.prodMk measurable_id)
  have key : ∀ (p q' : Fin N) (m : Fin 3) (Y : (Fin N → Position g) → ℝ≥0∞), Measurable Y →
      ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X * Real.sqrt 2) * Y X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (K * (b ^ 3 + q N * b ^ 2)) →
      stoppedExpect g s β a ρ M A N t (tppTerm g N p q' m Y) ≤
        ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (K * (b ^ 3 + q N * b ^ 2)) := by
    intro p q' m Y hY hJY
    have h := hcl Y (fun _ => tppD p q' m) hY measurable_const
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (lintegral_mono fun X => ?_).trans hJY
    unfold Set.indicator
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ zero_le
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum := tpp_sum_sq_tppD p q' m
      have hS1 : (1:ℝ) ≤ Sfun g X := le_max_left _ _
      have hPS : 0 ≤ Pfun g s β a ρ X * Sfun g X := mul_nonneg (tpp_Pfun_nonneg g s β a ρ X) (by linarith)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hPS
    · exact zero_le
  have hYmeas : ∀ i j : Fin N, Measurable (fun X : Fin N → Position g =>
      if i < j then cr_ann g b (X i) (X j) else 0) := by
    intro i j
    by_cases h : i < j
    · simp only [if_pos h]; exact cr_ann_comp_meas g b i j
    · simp only [if_neg h]; exact measurable_const
  have hphi : ∀ x : Fin N × Fin N × Fin 3, stoppedExpect g s β a ρ M A N t
      (tppTerm g N x.1 x.2.1 x.2.2 (fun X => if x.1 < x.2.1 then cr_ann g b (X x.1) (X x.2.1) else 0))
        ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (K * (b ^ 3 + q N * b ^ 2)) := by
    rintro ⟨i, j, m⟩
    refine key i j m _ (hYmeas i j) ?_
    by_cases h : i < j
    · simp only [if_pos h]; exact hJ ρ hρ N hN2' hN2 b hb hbq i j h
    · simp only [if_neg h, mul_zero, lintegral_zero]; exact zero_le
  calc stoppedExpect g s β a ρ M A N t (annulusSpeed g b)
      ≤ stoppedExpect g s β a ρ M A N t (fun Z => ∑ x : Fin N × Fin N × Fin 3, tppTerm g N x.1 x.2.1 x.2.2
          (fun X => if x.1 < x.2.1 then cr_ann g b (X x.1) (X x.2.1) else 0) Z) := by
        unfold stoppedExpect
        refine lintegral_mono fun Z => ?_
        unfold Set.indicator
        split_ifs
        · exact cr_pt_speed g N b (liveFlow g s t Z)
        · exact zero_le
    _ = ∑ x : Fin N × Fin N × Fin 3, stoppedExpect g s β a ρ M A N t (tppTerm g N x.1 x.2.1 x.2.2
          (fun X => if x.1 < x.2.1 then cr_ann g b (X x.1) (X x.2.1) else 0)) :=
        tpp_stopped_sum g s β a ρ M A N t Finset.univ _ hS hflow
          (fun x _ => tppTerm_meas g N _ _ _ _ (hYmeas x.1 x.2.1))
    _ ≤ ∑ x : Fin N × Fin N × Fin 3, ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ENNReal.ofReal (K * (b ^ 3 + q N * b ^ 2)) := Finset.sum_le_sum fun x _ => hphi x
    _ ≤ ENNReal.ofReal (3 * Cv * K * Real.exp (β * (M + Kfun M A t)) * ((N:ℝ)^2 * b^3 + N * b^2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        exact cr_sum_final N Cv K _ b (q N) hCv.le hK.le (Real.exp_pos _).le (by linarith) (by unfold q; positivity)
          (by have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
              unfold q; field_simp)

end ThermalChaos.StopProofs
