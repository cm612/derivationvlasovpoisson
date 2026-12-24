module
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
/-! Derivatives of the Coulomb convolution `K ∗ ρ` for scalar `ρ` (plan V3, V4 of
`harness/blueprint/lean/ExampleSplit.lean`).  Uses only Mathlib and Part A (`kernelConv_logLipschitz`,
`kernelConv_C1_holder`, `norm_kernelConv_le_one`, `fderiv_kernelConv_apply`, `differentiableAt_kernelConv`). -/

@[expose] public section
namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set Filter Topology
open RepulsiveChaos
open scoped ContDiff

/-! ## Multilinear-map helpers -/

theorem kc_prod_snoc {j : ℕ} (m : Fin j → Pos) (v : Pos) :
    ∏ i : Fin (j + 1), ‖(Fin.snoc m v : Fin (j + 1) → Pos) i‖ = (∏ i, ‖m i‖) * ‖v‖ := by
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- A multilinear form whose value is `g (snoc m v)` has norm at most `‖g‖ ‖v‖`. -/
theorem kc_norm_le_of_snoc {j : ℕ} {f : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ}
    {g : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => Pos) ℝ} {v : Pos}
    (h : ∀ m : Fin j → Pos, f m = g (Fin.snoc m v)) : ‖f‖ ≤ ‖g‖ * ‖v‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have h1 := ContinuousMultilinearMap.le_opNorm g (Fin.snoc m v)
  rw [kc_prod_snoc] at h1
  rw [h m]
  calc ‖g (Fin.snoc m v)‖ ≤ ‖g‖ * ((∏ i, ‖m i‖) * ‖v‖) := h1
    _ = ‖g‖ * ‖v‖ * ∏ i, ‖m i‖ := by ring

/-- Derivative in the direction `v` of a scalar function, as an `iteratedFDeriv` of one order higher. -/
theorem kc_iteratedFDeriv_eval {ρ : Pos → ℝ} {n : ℕ} (hρ : ContDiff ℝ (n + 1) ρ) (x v : Pos)
    (m : Fin n → Pos) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ ρ y v) x m = iteratedFDeriv ℝ (n + 1) ρ x (Fin.snoc m v) := by
  have hd : ContDiff ℝ n (fderiv ℝ ρ) := hρ.fderiv_right (by norm_cast)
  rw [iteratedFDeriv_clm_apply_const_apply hd le_rfl, iteratedFDeriv_succ_apply_right]
  simp [Fin.init_snoc, Fin.snoc_last]

theorem kc_norm_slice_le {ρ : Pos → ℝ} {n : ℕ} (hρ : ContDiff ℝ (n + 1) ρ) (x v : Pos) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ ρ y v) x‖ ≤ ‖iteratedFDeriv ℝ (n + 1) ρ x‖ * ‖v‖ :=
  kc_norm_le_of_snoc (fun m => kc_iteratedFDeriv_eval hρ x v m)

theorem kc_norm_slice_sub_le {ρ : Pos → ℝ} {n : ℕ} (hρ : ContDiff ℝ (n + 1) ρ) (x y v : Pos) :
    ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ ρ z v) x - iteratedFDeriv ℝ n (fun z => fderiv ℝ ρ z v) y‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) ρ x - iteratedFDeriv ℝ (n + 1) ρ y‖ * ‖v‖ :=
  kc_norm_le_of_snoc (fun m => by
    simp only [sub_apply, kc_iteratedFDeriv_eval hρ x v, kc_iteratedFDeriv_eval hρ y v])

/-- Velocity slices `∂_v ρ` of a `C^{n+1}` function: `C^n`, integrable and bounded derivatives. -/
theorem kc_slice {ρ : Pos → ℝ} {n : ℕ} (hρ : ContDiff ℝ (n + 1) ρ)
    (hint : ∀ j ≤ n + 1, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x))
    {R : ℝ} (hbd : ∀ j ≤ n + 1, ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) (v : Pos) :
    ContDiff ℝ n (fun y => fderiv ℝ ρ y v) ∧
    (∀ j ≤ n, Integrable (fun x : Pos => iteratedFDeriv ℝ j (fun y => fderiv ℝ ρ y v) x)) ∧
    (∀ j ≤ n, ∀ x : Pos, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ ρ y v) x‖ ≤ R * ‖v‖) := by
  have hd : ContDiff ℝ n (fderiv ℝ ρ) := hρ.fderiv_right (by norm_cast)
  have hsl : ContDiff ℝ n (fun y => fderiv ℝ ρ y v) := hd.clm_apply contDiff_const
  have hlow : ∀ j ≤ n, ContDiff ℝ (j + 1) ρ := fun j hj =>
    hρ.of_le (by norm_cast; omega)
  refine ⟨hsl, fun j hj => ?_, fun j hj x => ?_⟩
  · refine Integrable.mono' ((hint (j + 1) (by omega)).norm.mul_const ‖v‖)
      (hsl.continuous_iteratedFDeriv (by norm_cast) |>.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    exact kc_norm_slice_le (hlow j hj) x v
  · exact (kc_norm_slice_le (hlow j hj) x v).trans
      (mul_le_mul_of_nonneg_right (hbd (j + 1) (by omega) x) (norm_nonneg _))

/-- If `‖f‖`-type bound is only given on unit tuples, the operator norm is bounded. -/
theorem kc_opNorm_le_of_unit {j : ℕ} {f : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) Pos}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ m : Fin j → Pos, (∀ i, ‖m i‖ ≤ 1) → ‖f m‖ ≤ M) : ‖f‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
  by_cases hz : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [ContinuousMultilinearMap.map_coord_zero f i hi, norm_zero,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · push Not at hz
    have hcpos : ∀ i, ‖m i‖ ≠ 0 := fun i => norm_ne_zero_iff.mpr (hz i)
    have hmu : m = fun i => ‖m i‖ • ((‖m i‖⁻¹) • m i) := by
      funext i
      rw [smul_smul, mul_inv_cancel₀ (hcpos i), one_smul]
    have hu1 : ∀ i, ‖(‖m i‖⁻¹) • m i‖ ≤ 1 := fun i => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hcpos i)]
    have key := h _ hu1
    have hpos : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
    calc ‖f m‖ = ‖f (fun i => ‖m i‖ • ((‖m i‖⁻¹) • m i))‖ := by rw [← hmu]
      _ = (∏ i, ‖m i‖) * ‖f (fun i => (‖m i‖⁻¹) • m i)‖ := by
          rw [f.map_smul_univ (fun i => ‖m i‖) (fun i => (‖m i‖⁻¹) • m i), norm_smul,
            Real.norm_of_nonneg hpos]
      _ ≤ (∏ i, ‖m i‖) * M := mul_le_mul_of_nonneg_left key hpos
      _ = M * ∏ i, ‖m i‖ := mul_comm _ _

/-- Values on unit tuples of a scalar derivative slice: integrable, bounded, `L¹`-bounded. -/
theorem kc_value_unit {ρ : Pos → ℝ} {j : ℕ} (hρ : ContDiff ℝ j ρ) {R : ℝ}
    (hint : Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x))
    (hR : ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R)
    (hI : ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) (m : Fin j → Pos) (hm : ∀ i, ‖m i‖ ≤ 1) :
    Integrable (fun y : Pos => iteratedFDeriv ℝ j ρ y m) ∧
      (∀ y : Pos, |iteratedFDeriv ℝ j ρ y m| ≤ R) ∧ ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| ≤ R := by
  have hprod : ∏ i, ‖m i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hm i)
  have pw : ∀ y : Pos, ‖iteratedFDeriv ℝ j ρ y m‖ ≤ ‖iteratedFDeriv ℝ j ρ y‖ := fun y =>
    (ContinuousMultilinearMap.le_opNorm _ m).trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
  have hcont : Continuous (fun y : Pos => iteratedFDeriv ℝ j ρ y m) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos) ℝ m).continuous.comp
      (hρ.continuous_iteratedFDeriv le_rfl)
  have hint' : Integrable (fun y : Pos => iteratedFDeriv ℝ j ρ y m) :=
    Integrable.mono' hint.norm hcont.aestronglyMeasurable (Eventually.of_forall fun y => pw y)
  have hbd' : ∀ y : Pos, |iteratedFDeriv ℝ j ρ y m| ≤ R := fun y => by
    rw [← Real.norm_eq_abs]
    exact (pw y).trans (hR y)
  refine ⟨hint', hbd', ?_⟩
  calc ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| = ∫ y : Pos, ‖iteratedFDeriv ℝ j ρ y m‖ := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∫ y : Pos, ‖iteratedFDeriv ℝ j ρ y‖ :=
        integral_mono hint'.norm hint.norm (fun y => pw y)
    _ ≤ R := hI

/-! ## Scalar estimates -/

/-- `r (1 + |log r|) ≤ 3 √r` on `[0,1]`. -/
theorem kc_rlog_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    r * (1 + |Real.log r|) ≤ 3 * Real.sqrt r := by
  rcases h0.eq_or_lt with h | hpos
  · subst h; simp
  · obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt r := ⟨_, rfl⟩
    have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hpos
    have hr : r = s ^ 2 := by rw [hs, Real.sq_sqrt h0]
    have hs1 : s ≤ 1 := by nlinarith
    have hlog : Real.log r = 2 * Real.log s := by
      rw [hr, Real.log_pow]; norm_num
    obtain ⟨u, hu⟩ : ∃ u, u = -Real.log s := ⟨_, rfl⟩
    have hlogs : Real.log s ≤ 0 := Real.log_nonpos hspos.le hs1
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    have habs : |Real.log r| = 2 * u := by
      rw [hlog, hu, abs_of_nonpos (by linarith)]; ring
    have hexp : s * Real.exp u = 1 := by
      rw [hu, Real.exp_neg, Real.exp_log hspos, mul_inv_cancel₀ hspos.ne']
    have h3 : 1 + 2 * u ≤ 3 * Real.exp u := by linarith [Real.add_one_le_exp u]
    have h4 : s * (1 + 2 * u) ≤ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hspos.le]
    rw [← hs, habs, hr]
    nlinarith [mul_le_mul_of_nonneg_left h4 hspos.le]

/-- Hölder bound of the kernel convolution of a bounded integrable function (from log-Lipschitz). -/
theorem kc_kernel_holder {C₁ : ℝ}
    (hC₁ : ∀ (o : ℝ) (ρ : Pos → ℝ) (R : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) → ∀ x y : Pos,
      ‖CoulombCutoff.kernelConv o ρ x - CoulombCutoff.kernelConv o ρ y‖ ≤
        C₁ * |o| * (R + ∫ z, |ρ z|) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|))
    (o : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (x y : Pos)
    (hxy : ‖x - y‖ ≤ 1) :
    ‖CoulombCutoff.kernelConv o ρ x - CoulombCutoff.kernelConv o ρ y‖ ≤
      3 * |C₁| * |o| * (R + ∫ z, |ρ z|) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  have hI : 0 ≤ ∫ z, |ρ z| := integral_nonneg fun _ => abs_nonneg _
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hA : 0 ≤ |o| * (R + ∫ z, |ρ z|) := mul_nonneg (abs_nonneg _) (by linarith)
  have hr0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hL := hC₁ o ρ R hint hR x y
  have hrl := kc_rlog_le hr0 hxy
  rw [Real.sqrt_eq_rpow] at hrl
  have hX : 0 ≤ |o| * (R + ∫ z, |ρ z|) * (‖x - y‖ * (1 + |Real.log ‖x - y‖|)) :=
    mul_nonneg hA (mul_nonneg hr0 (by positivity))
  have hB : |o| * (R + ∫ z, |ρ z|) * (‖x - y‖ * (1 + |Real.log ‖x - y‖|)) ≤
      |o| * (R + ∫ z, |ρ z|) * (3 * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hrl hA
  have hC : C₁ * (|o| * (R + ∫ z, |ρ z|) * (‖x - y‖ * (1 + |Real.log ‖x - y‖|))) ≤
      |C₁| * (|o| * (R + ∫ z, |ρ z|) * (3 * ‖x - y‖ ^ (1 / 2 : ℝ))) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) hX).trans
      (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  calc ‖CoulombCutoff.kernelConv o ρ x - CoulombCutoff.kernelConv o ρ y‖
      ≤ C₁ * |o| * (R + ∫ z, |ρ z|) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := hL
    _ = C₁ * (|o| * (R + ∫ z, |ρ z|) * (‖x - y‖ * (1 + |Real.log ‖x - y‖|))) := by ring
    _ ≤ |C₁| * (|o| * (R + ∫ z, |ρ z|) * (3 * ‖x - y‖ ^ (1 / 2 : ℝ))) := hC
    _ = 3 * |C₁| * |o| * (R + ∫ z, |ρ z|) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring

/-- A map with a local `1/2`-Hölder bound is continuous. -/
theorem kc_continuous_of_holder {f : Pos → Pos} {M : ℝ}
    (hf : ∀ x y : Pos, ‖x - y‖ ≤ 1 → ‖f x - f y‖ ≤ M * ‖x - y‖ ^ (1 / 2 : ℝ)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun x : Pos => M * ‖x - b‖ ^ (1 / 2 : ℝ)) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      fun _ => Or.inr (by norm_num))
  have hb : Tendsto (fun x : Pos => M * ‖x - b‖ ^ (1 / 2 : ℝ)) (𝓝 b) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcont.tendsto b
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Metric.closedBall_mem_nhds b zero_lt_one] with x hx
  simpa only [norm_norm] using hf x b (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)

/-- Unit-tuple slice of a Hölder family: `|g x - g y| ≤ ‖D x - D y‖` for a unit tuple. -/
theorem kc_slice_sub_unit {j : ℕ} {F : Pos → ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ}
    (m : Fin j → Pos) (hm : ∀ i, ‖m i‖ ≤ 1) (x y : Pos) :
    ‖F x m - F y m‖ ≤ ‖F x - F y‖ := by
  have hprod : ∏ i, ‖m i‖ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hm i)
  have := (ContinuousMultilinearMap.le_opNorm (F x - F y) m)
  rw [sub_apply] at this
  exact this.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)

/-! ## Formula for the derivatives of `K ∗ ρ` -/

/-- `C^n` regularity of `K ∗ ρ` and the formula `D^j (K ∗ ρ) x m = K ∗ (D^j ρ (·) m) x`. -/
theorem kc_formula (o : ℝ) (n : ℕ) : ∀ (ρ : Pos → ℝ) (R : ℝ), ContDiff ℝ n ρ →
    (∀ j ≤ n, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
    (∀ j ≤ n, ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
    ContDiff ℝ n (CoulombCutoff.kernelConv o ρ) ∧
      ∀ j ≤ n, ∀ (x : Pos) (m : Fin j → Pos), iteratedFDeriv ℝ j (CoulombCutoff.kernelConv o ρ) x m =
        CoulombCutoff.kernelConv o (fun y => iteratedFDeriv ℝ j ρ y m) x := by
  induction n with
  | zero =>
    intro ρ R hρ hint hbd
    obtain ⟨C₁, hC₁⟩ := CoulombCutoff.kernelConv_logLipschitz
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by
      have := hbd 0 le_rfl x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 le_rfl).norm)
    refine ⟨contDiff_zero.2 (kc_continuous_of_holder (M := 3 * |C₁| * |o| *
      (R + ∫ z, |ρ z|)) fun x y hxy => ?_), fun j hj x m => ?_⟩
    · exact kc_kernel_holder hC₁ o hint0 hRabs x y hxy
    · obtain rfl : j = 0 := by omega
      simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro ρ R hρ hint hbd
    have hbd0 : ∀ x, ‖ρ x‖ ≤ R := fun x => by
      have := hbd 0 (Nat.zero_le _) x
      rwa [norm_iteratedFDeriv_zero] at this
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_cast; omega)
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by rw [← Real.norm_eq_abs]; exact hbd0 x
    have hfd : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R := fun x => by
      have := hbd 1 (by omega) x
      rwa [norm_iteratedFDeriv_one] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 (Nat.zero_le _)).norm)
    have hint1 : Integrable (fun x => fderiv ℝ ρ x) := by
      refine (integrable_norm_iff (hρ1.continuous_fderiv one_ne_zero).aestronglyMeasurable).1 ?_
      simpa only [norm_iteratedFDeriv_one] using (hint 1 (by omega)).norm
    have hdiff : ∀ x, DifferentiableAt ℝ (CoulombCutoff.kernelConv o ρ) x := fun x =>
      CoulombCutoff.differentiableAt_kernelConv o hρ1 hint0 hint1 hRabs hfd x
    have hfder : ∀ x v, fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v =
        CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) x := fun x v =>
      CoulombCutoff.fderiv_kernelConv_apply o hρ1 hint0 hint1 hRabs hfd x v
    have hcd : ContDiff ℝ n (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x) := by
      rw [contDiff_clm_apply_iff]
      intro v
      have hfun : (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v) =
          CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) := funext fun x => hfder x v
      rw [hfun]
      obtain ⟨h1, h2, h3⟩ := kc_slice hρ hint hbd v
      exact (ih (fun y => fderiv ℝ ρ y v) (R * ‖v‖) h1 h2 h3).1
    have hK : ContDiff ℝ (n + 1) (CoulombCutoff.kernelConv o ρ) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x, hcd,
        fun x => (hdiff x).hasFDerivAt⟩
    refine ⟨hK, fun j hj x m => ?_⟩
    rcases j with _ | i
    · simp [iteratedFDeriv_zero_apply]
    · have hi : i ≤ n := by omega
      have hρi : ContDiff ℝ (i + 1) ρ := hρ.of_le (by exact_mod_cast (show i + 1 ≤ n + 1 by omega))
      rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply (i := i) hcd (by exact_mod_cast hi)]
      have hfun : (fun y => fderiv ℝ (CoulombCutoff.kernelConv o ρ) y (m (Fin.last i))) =
          CoulombCutoff.kernelConv o (fun z => fderiv ℝ ρ z (m (Fin.last i))) :=
        funext fun y => hfder y _
      rw [hfun]
      obtain ⟨h1, h2, h3⟩ := kc_slice hρ hint hbd (m (Fin.last i))
      have key := (ih (fun z => fderiv ℝ ρ z (m (Fin.last i))) (R * ‖m (Fin.last i)‖) h1 h2 h3).2
        i hi x (Fin.init m)
      rw [key]
      have hfun2 : (fun y => iteratedFDeriv ℝ i (fun z => fderiv ℝ ρ z (m (Fin.last i))) y
          (Fin.init m)) = fun y => iteratedFDeriv ℝ (i + 1) ρ y m := by
        funext y
        rw [kc_iteratedFDeriv_eval hρi y (m (Fin.last i)) (Fin.init m), Fin.snoc_init_self]
      rw [hfun2]

/-! ## Hölder top derivative gives one more derivative -/

/-- `K ∗ ρ ∈ C^{m+1}` when `ρ ∈ C^m` and `D^m ρ` is `1/2`-Hölder (induction on `m` through velocity slices). -/
theorem kc_Q (o : ℝ) (m : ℕ) : ∀ (ρ : Pos → ℝ) (R H : ℝ), ContDiff ℝ m ρ →
    (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
    (∀ j ≤ m, ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
    (∀ x y : Pos, ‖iteratedFDeriv ℝ m ρ x - iteratedFDeriv ℝ m ρ y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
    ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv o ρ) := by
  induction m with
  | zero =>
    intro ρ R H hρ hint hbd hH
    obtain ⟨C, hC0, hC⟩ := CoulombCutoff.kernelConv_C1_holder (α := 1 / 2) (by norm_num) (by norm_num)
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by
      have := hbd 0 le_rfl x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 le_rfl).norm)
    have hHρ : ∀ x y : Pos, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ) := fun x y => by
      have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 ρ x - iteratedFDeriv ℝ 0 ρ y) (fun i => Fin.elim0 i)
      have h2 : (iteratedFDeriv ℝ 0 ρ x - iteratedFDeriv ℝ 0 ρ y) (fun i => Fin.elim0 i) =
          ρ x - ρ y := by
        simp [iteratedFDeriv_zero_apply]
      rw [h2] at h1
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
      rw [← Real.norm_eq_abs]
      exact h1.trans (hH x y)
    simpa using (hC o ρ R H hint0 hRabs hHρ).1
  | succ m ih =>
    intro ρ R H hρ hint hbd hH
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_cast; omega)
    have hRabs : ∀ x, |ρ x| ≤ R := fun x => by
      have := hbd 0 (Nat.zero_le _) x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hfd : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R := fun x => by
      have := hbd 1 (by omega) x
      rwa [norm_iteratedFDeriv_one] at this
    have hint0 : Integrable ρ :=
      (integrable_norm_iff (hρ.continuous.aestronglyMeasurable)).1
        (by simpa only [norm_iteratedFDeriv_zero] using (hint 0 (Nat.zero_le _)).norm)
    have hint1 : Integrable (fun x => fderiv ℝ ρ x) := by
      refine (integrable_norm_iff (hρ1.continuous_fderiv one_ne_zero).aestronglyMeasurable).1 ?_
      simpa only [norm_iteratedFDeriv_one] using (hint 1 (by omega)).norm
    have hdiff : ∀ x, DifferentiableAt ℝ (CoulombCutoff.kernelConv o ρ) x := fun x =>
      CoulombCutoff.differentiableAt_kernelConv o hρ1 hint0 hint1 hRabs hfd x
    have hfder : ∀ x v, fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v =
        CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) x := fun x v =>
      CoulombCutoff.fderiv_kernelConv_apply o hρ1 hint0 hint1 hRabs hfd x v
    have hcd : ContDiff ℝ (m + 1) (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x) := by
      rw [contDiff_clm_apply_iff]
      intro v
      have hfun : (fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x v) =
          CoulombCutoff.kernelConv o (fun y => fderiv ℝ ρ y v) := funext fun x => hfder x v
      rw [hfun]
      obtain ⟨h1, h2, h3⟩ := kc_slice hρ hint hbd v
      have hHv : ∀ x y : Pos, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ ρ z v) x -
          iteratedFDeriv ℝ m (fun z => fderiv ℝ ρ z v) y‖ ≤ (H * ‖v‖) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        intro x y
        calc _ ≤ _ := kc_norm_slice_sub_le hρ x y v
          _ ≤ (H * ‖x - y‖ ^ (1 / 2 : ℝ)) * ‖v‖ := mul_le_mul_of_nonneg_right (hH x y) (norm_nonneg _)
          _ = (H * ‖v‖) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
      exact ih (fun y => fderiv ℝ ρ y v) (R * ‖v‖) (H * ‖v‖) h1 h2 h3 hHv
    have hK : ContDiff ℝ (m + 1 + 1) (CoulombCutoff.kernelConv o ρ) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨fun x => fderiv ℝ (CoulombCutoff.kernelConv o ρ) x, hcd,
        fun x => (hdiff x).hasFDerivAt⟩
    exact hK

/-! ## Sup bound at a given order -/

theorem kc_sup_order {ρ : Pos → ℝ} {j : ℕ} {R : ℝ} (hρ : ContDiff ℝ j ρ)
    (hint : Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x))
    (hR : ∀ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) (hI : ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R)
    (hF : ∀ (x : Pos) (m : Fin j → Pos), iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x m =
        CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ j ρ y m) x) (x : Pos) :
    ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ (4 * Real.pi + 1) * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  refine kc_opNorm_le_of_unit (mul_nonneg (by positivity) hR0) fun m hm => ?_
  obtain ⟨hg, hgR, hgI⟩ := kc_value_unit hρ hint hR hI m hm
  rw [hF x m]
  have h : ‖CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ j ρ y m) x‖ ≤
      4 * Real.pi * R + ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| := by
    have := CoulombCutoff.norm_kernelConv_le_one 1 hg hgR x
    simpa only [abs_one, one_mul] using this
  calc _ ≤ 4 * Real.pi * R + ∫ y : Pos, |iteratedFDeriv ℝ j ρ y m| := h
    _ ≤ 4 * Real.pi * R + R := by linarith
    _ = (4 * Real.pi + 1) * R := by ring

/-! ## V3 -/

/-- (V3) Kernel convolution, derivatives and log-Lipschitz gain (plan statement). -/
theorem kernelConv_holder_top (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      ContDiff ℝ m (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * R) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x - iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y‖
          ≤ C₀ * R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := CoulombCutoff.kernelConv_logLipschitz
  refine ⟨(4 * Real.pi + 1) + 6 * |C₁|, by positivity, fun ρ R hρ hint hR hI => ?_⟩
  obtain ⟨hKc, hF⟩ := kc_formula 1 m ρ R hρ hint hR
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Nat.zero_le _) 0)
  have hC1 : 0 ≤ |C₁| := abs_nonneg _
  refine ⟨hKc, fun j hj x => ?_, fun x y hxy => ?_⟩
  · refine (kc_sup_order (hρ.of_le (by exact_mod_cast hj)) (hint j hj) (hR j hj) (hI j hj)
      (fun x m => hF j hj x m) x).trans ?_
    nlinarith [mul_nonneg hC1 hR0]
  · refine kc_opNorm_le_of_unit (mul_nonneg (mul_nonneg
      (by positivity) hR0) (Real.rpow_nonneg (norm_nonneg _) _)) fun m' hm' => ?_
    rw [sub_apply, hF m le_rfl x m', hF m le_rfl y m']
    obtain ⟨hg, hgR, hgI⟩ := kc_value_unit hρ (hint m le_rfl) (hR m le_rfl) (hI m le_rfl) m' hm'
    have hk := kc_kernel_holder hC₁ 1 hg hgR x y hxy
    simp only [abs_one, mul_one] at hk
    have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hA : 3 * |C₁| * (R + ∫ z, |iteratedFDeriv ℝ m ρ z m'|) ≤ 6 * |C₁| * R := by
      nlinarith [hgI]
    calc _ ≤ 3 * |C₁| * (R + ∫ z, |iteratedFDeriv ℝ m ρ z m'|) * ‖x - y‖ ^ (1 / 2 : ℝ) := hk
      _ ≤ 6 * |C₁| * R * ‖x - y‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hA hr
      _ ≤ ((4 * Real.pi + 1) + 6 * |C₁|) * R * ‖x - y‖ ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hr
          nlinarith [Real.pi_pos]

/-! ## V4 -/

/-- Top derivative of `K ∗ ρ` as the derivative of the convolution of `D^m ρ` along the first slot. -/
theorem kc_top_eq {ρ : Pos → ℝ} {m : ℕ} (hK : ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ))
    (hF : ∀ (x : Pos) (m' : Fin m → Pos), iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x m' =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y m') x) (x : Pos)
    (m'' : Fin (m + 1) → Pos) :
    iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x m'' =
      fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x (m'' 0) := by
  have hD : Differentiable ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) :=
    hK.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
  have hfun : (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m'')) =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m'')) :=
    funext fun y => hF y _
  have hcomp : fderiv ℝ (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m'')) x
      (m'' 0) = (fderiv ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) x (m'' 0)) (Fin.tail m'') := by
    have h1 : HasFDerivAt (fun y => iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) y (Fin.tail m''))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Pos) Pos (Fin.tail m'')).comp
          (fderiv ℝ (iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ)) x)) x :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Pos) Pos (Fin.tail m'')).hasFDerivAt.comp x
        (hD x).hasFDerivAt
    rw [h1.fderiv]
    rfl
  rw [iteratedFDeriv_succ_apply_left, ← hfun, hcomp]

/-- (V4) One more derivative: `E = K ∗ ρ ∈ C^{m+1}` with bounds and `1/2`-Hölder top derivative (plan statement). -/
theorem kernelConv_next (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ρ : Pos → ℝ) (R H : ℝ), ContDiff ℝ m ρ →
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j ρ x)) →
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j ρ x‖ ≤ R) →
      (∀ x y : Pos, ‖iteratedFDeriv ℝ m ρ x - iteratedFDeriv ℝ m ρ y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) →
      ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (CoulombCutoff.kernelConv 1 ρ) x‖ ≤ C₀ * (R + H)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x -
            iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) y‖ ≤
          C₀ * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := CoulombCutoff.kernelConv_C1_holder (α := 1 / 2) (by norm_num) (by norm_num)
  have hpi : 0 ≤ 4 * Real.pi + 1 := by positivity
  refine ⟨4 * Real.pi + 1 + 2 * C, by linarith, fun ρ R H hρ hint hbd hI hH => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hbd 0 (Nat.zero_le _) 0)
  have hH0 : 0 ≤ H := by
    have he : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos)‖ = 1 := by simp
    have h := hH 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [zero_sub, norm_neg, he, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨hKc, hF⟩ := kc_formula 1 m ρ R hρ hint hbd
  have hFm : ∀ (x : Pos) (m' : Fin m → Pos), iteratedFDeriv ℝ m (CoulombCutoff.kernelConv 1 ρ) x m' =
      CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y m') x := fun x m' => hF m le_rfl x m'
  have hK : ContDiff ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) := kc_Q 1 m ρ R H hρ hint hbd hH
  have hgest : ∀ m'' : Fin (m + 1) → Pos, (∀ i, ‖m'' i‖ ≤ 1) →
      (∀ x, ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x‖ ≤
          2 * C * (R + H)) ∧
      ∀ x y : Pos, ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) x -
          fderiv ℝ (CoulombCutoff.kernelConv 1 (fun y => iteratedFDeriv ℝ m ρ y (Fin.tail m''))) y‖ ≤
        2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro m'' hm''
    obtain ⟨hg, hgR, hgI⟩ := kc_value_unit (hρ.of_le (by norm_cast) : ContDiff ℝ m ρ) (hint m le_rfl)
      (hbd m le_rfl) (hI m le_rfl) (Fin.tail m'') (fun i => hm'' i.succ)
    have hgH : ∀ x y : Pos, |iteratedFDeriv ℝ m ρ x (Fin.tail m'') - iteratedFDeriv ℝ m ρ y (Fin.tail m'')| ≤
        H * ‖x - y‖ ^ (1 / 2 : ℝ) := fun x y => by
      have h := kc_slice_sub_unit (F := fun z => iteratedFDeriv ℝ m ρ z) (Fin.tail m'')
        (fun i => hm'' i.succ) x y
      rw [← Real.norm_eq_abs]
      exact h.trans (hH x y)
    obtain ⟨-, hsup, hHold⟩ := hC 1 _ R H hg hgR hgH
    have hI' : ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')| ≤ R := hgI
    have hconst : C * |(1 : ℝ)| * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|) ≤
        2 * C * (R + H) := by
      rw [abs_one, mul_one]
      calc C * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|)
          ≤ C * (2 * (R + H)) := mul_le_mul_of_nonneg_left (by linarith) hC0
        _ = 2 * C * (R + H) := by ring
    refine ⟨fun x => (hsup x).trans hconst, fun x y => ?_⟩
    calc _ ≤ C * |(1 : ℝ)| * (R + H + ∫ z : Pos, |iteratedFDeriv ℝ m ρ z (Fin.tail m'')|) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          hHold x y
      _ ≤ 2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (norm_nonneg _) _)
  have htop : ∀ x, ‖iteratedFDeriv ℝ (m + 1) (CoulombCutoff.kernelConv 1 ρ) x‖ ≤
      (4 * Real.pi + 1 + 2 * C) * (R + H) := by
    intro x
    refine kc_opNorm_le_of_unit (mul_nonneg (by linarith) (add_nonneg hR0 hH0)) fun m'' hm'' => ?_
    rw [kc_top_eq hK hFm x m'']
    have hb := (hgest m'' hm'').1 x
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (hm'' 0))).trans ?_
    nlinarith [mul_nonneg hC0 (add_nonneg hR0 hH0), mul_nonneg hpi hH0]
  refine ⟨hK, fun j hj x => ?_, fun x y hxy => ?_⟩
  · rcases Nat.lt_or_ge m j with hjm | hjm
    · obtain rfl : j = m + 1 := by omega
      exact htop x
    · refine (kc_sup_order (hρ.of_le (by exact_mod_cast hjm)) (hint j hjm) (hbd j hjm) (hI j hjm)
        (fun x m' => hF j hjm x m') x).trans ?_
      nlinarith [mul_nonneg hC0 (add_nonneg hR0 hH0), mul_nonneg hpi hH0]
  · have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    refine kc_opNorm_le_of_unit (mul_nonneg (by linarith) (add_nonneg hR0 hH0) |> fun h =>
      mul_nonneg h hr) fun m'' hm'' => ?_
    rw [sub_apply, kc_top_eq hK hFm x m'', kc_top_eq hK hFm y m'']
    obtain ⟨-, hgx⟩ := hgest m'' hm''
    have hd := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) x -
        fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) y) (m'' 0))
    rw [sub_apply] at hd
    calc _ ≤ _ := hd
      _ ≤ ‖fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) x -
          fderiv ℝ (CoulombCutoff.kernelConv 1 (fun z => iteratedFDeriv ℝ m ρ z (Fin.tail m''))) y‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (hm'' 0)
      _ ≤ 2 * C * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) := hgx x y
      _ ≤ (4 * Real.pi + 1 + 2 * C) * (R + H) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi hH0, mul_nonneg hC0 (add_nonneg hR0 hH0)]) hr

end RepulsiveChaos.ExampleSplit
