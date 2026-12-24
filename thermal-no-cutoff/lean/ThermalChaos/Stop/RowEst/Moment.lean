module
public import ThermalChaos.Partition.Split
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Setting.Equilibrium
public import ThermalChaos.Partition.Marks.Fixed
public import ThermalChaos.Infra.OneSided
public import ThermalChaos.Stop.RowEst.Marks

/-! Gate E2b, block A, row estimate part (2), moments (RW4, RW5, RW6). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- Second-order bound for the exponential on `[0,1]`: `e^{tY} ≤ 1 + tY + (e^t - 1 - t) Y²`.
Proof: termwise on the exponential series, `Y^n ≤ Y²` for `n ≥ 2`. -/
theorem exp_second_order (t Y : ℝ) (ht : 0 ≤ t) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) :
    Real.exp (t * Y) ≤ 1 + t * Y + (Real.exp t - 1 - t) * Y ^ 2 := by
  have ha := NormedSpace.expSeries_div_hasSum_exp (t * Y)
  have hb := NormedSpace.expSeries_div_hasSum_exp t
  rw [← Real.exp_eq_exp_ℝ] at ha hb
  set d : ℕ → ℝ := fun n => (t * Y) ^ n / n.factorial - Y ^ 2 * (t ^ n / n.factorial) with hd
  have hD : HasSum d (Real.exp (t * Y) - Y ^ 2 * Real.exp t) := by
    have := ha.sub (hb.mul_left (Y ^ 2))
    have hfun : d = fun n => (t * Y) ^ n / n.factorial - Y ^ 2 * (t ^ n / n.factorial) := hd
    rw [hfun]
    exact this
  have hcmp : ∀ n, d n ≤ (fun n => if n < 2 then d n else 0) n := by
    intro n
    by_cases hn : n < 2
    · simp [hn]
    · simp only [hn, if_false]
      have hpow : Y ^ n ≤ Y ^ 2 := pow_le_pow_of_le_one hY0 hY1 (by omega)
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have h1 : (t * Y) ^ n / n.factorial ≤ Y ^ 2 * (t ^ n / n.factorial) := by
        have e1 : (t * Y) ^ n / (n.factorial : ℝ) = (t ^ n * Y ^ n) / (n.factorial : ℝ) := by rw [mul_pow]
        have e2 : Y ^ 2 * (t ^ n / (n.factorial : ℝ)) = (Y ^ 2 * t ^ n) / (n.factorial : ℝ) := by ring
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ hfac.le
        have htn : 0 ≤ t ^ n := pow_nonneg ht n
        nlinarith [mul_le_mul_of_nonneg_left hpow htn]
      simp only [hd]
      linarith
  have hG : HasSum (fun n => if n < 2 then d n else 0) (d 0 + d 1) := by
    have hzero : ∀ b ∉ Finset.range 2, (fun n : ℕ => if n < 2 then d n else 0) b = 0 := by
      intro b hb
      have hb' : ¬ b < 2 := by simpa using hb
      simp [hb']
    have hs : HasSum (fun n : ℕ => if n < 2 then d n else 0)
        (∑ b ∈ Finset.range 2, (if b < 2 then d b else 0)) := hasSum_sum_of_ne_finset_zero hzero
    simpa [Finset.sum_range_succ] using hs
  have hle := hasSum_le hcmp hD hG
  simp only [hd] at hle
  norm_num at hle
  nlinarith [hle]

/-- Per-coordinate bound: `∫ N^{Y} dμ ≤ 1 + log N (q N b) + N (q N)² v` for `Y = q N h(z, ·) ∈ [0,1]`. -/
theorem coord_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) {N : ℕ} (hN : 1 ≤ N) (z : α)
    (hcap : ∀ y, q N * h z y ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (Real.log N * (q N * h z y))) ∂ν ≤
      ENNReal.ofReal (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) := by
  set t : ℝ := Real.log N with ht_def
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast hN)
  have hexpt : Real.exp t = N := Real.exp_log hNpos
  have hqN : 0 ≤ q N := by unfold q; positivity
  set Y : α → ℝ := fun y => q N * h z y with hY_def
  have hY0 : ∀ y, 0 ≤ Y y := fun y => mul_nonneg hqN (hh.nonneg z y)
  have hY1 : ∀ y, Y y ≤ 1 := hcap
  have hpt : ∀ y, Real.exp (t * Y y) ≤ 1 + t * Y y + N * (Y y) ^ 2 := by
    intro y
    have h1 := exp_second_order t (Y y) ht (hY0 y) (hY1 y)
    rw [hexpt] at h1
    have h2 : (N - 1 - t) * (Y y) ^ 2 ≤ N * (Y y) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    nlinarith [h1, h2]
  have hYint : Integrable Y ν := (hh.rowInt z).const_mul (q N)
  have hY2int : Integrable (fun y => (Y y) ^ 2) ν := by
    have : (fun y => (Y y) ^ 2) = fun y => (q N) ^ 2 * (h z y) ^ 2 := by
      funext y; simp only [hY_def, mul_pow]
    rw [this]
    exact (hh.rowSqInt z).const_mul _
  have hFint : Integrable (fun y => 1 + t * Y y + N * (Y y) ^ 2) ν :=
    ((integrable_const (1 : ℝ)).add (hYint.const_mul t)).add (hY2int.const_mul (N : ℝ))
  have hFnn : ∀ y, 0 ≤ 1 + t * Y y + N * (Y y) ^ 2 := fun y => by
    have := hY0 y
    have : 0 ≤ t * Y y := mul_nonneg ht this
    have : 0 ≤ (N : ℝ) * (Y y) ^ 2 := mul_nonneg hNpos.le (sq_nonneg _)
    linarith
  have hlint : ∫⁻ y, ENNReal.ofReal (Real.exp (t * Y y)) ∂ν ≤
      ∫⁻ y, ENNReal.ofReal (1 + t * Y y + N * (Y y) ^ 2) ∂ν :=
    lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hpt y))
  have hint : ∫⁻ y, ENNReal.ofReal (1 + t * Y y + N * (Y y) ^ 2) ∂ν =
      ENNReal.ofReal (∫ y, (1 + t * Y y + N * (Y y) ^ 2) ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hFnn)).symm
  have hval : ∫ y, (1 + t * Y y + N * (Y y) ^ 2) ∂ν
      = 1 + t * ∫ y, Y y ∂ν + N * ∫ y, (Y y) ^ 2 ∂ν := by
    have hA : Integrable (fun y => 1 + t * Y y) ν := (integrable_const (1 : ℝ)).add (hYint.const_mul t)
    have hB : Integrable (fun y => (N : ℝ) * (Y y) ^ 2) ν := hY2int.const_mul _
    rw [show (∫ y, (1 + t * Y y + N * (Y y) ^ 2) ∂ν) = (∫ y, (1 + t * Y y) ∂ν) + ∫ y, (N : ℝ) * (Y y) ^ 2 ∂ν
      from integral_add hA hB]
    rw [show (∫ y, (1 + t * Y y) ∂ν) = (∫ y, (1 : ℝ) ∂ν) + ∫ y, t * Y y ∂ν from
      integral_add (integrable_const _) (hYint.const_mul t)]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    simp
  have hYm : ∫ y, Y y ∂ν ≤ q N * b := by
    have := hh.rowBound z
    unfold rowMean at this
    rw [hY_def]
    simp only
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left this hqN
  have hY2m : ∫ y, (Y y) ^ 2 ∂ν ≤ (q N) ^ 2 * v := by
    have := hh.rowSqBound z
    have hfun : (fun y => (Y y) ^ 2) = fun y => (q N) ^ 2 * (h z y) ^ 2 := by
      funext y; simp only [hY_def, mul_pow]
    rw [hfun, integral_const_mul]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (Real.log N * (q N * h z y))) ∂ν
      = ∫⁻ y, ENNReal.ofReal (Real.exp (t * Y y)) ∂ν := rfl
    _ ≤ ∫⁻ y, ENNReal.ofReal (1 + t * Y y + N * (Y y) ^ 2) ∂ν := hlint
    _ = ENNReal.ofReal (1 + t * ∫ y, Y y ∂ν + N * ∫ y, (Y y) ^ 2 ∂ν) := by rw [hint, hval]
    _ ≤ ENNReal.ofReal (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : t * ∫ y, Y y ∂ν ≤ t * (q N * b) := mul_le_mul_of_nonneg_left hYm ht
        have h2 : (N : ℝ) * ∫ y, (Y y) ^ 2 ∂ν ≤ N * ((q N) ^ 2 * v) :=
          mul_le_mul_of_nonneg_left hY2m hNpos.le
        linarith

/-- Constant bound: `(1 + x)^k ≤ e^v N` for the product of `k ≤ N` coordinate factors. -/
theorem final_const (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) (b v : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hv : 0 ≤ v) :
    (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) ^ k ≤ Real.exp v * N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNq : (N : ℝ) * q N = 1 := by unfold q; exact mul_inv_cancel₀ hNpos.ne'
  have hqN : 0 ≤ q N := by unfold q; positivity
  have ht : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set x : ℝ := Real.log N * (q N * b) + N * ((q N) ^ 2 * v) with hx_def
  have hx0 : 0 ≤ x := by
    have h1 : 0 ≤ Real.log N * (q N * b) := mul_nonneg ht (mul_nonneg hqN hb0)
    have h2 : 0 ≤ (N : ℝ) * ((q N) ^ 2 * v) := mul_nonneg hNpos.le (mul_nonneg (sq_nonneg _) hv)
    linarith
  have hc : 1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v) = 1 + x := by rw [hx_def]; ring
  rw [hc]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : (1 + x) ^ k ≤ (Real.exp x) ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [← Real.exp_nat_mul] at h2
  have hkN : (k : ℝ) * x ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx0
  have h3 : Real.exp ((k : ℝ) * x) ≤ Real.exp ((N : ℝ) * x) := Real.exp_le_exp.2 hkN
  have hNx : (N : ℝ) * x = Real.log N * b + v := by
    rw [hx_def]
    have e1 : (N : ℝ) * (Real.log N * (q N * b)) = Real.log N * b := by
      calc (N : ℝ) * (Real.log N * (q N * b)) = Real.log N * b * ((N : ℝ) * q N) := by ring
        _ = Real.log N * b := by rw [hNq, mul_one]
    have e2 : (N : ℝ) * (N * ((q N) ^ 2 * v)) = v := by
      calc (N : ℝ) * (N * ((q N) ^ 2 * v)) = v * ((N : ℝ) * q N) ^ 2 := by ring
        _ = v := by rw [hNq]; ring
    linarith
  have h4 : Real.exp (Real.log N * b) ≤ N := by
    have : Real.exp (Real.log N * b) ≤ Real.exp (Real.log N) :=
      Real.exp_le_exp.2 (by nlinarith)
    rwa [Real.exp_log hNpos] at this
  have h5 : Real.exp ((N : ℝ) * x) ≤ Real.exp v * N := by
    rw [hNx, Real.exp_add]
    nlinarith [Real.exp_pos v, Real.exp_pos (Real.log N * b)]
  exact h2.trans (h3.trans h5)

/-- Product of coordinate factors, generic form of the power moment (RW4). -/
theorem power_moment_generic {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (hb : b ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (hcap : ∀ z y, q N * h z y ≤ 1) (i : Fin N) (x : Fin N → α) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (Real.log N * (q N *
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), h (x i) (X j))))
      ∂(Measure.pi fun _ : Fin N => ν) ≤ ENNReal.ofReal (Real.exp v * N) := by
  have hb0 : 0 ≤ b := hh.b_nonneg
  have hv0 : 0 ≤ v := hh.v_nonneg
  set s := Finset.univ.filter (fun j : Fin N => j ≠ i) with hs
  set G : Fin N → α → ℝ≥0∞ := fun j y =>
    ENNReal.ofReal (Real.exp (Real.log N * (q N * h (x i) y))) with hG
  have hrow : Measurable (fun y => h (x i) y) :=
    hh.measurable.comp (measurable_const.prodMk measurable_id)
  have hGm : ∀ j, Measurable (G j) := fun j =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul hrow)))
  have hprod : ∀ X : Fin N → α, ENNReal.ofReal (Real.exp (Real.log N * (q N *
        ∑ j ∈ s, h (x i) (X j)))) = ∏ j ∈ s, G j (X j) := by
    intro X
    have e : Real.log N * (q N * ∑ j ∈ s, h (x i) (X j))
        = ∑ j ∈ s, Real.log N * (q N * h (x i) (X j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [e, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
  have hind : ProbabilityTheory.iIndepFun (fun j (ω : Fin N → α) => G j (ω j)) (Measure.pi fun _ : Fin N => ν) :=
    ProbabilityTheory.iIndepFun_pi (fun j => (hGm j).aemeasurable)
  have hmarg : ∀ j, ∫⁻ ω, G j (ω j) ∂(Measure.pi fun _ : Fin N => ν) = ∫⁻ y, G j y ∂ν := by
    intro j
    have hmap : Measure.map (Function.eval j) (Measure.pi fun _ : Fin N => ν) = ν := by
      rw [Measure.pi_map_eval]
      simp
    have hl := lintegral_map (hGm j) (measurable_pi_apply j) (μ := Measure.pi fun _ : Fin N => ν)
    rw [hmap] at hl
    exact hl.symm
  have hcoord : ∀ j ∈ s, ∫⁻ y, G j y ∂ν ≤ ENNReal.ofReal (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) :=
    fun j _ => coord_bound ν h b v hh hN (x i) (fun y => hcap (x i) y)
  have hk : s.card ≤ N := by
    have := Finset.card_le_univ s
    simpa using this
  have hqN : 0 ≤ q N := by unfold q; positivity
  have ht : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc0 : 0 ≤ 1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v) := by
    have h1 : 0 ≤ Real.log N * (q N * b) := mul_nonneg ht (mul_nonneg hqN hb0)
    have h2 : 0 ≤ (N : ℝ) * ((q N) ^ 2 * v) := mul_nonneg hNpos.le (mul_nonneg (sq_nonneg _) hv0)
    linarith
  have s1 : ∫⁻ X : Fin N → α, ENNReal.ofReal (Real.exp (Real.log N * (q N * ∑ j ∈ s, h (x i) (X j))))
        ∂(Measure.pi fun _ : Fin N => ν) = ∫⁻ X : Fin N → α, ∏ j ∈ s, G j (X j)
          ∂(Measure.pi fun _ : Fin N => ν) :=
    lintegral_congr (fun X => hprod X)
  have s2 : ∫⁻ X : Fin N → α, ∏ j ∈ s, G j (X j) ∂(Measure.pi fun _ : Fin N => ν)
      = ∏ j ∈ s, ∫⁻ X : Fin N → α, G j (X j) ∂(Measure.pi fun _ : Fin N => ν) :=
    ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s (fun (j : Fin N) (X : Fin N → α) => G j (X j)) hind
      (fun j => (hGm j).comp (measurable_pi_apply j))
  have s3 : ∏ j ∈ s, ∫⁻ X : Fin N → α, G j (X j) ∂(Measure.pi fun _ : Fin N => ν)
      = ∏ j ∈ s, ∫⁻ y, G j y ∂ν := Finset.prod_congr rfl (fun j _ => hmarg j)
  have s4 : ∏ j ∈ s, ∫⁻ y, G j y ∂ν
      ≤ ∏ j ∈ s, ENNReal.ofReal (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) :=
    Finset.prod_le_prod (fun j hj => hcoord j hj)
  have s5 : ∏ j ∈ s, ENNReal.ofReal (1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v))
      = ENNReal.ofReal ((1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) ^ s.card) := by
    rw [Finset.prod_const, ← ENNReal.ofReal_pow hc0]
  have s6 : ENNReal.ofReal ((1 + Real.log N * (q N * b) + N * ((q N) ^ 2 * v)) ^ s.card)
      ≤ ENNReal.ofReal (Real.exp v * N) :=
    ENNReal.ofReal_le_ofReal (final_const N s.card hN hk b v hb0 hb hv0)
  rw [s1, s2, s3]
  exact s4.trans (s5 ▸ s6)

/-- RW4 (Correction, as the corrected plan: `N^{C a²} ≤ N` needs `C a² ≤ 1`, so `a ≤ a₂(g, Cρ)`).
Conditional moment of the row sum: fixing `X_i = x_i`, the other rows are i.i.d. `mu` and the sum
`E N^{rowSum}` is at most `C N`. -/
theorem row2_power_moment (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₂ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (x : Fin N → Position g) (i : Fin N),
        ∫⁻ X, ENNReal.ofReal (Real.exp (Real.log N * rowSum g a (Function.update X i (x i)) i))
          ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (C * N) := by
  obtain ⟨C0, hC0, hdat⟩ := hKernel_data g hg Cρ hCρ
  obtain ⟨Cs, hCs, hsplit⟩ := split_kernel g hg
  have hden : 0 < C0 + 1 := by linarith
  refine ⟨min (1/32) (1/(C0+1)), lt_min (by norm_num) (div_pos one_pos hden),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun a ha haA => ?_⟩
  have ha' : a < 1/16 := lt_of_le_of_lt (haA.trans (min_le_left _ _)) (by norm_num)
  have ha₂ : a ≤ 1/(C0+1) := haA.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hdat a ha ha'
  obtain ⟨N₁, hN₁⟩ := hsplit a ha ha'
  refine ⟨Real.exp (C0 * a), Real.exp_pos _, N₀ + N₁ + 2, fun ρ hρ N hN hN2 x i => ?_⟩
  have hN2N : 2 ≤ N := by omega
  have := mu_probability g Cρ ρ hρ
  have hKD := hN₀ N (by omega) hN2N ρ hρ
  have hcap : ∀ z y : Position g, q N * hKernel g a N (z.val - y.val) ≤ 1 :=
    fun z y => ((hN₁ N (by omega) hN2N).2.2.2.1 (z.val - y.val)).2
  have hb : C0 * a ^ 2 ≤ 1 := by
    have h1 : a * (C0 + 1) ≤ 1 := (le_div_iff₀ hden).1 ha₂
    have h2 : a ^ 2 ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0.le]
  have hrs : ∀ X : Fin N → Position g, rowSum g a (Function.update X i (x i)) i
      = q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (fun x y : Position g => hKernel g a N (x.val - y.val)) (x i) (X j) := by
    intro X
    unfold rowSum
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Function.update_self, Function.update_of_ne hj.2]
  simp only [hrs]
  exact power_moment_generic (mu g ρ) _ (C0 * a ^ 2) (C0 * a) hKD hb (by omega)
    (fun z y => hcap z y) i x

end ThermalChaos.StopProofs
