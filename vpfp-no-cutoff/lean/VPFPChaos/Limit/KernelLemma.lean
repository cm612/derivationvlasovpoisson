module

public import VPFPChaos.Limit.Shear

/-!
# Group G, part 3: the kernel lemma (blueprint `LIMIT.md`, G4)

The kernel lemma `‖T_κ^τ h‖_B ≤ 4 (∫ |κ| ⟨b⟩⁴) ‖h‖_B` (`shearOp_normB_le`, `shearOpD_normB_le`).

Deviation from the blueprint: the Minkowski integral inequality (G0) is not used. The estimate is
obtained from the weighted Jensen (Hölder) inequality `lintegral_weighted_jensen` applied with the
finite measure `|κ| ⟨b⟩⁴ dq` on the kernel variable, followed by Tonelli and the shear invariance
`lintegral_shear_domain`. This gives the same constant `4 ∫ |κ| ⟨b⟩⁴`.

Main declarations: `lintegral_weighted_jensen`, `shear_lintegral_core`, `jb_shear_bound`,
`shearOp_normB_le`, `shearOpD_normB_le`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Weighted Jensen (Hölder) inequality for lower integrals:
`(∫ w h)^p ≤ (∫ w)^{p-1} ∫ w h^p` for `p ≥ 1`. -/
theorem lintegral_weighted_jensen {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ}
    (hp : 1 ≤ p) {w h : α → ℝ≥0∞} (hw : Measurable w) (hh : Measurable h) :
    (∫⁻ a, w a * h a ∂μ) ^ p ≤ (∫⁻ a, w a ∂μ) ^ (p - 1) * ∫⁻ a, w a * h a ^ p ∂μ := by
  rcases hp.eq_or_lt with h1 | h1
  · subst h1
    simp
  have hpos : 0 < p := by linarith
  have hp0 : 0 ≤ p := hpos.le
  set q := p.conjExponent with hqdef
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent h1
  have hsum : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, inv_zero, add_zero] at hsum
    have := inv_eq_one.mp hsum
    linarith
  have hqinv : 0 ≤ 1 / q := by
    have : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
    rw [one_div]
    linarith
  have hpinv : 0 ≤ 1 / p := by
    rw [one_div]
    exact inv_nonneg.mpr hp0
  have hsum' : 1 / q + 1 / p = 1 := by
    rw [one_div, one_div, add_comm]
    exact hsum
  have hqp : (1 / q) * p = p - 1 := by
    have : q⁻¹ = 1 - p⁻¹ := by linarith
    rw [one_div, this]
    field_simp
  set f : α → ℝ≥0∞ := fun a => w a ^ (1 / q) with hf
  set g : α → ℝ≥0∞ := fun a => w a ^ (1 / p) * h a with hg
  have hfa : ∀ a, f a ^ q = w a := by
    intro a
    simp only [hf]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one]
  have hga : ∀ a, g a ^ p = w a * h a ^ p := by
    intro a
    simp only [hg]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne',
      ENNReal.rpow_one]
  have hsplit : ∀ a, w a * h a = f a * g a := by
    intro a
    simp only [hf, hg]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) hqinv hpinv, hsum',
      ENNReal.rpow_one]
  have hfm : Measurable f := hw.pow_const _
  have hgm : Measurable g := (hw.pow_const _).mul hh
  have step1 : ∫⁻ a, w a * h a ∂μ ≤ (∫⁻ a, w a ∂μ) ^ (1 / q) * (∫⁻ a, w a * h a ^ p ∂μ) ^ (1 / p) := by
    calc ∫⁻ a, w a * h a ∂μ = ∫⁻ a, (f * g) a ∂μ := lintegral_congr (fun a => hsplit a)
      _ ≤ (∫⁻ a, f a ^ q ∂μ) ^ (1 / q) * (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hfm.aemeasurable hgm.aemeasurable
      _ = (∫⁻ a, w a ∂μ) ^ (1 / q) * (∫⁻ a, w a * h a ^ p ∂μ) ^ (1 / p) := by
          simp only [hfa, hga]
  have step2 := ENNReal.rpow_le_rpow step1 hp0
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hqp,
    one_div_mul_cancel hpos.ne', ENNReal.rpow_one] at step2
  exact step2

/-- The shear-Jensen core: for `p ≥ 1`, the `L^p(Ω)` norm of `z' ↦ ∫ K(q) H(shearPt q z') dq` is
bounded by `(∫ K) · ‖H‖_{L^p(Ω)}`. -/
theorem shear_lintegral_core (G : Geometry) (τ : ℝ) {p : ℝ} (hp : 1 ≤ p) {K : Pos × Pos → ℝ≥0∞}
    (hK : Measurable K) {H : Phase → ℝ≥0∞} (hH : Measurable H)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, H (z.1 + y, z.2) = H z) :
    ∫⁻ z' in G.domain, (∫⁻ q, K q * H (shearPt τ q z')) ^ p
      ≤ (∫⁻ q, K q) ^ p * ∫⁻ z' in G.domain, H z' ^ p := by
  have hmeasT : Measurable (fun x : Phase × (Pos × Pos) => shearPt τ x.2 x.1) := by
    unfold shearPt
    fun_prop
  have hHT : Measurable (fun x : Phase × (Pos × Pos) => H (shearPt τ x.2 x.1)) :=
    hH.comp hmeasT
  have hF : Measurable (fun x : Phase × (Pos × Pos) => K x.2 * H (shearPt τ x.2 x.1) ^ p) :=
    (hK.comp measurable_snd).mul (hHT.pow_const p)
  have hHp : Measurable (fun z : Phase => H z ^ p) := hH.pow_const p
  have hPer : ∀ y ∈ G.periods, ∀ z : Phase, H (z.1 + y, z.2) ^ p = H z ^ p := by
    intro y hy z
    rw [hper y hy z]
  set A := ∫⁻ q, K q with hAdef
  have h0 : 0 ≤ p - 1 := by linarith
  have hA : A ^ (p - 1) * A = A ^ p := by
    calc A ^ (p - 1) * A = A ^ (p - 1) * A ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
      _ = A ^ ((p - 1) + 1) := (ENNReal.rpow_add_of_nonneg _ _ h0 zero_le_one).symm
      _ = A ^ p := by congr 1; ring
  calc ∫⁻ z' in G.domain, (∫⁻ q, K q * H (shearPt τ q z')) ^ p
      ≤ ∫⁻ z' in G.domain, A ^ (p - 1) * ∫⁻ q, K q * H (shearPt τ q z') ^ p := by
        refine lintegral_mono fun z' => ?_
        have hmq : Measurable (fun q : Pos × Pos => H (shearPt τ q z')) :=
          hHT.comp (measurable_const.prodMk measurable_id)
        exact lintegral_weighted_jensen volume hp hK hmq
    _ = A ^ (p - 1) * ∫⁻ z' in G.domain, ∫⁻ q, K q * H (shearPt τ q z') ^ p := by
        rw [lintegral_const_mul _ hF.lintegral_prod_right']
    _ = A ^ (p - 1) * ∫⁻ q, K q * ∫⁻ z' in G.domain, H z' ^ p := by
        congr 1
        rw [lintegral_lintegral_swap (f := fun z' q => K q * H (shearPt τ q z') ^ p)
          hF.aemeasurable]
        refine lintegral_congr fun q => ?_
        have hTq : Measurable (fun x : Phase => shearPt τ q x) := by
          unfold shearPt
          fun_prop
        rw [lintegral_const_mul _ (show Measurable (fun x : Phase => H (shearPt τ q x) ^ p) from
          hHp.comp hTq)]
        congr 1
        exact lintegral_shear_domain G τ q hHp hPer
    _ = A ^ (p - 1) * (A * ∫⁻ z' in G.domain, H z' ^ p) := by
        rw [lintegral_mul_const _ hK]
    _ = A ^ p * ∫⁻ z' in G.domain, H z' ^ p := by
        rw [← mul_assoc, hA]

/-! ## The kernel lemma -/

theorem jb_one_le (v : Pos) : 1 ≤ jb v := by
  have h2 : jb v ^ 2 = 1 + ‖v‖ ^ 2 := jb_sq v
  have hpos := jb_pos v
  nlinarith [norm_nonneg v]

/-- `⟨v⟩⁴ ≤ 4 ⟨b⟩⁴ ⟨v - b⟩⁴` (the constant of the kernel lemma). -/
theorem jb_shear_bound (v b : Pos) : jb v ^ 4 ≤ 4 * (jb b ^ 4 * jb (v - b) ^ 4) := by
  rw [jb_pow_four, jb_pow_four, jb_pow_four]
  have hpar := parallelogram_law_with_norm ℝ b (v - b)
  rw [show b + (v - b) = v by abel] at hpar
  have hx0 : 0 ≤ ‖b‖ ^ 2 := by positivity
  have hy0 : 0 ≤ ‖v - b‖ ^ 2 := by positivity
  have hw0 : 0 ≤ ‖b - (v - b)‖ ^ 2 := by positivity
  have hpar' : ‖v‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖v - b‖ ^ 2 := by linarith
  have hsq : 1 + ‖v‖ ^ 2 ≤ 2 * ((1 + ‖b‖ ^ 2) * (1 + ‖v - b‖ ^ 2)) := by
    nlinarith [mul_nonneg hx0 hy0]
  calc (1 + ‖v‖ ^ 2) ^ 2 ≤ (2 * ((1 + ‖b‖ ^ 2) * (1 + ‖v - b‖ ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsq 2
    _ = 4 * ((1 + ‖b‖ ^ 2) ^ 2 * (1 + ‖v - b‖ ^ 2) ^ 2) := by ring

/-- An elementary inequality in `ℝ≥0∞` used for the pointwise kernel bound. -/
theorem enn_shear_pw {a b c k : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (ha : a ≤ 4 * (b * c))
    (n : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal k * n) ≤ 4 * (ENNReal.ofReal (k * b) * (ENNReal.ofReal c * n)) := by
  have h1 : ENNReal.ofReal a ≤ 4 * (ENNReal.ofReal b * ENNReal.ofReal c) := by
    calc ENNReal.ofReal a ≤ ENNReal.ofReal (4 * (b * c)) := ENNReal.ofReal_le_ofReal ha
      _ = 4 * (ENNReal.ofReal b * ENNReal.ofReal c) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hb]
        norm_num
  calc ENNReal.ofReal a * (ENNReal.ofReal k * n)
      ≤ (4 * (ENNReal.ofReal b * ENNReal.ofReal c)) * (ENNReal.ofReal k * n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 4 * (ENNReal.ofReal (k * b) * (ENNReal.ofReal c * n)) := by
        rw [ENNReal.ofReal_mul hk]
        ring

/-- Measurability of the shear integrand in `(z', q)`. -/
theorem measurable_shearPt_pair (τ : ℝ) :
    Measurable (fun x : Phase × (Pos × Pos) => shearPt τ x.2 x.1) := by
  unfold shearPt
  fun_prop

theorem measurable_shearPt_q (τ : ℝ) (z' : Phase) :
    Measurable (fun q : Pos × Pos => shearPt τ q z') := by
  unfold shearPt
  fun_prop

/-- `(c^256)^(1/256) = c` in `ℝ≥0∞`. -/
theorem enn_rpow256 (c : ℝ≥0∞) : (c ^ (256:ℝ)) ^ (1 / (256:ℝ)) = c := by
  rw [← ENNReal.rpow_mul]
  norm_num

/-- Factorisation of the `256`-th root, used in the `L^256` estimate. -/
theorem enn_rpow256_mul (c A I : ℝ≥0∞) :
    (c ^ (256:ℝ) * (A ^ (256:ℝ) * I)) ^ (1 / (256:ℝ)) = c * (A * I ^ (1 / (256:ℝ))) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 1 / (256:ℝ) by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 1 / (256:ℝ) by norm_num), enn_rpow256, enn_rpow256]

/-- **Generic kernel estimate.** Let `Ψ q z'` be a kernel integrand with `‖Ψ q z'‖ ≤ k(q) ‖g(shearPt q z')‖`,
where `k ≥ 0` has finite weighted mass `∫ k ⟨b⟩⁴`. Then `‖∫ Ψ(·, z')dq‖_B ≤ 4 (∫ k ⟨b⟩⁴) ‖g‖_B`. -/
theorem shear_normB_generic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (G : Geometry)
    (τ : ℝ) {k : Pos × Pos → ℝ} (hk : Measurable k) (hk0 : ∀ q, 0 ≤ k q)
    (hki : Integrable (fun q => k q * jb q.2 ^ 4))
    {Ψ : Pos × Pos → Phase → ℝ} (hΨm : Measurable (fun x : Phase × (Pos × Pos) => Ψ x.2 x.1))
    {g : Phase → F} (hg : Measurable g)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z)
    (hΨb : ∀ q z, ‖Ψ q z‖ₑ ≤ ENNReal.ofReal (k q) * ‖g (shearPt τ q z)‖ₑ) :
    normB G (fun z' => ∫ q, Ψ q z') ≤
      4 * ENNReal.ofReal (∫ q, k q * jb q.2 ^ 4) * normB G g := by
  have hjb4 : Measurable (fun q : Pos × Pos => jb q.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  have hjb4' : Measurable (fun z : Phase => jb z.2 ^ 4) :=
    (measurable_jb.comp measurable_snd).pow_const 4
  set M := ∫ q, k q * jb q.2 ^ 4 with hM
  set K : Pos × Pos → ℝ≥0∞ := fun q => ENNReal.ofReal (k q * jb q.2 ^ 4) with hKdef
  have hKm : Measurable K := ENNReal.measurable_ofReal.comp (hk.mul hjb4)
  have hKint : ∫⁻ q, K q = ENNReal.ofReal M :=
    (ofReal_integral_eq_lintegral_ofReal hki
      (ae_of_all _ fun q => mul_nonneg (hk0 q) (by positivity))).symm
  set H : Phase → ℝ≥0∞ := fun z => ‖jb z.2 ^ 4 • g z‖ₑ with hHdef
  have hHm : Measurable H := (hjb4'.smul hg).eNorm
  have hHper : ∀ y ∈ G.periods, ∀ z : Phase, H (z.1 + y, z.2) = H z := by
    intro y hy z
    show ‖jb z.2 ^ 4 • g (z.1 + y, z.2)‖ₑ = ‖jb z.2 ^ 4 • g z‖ₑ
    rw [hper y hy z]
  have hH1m : Measurable (fun z : Phase => ‖g z‖ₑ) := hg.eNorm
  have hH1per : ∀ y ∈ G.periods, ∀ z : Phase, ‖g (z.1 + y, z.2)‖ₑ = ‖g z‖ₑ := by
    intro y hy z
    rw [hper y hy z]
  have hI : StronglyMeasurable (fun z' : Phase => ∫ q, Ψ q z') :=
    hΨm.stronglyMeasurable.integral_prod_right'
  have hImeas : Measurable (fun z' : Phase => ∫ q, Ψ q z') := hI.measurable
  -- the pointwise bound
  have hpt : ∀ z' : Phase, ‖jb z'.2 ^ 4 • ∫ q, Ψ q z'‖ₑ
      ≤ 4 * ∫⁻ q, K q * H (shearPt τ q z') := by
    intro z'
    have hq : Measurable (fun q : Pos × Pos => ‖Ψ q z'‖ₑ) :=
      (hΨm.comp (measurable_const.prodMk measurable_id)).eNorm
    have hTq := measurable_shearPt_q τ z'
    have hKH : Measurable (fun q : Pos × Pos => K q * H (shearPt τ q z')) :=
      hKm.mul (hHm.comp hTq)
    calc ‖jb z'.2 ^ 4 • ∫ q, Ψ q z'‖ₑ
        = ENNReal.ofReal (jb z'.2 ^ 4) * ‖∫ q, Ψ q z'‖ₑ := by
          rw [smul_eq_mul, enorm_mul, Real.enorm_of_nonneg (by positivity)]
      _ ≤ ENNReal.ofReal (jb z'.2 ^ 4) * ∫⁻ q, ‖Ψ q z'‖ₑ :=
          mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) (by positivity)
      _ = ∫⁻ q, ENNReal.ofReal (jb z'.2 ^ 4) * ‖Ψ q z'‖ₑ := (lintegral_const_mul _ hq).symm
      _ ≤ ∫⁻ q, 4 * (K q * H (shearPt τ q z')) := by
          refine lintegral_mono fun q => ?_
          have hH' : H (shearPt τ q z') = ENNReal.ofReal (jb (z'.2 - q.2) ^ 4) * ‖g (shearPt τ q z')‖ₑ := by
            show ‖jb (shearPt τ q z').2 ^ 4 • g (shearPt τ q z')‖ₑ = _
            rw [eNorm_smul, Real.eNorm_of_nonneg (by positivity)]
            rfl
          have hKq : K q = ENNReal.ofReal (k q * jb q.2 ^ 4) := rfl
          rw [hH', hKq]
          calc ENNReal.ofReal (jb z'.2 ^ 4) * ‖Ψ q z'‖ₑ
              ≤ ENNReal.ofReal (jb z'.2 ^ 4) * (ENNReal.ofReal (k q) * ‖g (shearPt τ q z')‖ₑ) :=
                mul_le_mul_of_nonneg_left (hΨb q z') (by positivity)
            _ ≤ 4 * (ENNReal.ofReal (k q * jb q.2 ^ 4) *
                  (ENNReal.ofReal (jb (z'.2 - q.2) ^ 4) * ‖g (shearPt τ q z')‖ₑ)) :=
                enn_shear_pw (hk0 q) (by positivity) (jb_shear_bound z'.2 q.2)
                  (‖g (shearPt τ q z')‖ₑ)
      _ = 4 * ∫⁻ q, K q * H (shearPt τ q z') := by
          rw [lintegral_const_mul _ hKH]
  have hpt1 : ∀ z' : Phase, ‖∫ q, Ψ q z'‖ₑ ≤ ∫⁻ q, K q * ‖g (shearPt τ q z')‖ₑ := by
    intro z'
    calc ‖∫ q, Ψ q z'‖ₑ ≤ ∫⁻ q, ‖Ψ q z'‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ q, ENNReal.ofReal (k q) * ‖g (shearPt τ q z')‖ₑ := lintegral_mono fun q => hΨb q z'
      _ ≤ ∫⁻ q, K q * ‖g (shearPt τ q z')‖ₑ := by
          refine lintegral_mono fun q => ?_
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ jb q.2 ^ 4 := one_le_pow₀ (jb_one_le q.2)
          exact le_mul_of_one_le_right (hk0 q) h1
  have hL1 : ∫⁻ z' in G.domain, ‖∫ q, Ψ q z'‖ₑ ≤ (∫⁻ q, K q) * ∫⁻ z' in G.domain, ‖g z'‖ₑ := by
    have hc := shear_lintegral_core G τ (p := 1) le_rfl hKm hH1m hH1per
    simp only [ENNReal.rpow_one] at hc
    calc ∫⁻ z' in G.domain, ‖∫ q, Ψ q z'‖ₑ
        ≤ ∫⁻ z' in G.domain, ∫⁻ q, K q * ‖g (shearPt τ q z')‖ₑ := lintegral_mono fun z' => hpt1 z'
      _ ≤ (∫⁻ q, K q) * ∫⁻ z' in G.domain, ‖g z'‖ₑ := hc
  have hLp : ∫⁻ z' in G.domain, ‖jb z'.2 ^ 4 • ∫ q, Ψ q z'‖ₑ ^ (256:ℝ)
      ≤ 4 ^ (256:ℝ) * ((∫⁻ q, K q) ^ (256:ℝ) * ∫⁻ z' in G.domain, H z' ^ (256:ℝ)) := by
    have hc := shear_lintegral_core G τ (p := 256) (by norm_num) hKm hHm hHper
    calc ∫⁻ z' in G.domain, ‖jb z'.2 ^ 4 • ∫ q, Ψ q z'‖ₑ ^ (256:ℝ)
        ≤ ∫⁻ z' in G.domain, (4 * ∫⁻ q, K q * H (shearPt τ q z')) ^ (256:ℝ) :=
          lintegral_mono fun z' => ENNReal.rpow_le_rpow (hpt z') (by norm_num)
      _ = ∫⁻ z' in G.domain, 4 ^ (256:ℝ) * (∫⁻ q, K q * H (shearPt τ q z')) ^ (256:ℝ) := by
          refine lintegral_congr fun z' => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = 4 ^ (256:ℝ) * ∫⁻ z' in G.domain, (∫⁻ q, K q * H (shearPt τ q z')) ^ (256:ℝ) :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num))
      _ ≤ 4 ^ (256:ℝ) * ((∫⁻ q, K q) ^ (256:ℝ) * ∫⁻ z' in G.domain, H z' ^ (256:ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
  -- the two `eLpNorm` estimates
  have hAEΨ : AEStronglyMeasurable (fun z' : Phase => jb z'.2 ^ 4 • ∫ q, Ψ q z')
      (volume.restrict G.domain) :=
    (hjb4'.smul hImeas).aestronglyMeasurable
  have hAEg : AEStronglyMeasurable (fun z : Phase => jb z.2 ^ 4 • g z)
      (volume.restrict G.domain) :=
    ((hjb4'.smul hg).aestronglyMeasurable)
  have hL1' : eLpNorm (fun z' => ∫ q, Ψ q z') 1 (volume.restrict G.domain)
      ≤ 4 * ENNReal.ofReal M * eLpNorm g 1 (volume.restrict G.domain) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hImeas.aestronglyMeasurable (μ := volume.restrict G.domain)),
      eLpNorm_one_eq_lintegral_eNorm (hg.aestronglyMeasurable (μ := volume.restrict G.domain))]
    rw [hKint] at hL1
    have e : (4:ℝ≥0∞) * ENNReal.ofReal M * ∫⁻ z' in G.domain, ‖g z'‖ₑ
        = 4 * (ENNReal.ofReal M * ∫⁻ z' in G.domain, ‖g z'‖ₑ) := by ring
    rw [e]
    exact le_trans hL1 (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hLp' : eLpNorm (fun z' => jb z'.2 ^ 4 • ∫ q, Ψ q z') 256 (volume.restrict G.domain)
      ≤ 4 * ENNReal.ofReal M * eLpNorm (fun z => jb z.2 ^ 4 • g z) 256 (volume.restrict G.domain) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (256:ℝ≥0∞) ≠ 0)
        (by norm_num : (256:ℝ≥0∞) ≠ ⊤) hAEΨ,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (256:ℝ≥0∞) ≠ 0)
        (by norm_num : (256:ℝ≥0∞) ≠ ⊤) hAEg]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ z' in G.domain, ‖jb z'.2 ^ 4 • ∫ q, Ψ q z'‖ₑ ^ (256:ℝ)) ^ (1 / (256:ℝ))
        ≤ (4 ^ (256:ℝ) * ((∫⁻ q, K q) ^ (256:ℝ) * ∫⁻ z' in G.domain, H z' ^ (256:ℝ)))
            ^ (1 / (256:ℝ)) := ENNReal.rpow_le_rpow hLp (by norm_num)
      _ = 4 * ((∫⁻ q, K q) * (∫⁻ z' in G.domain, H z' ^ (256:ℝ)) ^ (1 / (256:ℝ))) :=
          enn_rpow256_mul _ _ _
      _ = 4 * ENNReal.ofReal M * (∫⁻ z' in G.domain, H z' ^ (256:ℝ)) ^ (1 / (256:ℝ)) := by
          rw [hKint]; ring
  unfold normB
  rw [mul_add]
  exact add_le_add hL1' hLp'

/-- **Kernel lemma (G4, scalar form).** `‖T_κ h‖_{B} ≤ 4 (∫ |κ| ⟨b⟩⁴) ‖h‖_{B}`. -/
theorem shearOp_normB_le (G : Geometry) (τ : ℝ) {κ : Pos × Pos → ℝ} (hκ : Measurable κ)
    (hκi : Integrable (fun q => |κ q| * jb q.2 ^ 4))
    {h : Phase → ℝ} (hh : Measurable h) (hper : ∀ y ∈ G.periods, ∀ z : Phase, h (z.1 + y, z.2) = h z) :
    normB G (shearOp τ κ h) ≤ 4 * ENNReal.ofReal (∫ q, |κ q| * jb q.2 ^ 4) * normB G h := by
  have hk : Measurable (fun q : Pos × Pos => |κ q|) := continuous_abs.measurable.comp hκ
  have hΨm : Measurable (fun x : Phase × (Pos × Pos) => κ x.2 * h (shearPt τ x.2 x.1)) :=
    (hκ.comp measurable_snd).mul (hh.comp (measurable_shearPt_pair τ))
  exact shear_normB_generic G τ hk (fun q => abs_nonneg _) hκi
    (Ψ := fun q z => κ q * h (shearPt τ q z)) hΨm hh hper
    (fun q z => by
      beta_reduce
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs])

/-- **Kernel lemma (G4, vector form).** `‖T^D_κ g‖_{B} ≤ 4 (∫ ‖κ‖ ⟨b⟩⁴) ‖g‖_{B}`. -/
theorem shearOpD_normB_le (G : Geometry) (τ : ℝ) {κ : Pos × Pos → Pos} (hκ : Measurable κ)
    (hκi : Integrable (fun q => ‖κ q‖ * jb q.2 ^ 4))
    {g : Phase → Pos} (hg : Measurable g)
    (hper : ∀ y ∈ G.periods, ∀ z : Phase, g (z.1 + y, z.2) = g z) :
    normB G (shearOpD τ κ g) ≤ 4 * ENNReal.ofReal (∫ q, ‖κ q‖ * jb q.2 ^ 4) * normB G g := by
  have hk : Measurable (fun q : Pos × Pos => ‖κ q‖) := hκ.norm
  have hΨm : Measurable (fun x : Phase × (Pos × Pos) =>
      inner ℝ (κ x.2) (g (shearPt τ x.2 x.1))) :=
    Continuous.measurable2 continuous_inner (hκ.comp measurable_snd)
      (hg.comp (measurable_shearPt_pair τ))
  exact shear_normB_generic G τ hk (fun q => norm_nonneg _) hκi
    (Ψ := fun q z => inner ℝ (κ q) (g (shearPt τ q z))) hΨm hg hper
    (fun q z => by
      beta_reduce
      calc ‖inner ℝ (κ q) (g (shearPt τ q z))‖ₑ
          = ENNReal.ofReal |inner ℝ (κ q) (g (shearPt τ q z))| := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (‖κ q‖ * ‖g (shearPt τ q z)‖) :=
            ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans_eq' rfl)
        _ = ENNReal.ofReal ‖κ q‖ * ‖g (shearPt τ q z)‖ₑ := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (g (shearPt τ q z))])

end VPFPChaos
