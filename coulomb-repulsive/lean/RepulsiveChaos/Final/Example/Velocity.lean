module

public import RepulsiveChaos.Final.Example.DatumJets
public import RepulsiveChaos.Final.Example.Parametric

/-!
# Velocity integrals and decay of the transported density (V1, V2)
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- Lower order: `MS f φ m` implies `MS f φ k` for `k ≤ m`. -/
theorem ms_le {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {k m : ℕ} (hk : k ≤ m)
    (hM : MS f φ m) : MS f φ k := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by exact_mod_cast hk), fun j hj x =>
    (hC t ht).1.2 j (hj.trans hk) x⟩, fun s hs => ⟨(((hC t ht).2 s hs).1).of_le (by exact_mod_cast hk),
    fun j hj1 hj2 z => ((hC t ht).2 s hs).2 j hj1 (hj2.trans hk) z⟩⟩⟩

/-- (V1) `f_t ∈ C^m` with weighted bounds on `D^j f_t`, `j ≤ m ≤ 4`, uniformly for `t ∈ [-1,2]`, given
`MS f φ m` (`m ≥ 1`).  Route: `f t = f₀ ∘ φ_{0,t}` (B2); `norm_iteratedFDeriv_comp_le` at the point `z`
with `g = exampleDensity` (pointwise constant `|C₀| e^{-c₀‖φ z‖}` from D3) and `D = max 1 C` from `MS`;
the tail `‖z‖ ≤ A(‖φ z‖ + 1)` (B4) gives `e^{-c₀‖φ z‖} ≤ e^{c₀} e^{-(c₀/A)‖z‖}`. -/
theorem ex_density_decay {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (hM : MS f φ m) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ I2, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨A, hA1, hA⟩ := ex_tail hS (ms_le hm1 hM)
  obtain ⟨C0, c0, hc0, hD3⟩ := exampleDensity_derivs.2
  have hsm : ContDiff ℝ m exampleDensity :=
    exampleDensity_derivs.1.of_le (by exact_mod_cast le_top)
  have h0 : (0 : ℝ) ∈ I2 := by norm_num [I2]
  obtain ⟨Cm, hCm⟩ := hM
  set D : ℝ := max 1 Cm with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDC : Cm ≤ D := le_max_right _ _
  have hApos : 0 < A := by linarith
  have hft : ∀ t, f t = exampleDensity ∘ φ 0 t := fun t => funext fun z => ex_f_eq hS t z
  refine ⟨m.factorial * (|C0| * Real.exp c0) * D ^ m, c0 / A, div_pos hc0 hApos,
    fun t ht => ⟨?_, fun j hj z => ?_⟩⟩
  · rw [hft t]
    exact hsm.comp ((hCm t ht).2 0 h0).1
  · have hφ := ((hCm t ht).2 0 h0)
    have hj4 : j ≤ 4 := hj.trans hm4
    have hcomp : ContDiff ℝ m (φ 0 t) := hφ.1
    have hC : ∀ i : ℕ, i ≤ j → ‖iteratedFDeriv ℝ i exampleDensity (φ 0 t z)‖ ≤
        |C0| * expW c0 (φ 0 t z) := by
      intro i hi
      have hi' : i ≤ 4 := hi.trans hj4
      refine (hD3 i hi' (φ 0 t z)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.exp_pos _).le
    have hDb : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (φ 0 t) z‖ ≤ D ^ i := by
      intro i hi1 hi
      have hi' : i ≤ m := hi.trans hj
      exact (hφ.2 i hi1 hi' z).trans (hDC.trans (le_self_pow₀ hD1 (by omega)))
    have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := exampleDensity) (f := φ 0 t)
      hsm hcomp (by exact_mod_cast hj) z hC hDb
    have hexp : expW c0 (φ 0 t z) ≤ Real.exp c0 * expW (c0 / A) z := by
      unfold expW
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h4 : c0 / A * ‖z‖ = c0 * (‖z‖ / A) := by ring
      have h5 : ‖z‖ / A ≤ ‖φ 0 t z‖ + 1 := by
        rw [div_le_iff₀ hApos]
        linarith [hA t ht z]
      have h6 := mul_le_mul_of_nonneg_left h5 hc0.le
      nlinarith
    have h1 : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
    have hW : ∀ (c : ℝ) (y : Phase), 0 ≤ expW c y := fun c y => (Real.exp_pos _).le
    have h2 : D ^ j ≤ D ^ m := pow_le_pow_right₀ hD1 hj
    rw [hft t]
    calc ‖iteratedFDeriv ℝ j (exampleDensity ∘ φ 0 t) z‖
        ≤ (j.factorial : ℝ) * (|C0| * expW c0 (φ 0 t z)) * D ^ j := key
      _ ≤ (m.factorial : ℝ) * (|C0| * (Real.exp c0 * expW (c0 / A) z)) * D ^ m := by
          have hX : 0 ≤ |C0| * expW c0 (φ 0 t z) := mul_nonneg (abs_nonneg _) (hW _ _)
          have hXY : |C0| * expW c0 (φ 0 t z) ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          have hY : 0 ≤ (m.factorial : ℝ) * (|C0| * (Real.exp c0 * expW (c0 / A) z)) :=
            mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (hW _ _)))
          exact mul_le_mul (mul_le_mul h1 hXY hX (Nat.cast_nonneg _)) h2
            (pow_nonneg (by linarith) _) hY
      _ = m.factorial * (|C0| * Real.exp c0) * D ^ m * expW (c0 / A) z := by ring

theorem exp_norm_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Pos => Real.exp (-a * ‖v‖)) := by
  have hpoly : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4:ℝ))) := by
    refine integrable_one_add_norm ?_
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine (hpoly.const_mul ((1 + 8 / a) ^ 4)).mono'
    (by fun_prop : Continuous fun v : Pos => Real.exp (-a * ‖v‖)).aestronglyMeasurable ?_
  refine ae_of_all _ fun v => ?_
  have ha' : a ≠ 0 := ha.ne'
  set t := ‖v‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg v
  have p1 : 0 ≤ a * t / 8 := by positivity
  have p2 : 0 ≤ 8 / a := by positivity
  have e2 : 8 / a * (a * t / 8) = t := by field_simp
  have e : (1 + 8 / a) * (1 + a * t / 8) = 1 + a * t / 8 + 8 / a + t := by
    rw [add_mul, one_mul, mul_add, mul_one, e2]; ring
  have h1 : 1 + t ≤ (1 + 8 / a) * (1 + a * t / 8) := by linarith
  have h2 : 1 + a * t / 8 ≤ Real.exp (a * t / 8) := by linarith [Real.add_one_le_exp (a * t / 8)]
  have h3a : (1 + t) ^ 4 ≤ ((1 + 8 / a) * (1 + a * t / 8)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3b : (1 + a * t / 8) ^ 4 ≤ (Real.exp (a * t / 8)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h2 4
  have h3c : (Real.exp (a * t / 8)) ^ 4 = Real.exp (a * t / 2) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h3 : (1 + t) ^ 4 ≤ (1 + 8 / a) ^ 4 * Real.exp (a * t / 2) := by
    calc (1 + t) ^ 4 ≤ ((1 + 8 / a) * (1 + a * t / 8)) ^ 4 := h3a
      _ = (1 + 8 / a) ^ 4 * (1 + a * t / 8) ^ 4 := mul_pow _ _ _
      _ ≤ (1 + 8 / a) ^ 4 * Real.exp (a * t / 2) :=
          mul_le_mul_of_nonneg_left (h3b.trans_eq h3c) (by positivity)
  have h4 : Real.exp (-a * t) * Real.exp (a * t / 2) = Real.exp (-(a * t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.exp (-(a * t / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg ha.le ht0])
  have hr : (1 + t) ^ (-(4:ℝ)) = ((1 + t) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Real.exp (-a * t) * (1 + t) ^ 4 ≤ Real.exp (-a * t) * ((1 + 8 / a) ^ 4 * Real.exp (a * t / 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = (1 + 8 / a) ^ 4 * (Real.exp (-a * t) * Real.exp (a * t / 2)) := by ring
    _ = (1 + 8 / a) ^ 4 * Real.exp (-(a * t / 2)) := by rw [h4]
    _ ≤ (1 + 8 / a) ^ 4 * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (1 + 8 / a) ^ 4 := mul_one _

/-- Helper: `expW` as `exp(-c‖·‖)`. -/
theorem expW_nonneg {V : Type} [NormedAddCommGroup V] (c : ℝ) (z : V) : 0 ≤ expW c z := by
  unfold expW
  exact (Real.exp_pos _).le

/-- Helper: `e^{-c‖·‖}` is integrable on `Pos` (majorant `(1+8/c)^4 (1+‖v‖)^{-4}`). -/
theorem expW_integrable {c : ℝ} (hc : 0 < c) : Integrable (fun v : Pos => expW c v) := by
  unfold expW
  exact exp_norm_integrable hc

/-- Helper: `e^{-c‖(x,v)‖} ≤ e^{-c‖v‖}`. -/
theorem expW_prod_le {c : ℝ} (hc : 0 < c) (x v : Pos) : expW c ((x, v) : Phase) ≤ expW c v := by
  simp only [expW]
  apply Real.exp_le_exp.2
  have h : ‖v‖ ≤ ‖((x, v) : Phase)‖ := norm_snd_le ((x, v) : Pos × Pos)
  linarith [mul_le_mul_of_nonneg_left h hc.le]

/-- Helper: sections `v ↦ e^{-c‖(x,v)‖}` are integrable. -/
theorem expW_section_integrable {c : ℝ} (hc : 0 < c) (x : Pos) :
    Integrable (fun v : Pos => expW c ((x, v) : Phase)) := by
  refine (expW_integrable hc).mono' ?_ (ae_of_all _ fun v => ?_)
  · have hcont : Continuous fun v : Pos => expW c ((x, v) : Phase) := by
      simp only [expW]
      fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (expW_nonneg c _)]
    exact expW_prod_le hc x v

/-- Helper: `e^{-c‖z‖}` on `Pos × Pos` is integrable for the product measure. -/
theorem expW_integrable_prod {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Pos × Pos => expW c z) (volume.prod volume) := by
  have hprod : Integrable (fun z : Pos × Pos => Real.exp (-(c / 2) * ‖z.1‖) * Real.exp (-(c / 2) * ‖z.2‖))
      (volume.prod volume) :=
    (exp_norm_integrable (half_pos hc)).mul_prod (exp_norm_integrable (half_pos hc))
  refine hprod.mono' ?_ (ae_of_all _ fun z => ?_)
  · have hcont : Continuous fun z : Pos × Pos => expW c z := by
      simp only [expW]
      fun_prop
    exact hcont.aestronglyMeasurable
  · show ‖expW c z‖ ≤ Real.exp (-(c / 2) * ‖z.1‖) * Real.exp (-(c / 2) * ‖z.2‖)
    rw [Real.norm_of_nonneg (expW_nonneg c z), ← Real.exp_add]
    simp only [expW]
    apply Real.exp_le_exp.2
    have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    linarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le]

/-- Helper: partial derivative in the first variable equals the full derivative precomposed with
`inl`. -/
theorem partial_eq {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j ≤ n)
    (v p : Pos) :
    iteratedFDeriv ℝ j (fun q => F (q, v)) p =
      (iteratedFDeriv ℝ j F (p, v)).compContinuousLinearMap
        (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)) := by
  have hcomp : (fun q : Pos => F (q, v)) =
      (fun z : Phase => F ((0, v) + z)) ∘ (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase) := by
    funext q
    simp
  have hF' : ContDiff ℝ n (fun z : Phase => F ((0, v) + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' p (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left]
  have hpt : (0, v) + (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase) p = ((p, v) : Phase) := by
    simp
  rw [hpt]

/-- Helper: the partial derivative is bounded by the full one. -/
theorem partial_norm_le {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) {j : ℕ} (hj : j ≤ n)
    (v p : Pos) :
    ‖iteratedFDeriv ℝ j (fun q => F (q, v)) p‖ ≤ ‖iteratedFDeriv ℝ j F (p, v)‖ := by
  rw [partial_eq hF hj v p]
  have hinl : ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖(ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hinl
  calc _ ≤ ‖iteratedFDeriv ℝ j F (p, v)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

/-- (V2) Velocity integrals: `F ∈ C^m` with `‖D^j F(z)‖ ≤ C e^{-c‖z‖}` (`j ≤ m`) gives `ρ = ∫ F(·,v) dv ∈ C^m`
with `‖D^j ρ‖_∞ ≤ |C| R₀`, `D^j ρ ∈ L¹`, `‖D^j ρ‖_{L¹} ≤ |C| R₀`, where `R₀ = R₀(m,c)` only.  Route: V0 on `U = univ`,
`P = Pos`, `F(x,v)`; `‖D^j_x F(x,v)‖ ≤ ‖D^j F(x,v)‖ ≤ |C| e^{-c‖v‖}` (composition with `inl`, norm `≤ 1`) as `g(v)`;
`R₀ = ∫∫ e^{-c max(‖x‖,‖v‖)} dx dv < ∞` (polar coordinates / `integral_exp_neg_...`, or `e^{-c max} ≤ e^{-c(‖x‖+‖v‖)/2}`). -/
theorem ex_velocity_integral (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ (C : ℝ) (F : Phase → ℝ), ContDiff ℝ m F →
      (∀ j ≤ m, ∀ z, ‖iteratedFDeriv ℝ j F z‖ ≤ C * expW c z) →
      ContDiff ℝ m (fun x : Pos => ∫ v : Pos, F (x, v)) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖ ≤ |C| * R₀) ∧
      (∀ j ≤ m, Integrable (fun x : Pos => iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x)) ∧
      (∀ j ≤ m, ∫ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖ ≤ |C| * R₀) := by
  have hRs : 0 ≤ ∫ v : Pos, expW c v := integral_nonneg fun v => expW_nonneg c v
  have hLnn : 0 ≤ ∫ x : Pos, ∫ v : Pos, expW c ((x, v) : Phase) :=
    integral_nonneg fun x => integral_nonneg fun v => expW_nonneg c _
  refine ⟨(∫ v : Pos, expW c v) + ∫ x : Pos, ∫ v : Pos, expW c ((x, v) : Phase),
    add_nonneg hRs hLnn, ?_⟩
  intro C F hF hFb
  have hLint : Integrable (fun x : Pos => ∫ v : Pos, expW c ((x, v) : Phase)) :=
    (expW_integrable_prod hc).integral_prod_left
  have hpt : ∀ j ≤ m, ∀ x v : Pos,
      ‖iteratedFDeriv ℝ j (fun q => F (q, v)) x‖ ≤ |C| * expW c ((x, v) : Phase) := by
    intro j hj x v
    refine (partial_norm_le hF hj v x).trans ?_
    exact (hFb j hj ((x, v) : Phase)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (expW_nonneg c _))
  have hae : ∀ᵐ v : Pos ∂(volume : Measure Pos),
      ContDiffOn ℝ m (fun p => (fun p v => F (p, v)) p v) Set.univ :=
    ae_of_all _ fun v => (hF.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hmeas : ∀ j ≤ m, ∀ p ∈ (Set.univ : Set Pos), AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q => (fun p v => F (p, v)) q v) p) volume := by
    intro j hj p _
    have hcontv : Continuous fun v : Pos => iteratedFDeriv ℝ j F (p, v) :=
      (hF.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp (continuous_const.prodMk continuous_id)
    have hL : Continuous fun v : Pos => (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase))) (iteratedFDeriv ℝ j F (p, v)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => (ContinuousLinearMap.inl ℝ Pos Pos : Pos →L[ℝ] Phase))).continuous.comp hcontv
    refine Continuous.aestronglyMeasurable ?_
    refine hL.congr fun v => ?_
    exact (partial_eq hF hj v p).symm
  have hbd : ∀ j ≤ m, ∃ g : Pos → ℝ, Integrable g volume ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ (Set.univ : Set Pos),
        ‖iteratedFDeriv ℝ j (fun q => (fun p v => F (p, v)) q v) p‖ ≤ g v := by
    intro j hj
    refine ⟨fun v => |C| * expW c v, (expW_integrable hc).const_mul _,
      ae_of_all _ fun v p _ => ?_⟩
    exact (hpt j hj p v).trans (mul_le_mul_of_nonneg_left (expW_prod_le hc p v) (abs_nonneg C))
  obtain ⟨hρC, hρD⟩ := contDiffOn_integral_of_dom isOpen_univ hae hmeas hbd
  have hρC' : ContDiff ℝ m (fun x : Pos => ∫ v : Pos, F (x, v)) := contDiffOn_univ.1 hρC
  have hDρ : ∀ j ≤ m, ∀ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖ ≤
      |C| * ∫ v : Pos, expW c ((x, v) : Phase) := by
    intro j hj x
    rw [hρD j hj x (Set.mem_univ x)]
    calc ‖∫ v : Pos, iteratedFDeriv ℝ j (fun q => F (q, v)) x‖
        ≤ ∫ v : Pos, ‖iteratedFDeriv ℝ j (fun q => F (q, v)) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos, |C| * expW c ((x, v) : Phase) :=
          integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg _)
            ((expW_section_integrable hc x).const_mul _) (ae_of_all _ fun v => hpt j hj x v)
      _ = |C| * ∫ v : Pos, expW c ((x, v) : Phase) := integral_const_mul _ _
  refine ⟨hρC', fun j hj x => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · refine (hDρ j hj x).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    have hLx : ∫ v : Pos, expW c ((x, v) : Phase) ≤ ∫ v : Pos, expW c v :=
      integral_mono_of_nonneg (ae_of_all _ fun v => expW_nonneg c _) (expW_integrable hc)
        (ae_of_all _ fun v => expW_prod_le hc x v)
    linarith [hLnn]
  · have hcont : Continuous (fun x : Pos => iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x) :=
      hρC'.continuous_iteratedFDeriv (by exact_mod_cast hj)
    exact Integrable.mono' (hLint.const_mul |C|) hcont.aestronglyMeasurable
      (ae_of_all _ fun x => hDρ j hj x)
  · calc ∫ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => ∫ v : Pos, F (x, v)) x‖
        ≤ ∫ x : Pos, |C| * ∫ v : Pos, expW c ((x, v) : Phase) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hLint.const_mul _)
            (ae_of_all _ fun x => hDρ j hj x)
      _ = |C| * ∫ x : Pos, ∫ v : Pos, expW c ((x, v) : Phase) := integral_const_mul _ _
      _ ≤ |C| * ((∫ v : Pos, expW c v) + ∫ x : Pos, ∫ v : Pos, expW c ((x, v) : Phase)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)

end RepulsiveChaos.ExampleSplit
