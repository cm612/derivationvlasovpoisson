module
public import ThermalChaos.Stop.Smooth.Gaussian
public import Mathlib.Probability.Independence.Basic
public import ThermalChaos.Stop.Transfer.Maxwell
public import Mathlib.Probability.Independence.Integration

/-! Gate E2b, block A, ST-5.  Gaussian absolute moments of linear velocity functionals:
`gauss_abs` (a) and the two-body integral `two_body` (c). -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

theorem abs_le_exp_add_exp_neg (y : ℝ) : |y| ≤ Real.exp y + Real.exp (-y) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
  · rw [abs_of_nonpos h]
    linarith [Real.add_one_le_exp (-y), Real.exp_pos y]

/-- (a) `E |Σ⟨d_i, V_i⟩| ≤ 2 e^{1/(2β)} D`, `D = (Σ‖d_i‖²)^{1/2}`, for the Maxwellian product law. -/
theorem gauss_abs (β : ℝ) (hβ : 0 < β) {N : ℕ} (d : Fin N → Pos) :
    ∫⁻ V, ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|
      ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2)) := by
  set D := Real.sqrt (∑ i, ‖d i‖ ^ 2) with hDdef
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hsum0 : 0 ≤ ∑ i, ‖d i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : ∑ i, ‖d i‖ ^ 2 = D ^ 2 := (Real.sq_sqrt hsum0).symm
  rcases hD0.eq_or_lt with hD | hD
  · have hsum : ∑ i, ‖d i‖ ^ 2 = 0 := by
      rw [hsq, ← hD]; ring
    have hz : ∀ i, ‖d i‖ = 0 := by
      intro i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖d i‖)).1 hsum i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 h
    have hzero : ∀ V : Fin N → Pos, ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| = 0 := by
      intro V
      have h0 : ∑ i, inner ℝ (d i) (V i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have h1 := abs_real_inner_le_norm (d i) (V i)
        rw [hz i, zero_mul] at h1
        exact abs_nonpos_iff.1 h1
      rw [h0, abs_zero, ENNReal.ofReal_zero]
    simp only [hzero, lintegral_zero]
    exact zero_le
  · have hpt : ∀ V : Fin N → Pos, ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| ≤
        ENNReal.ofReal D * (ENNReal.ofReal (Real.exp ((1 / D) * ∑ i, inner ℝ (d i) (V i)))
          + ENNReal.ofReal (Real.exp ((-(1 / D)) * ∑ i, inner ℝ (d i) (V i)))) := by
      intro V
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hD.le]
      apply ENNReal.ofReal_le_ofReal
      set x := ∑ i, inner ℝ (d i) (V i) with hx
      have h := abs_le_exp_add_exp_neg (x / D)
      have e : x = D * (x / D) := by field_simp
      have habs : |x| = D * |x / D| := by
        conv_lhs => rw [e]
        rw [abs_mul, abs_of_pos hD]
      have e1 : (1 / D) * x = x / D := by ring
      have e2 : (-(1 / D)) * x = -(x / D) := by ring
      rw [habs, e1, e2]
      exact mul_le_mul_of_nonneg_left h hD.le
    have hc1 : Continuous fun V : Fin N → Pos =>
        Real.exp ((1 / D) * ∑ i, inner ℝ (d i) (V i)) := by fun_prop
    have hc2 : Continuous fun V : Fin N → Pos =>
        Real.exp ((-(1 / D)) * ∑ i, inner ℝ (d i) (V i)) := by fun_prop
    have hE : (1 / D) ^ 2 * (∑ i, ‖d i‖ ^ 2) / (2 * β) = 1 / (2 * β) := by
      rw [hsq]; field_simp
    have hE' : (-(1 / D)) ^ 2 * (∑ i, ‖d i‖ ^ 2) / (2 * β) = 1 / (2 * β) := by
      rw [hsq]; field_simp
    have hm1 := ThermalChaos.StopSmoothProofs.gauss_mgf_vel β hβ d (1 / D)
    have hm2 := ThermalChaos.StopSmoothProofs.gauss_mgf_vel β hβ d (-(1 / D))
    rw [hE] at hm1
    rw [hE'] at hm2
    calc ∫⁻ V, ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
        ≤ ∫⁻ V, ENNReal.ofReal D * (ENNReal.ofReal (Real.exp ((1 / D) * ∑ i, inner ℝ (d i) (V i)))
          + ENNReal.ofReal (Real.exp ((-(1 / D)) * ∑ i, inner ℝ (d i) (V i))))
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v))) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal D * (∫⁻ V, ENNReal.ofReal (Real.exp ((1 / D) * ∑ i, inner ℝ (d i) (V i)))
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
          + ∫⁻ V, ENNReal.ofReal (Real.exp ((-(1 / D)) * ∑ i, inner ℝ (d i) (V i)))
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [lintegral_add_left (hc1.measurable.ennreal_ofReal)]
      _ = ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D) := by
          rw [hm1, hm2, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul hD.le]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2)) := le_rfl

theorem maxwell_const_sq (β : ℝ) (hβ : 0 < β) :
    (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ)
      = (β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * (β / Real.pi) ^ (3 / 2 : ℝ) := by
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- Pointwise product of two shifted Maxwellians: the parallelogram law splits the Gaussian into
a relative factor `e^{-β|w|²/4}` and a centre factor `e^{-β|u|²}`. -/
theorem maxwell_mul_shift (β : ℝ) (hβ : 0 < β) (u w : Pos) :
    maxwell β (u + (1 / 2 : ℝ) • w) * maxwell β (u - (1 / 2 : ℝ) • w)
      = (β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)
        * ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
  have hn : ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    ring
  have hpar : ‖u + (1 / 2 : ℝ) • w‖ ^ 2 + ‖u - (1 / 2 : ℝ) • w‖ ^ 2
      = 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hn]
    ring
  have hexp : Real.exp (-β * ‖u + (1 / 2 : ℝ) • w‖ ^ 2 / 2) * Real.exp (-β * ‖u - (1 / 2 : ℝ) • w‖ ^ 2 / 2)
      = Real.exp (-β * ‖w‖ ^ 2 / 4) * Real.exp (-β * ‖u‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (-β / 2) * hpar
  have hc := maxwell_const_sq β hβ
  unfold maxwell
  calc _ = ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ) * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ))
          * (Real.exp (-β * ‖u + (1 / 2 : ℝ) • w‖ ^ 2 / 2) * Real.exp (-β * ‖u - (1 / 2 : ℝ) • w‖ ^ 2 / 2)) := by ring
    _ = ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * (β / Real.pi) ^ (3 / 2 : ℝ))
          * (Real.exp (-β * ‖w‖ ^ 2 / 4) * Real.exp (-β * ‖u‖ ^ 2)) := by rw [hc, hexp]
    _ = _ := by ring

/-- (c) Two-body Maxwellian integral: `∫∫ φ(v-v') ψ(v+v') M(dv) M(dv')` factorises into the
relative Gaussian `e^{-β|w|²/4}` times the centre Gaussian `e^{-β|u|²}` evaluated at `2u`. -/
theorem two_body (β : ℝ) (hβ : 0 < β) (φ ψ : Pos → ENNReal) (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ v, ∫⁻ v', φ (v - v') * ψ (v + v')
        ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
        ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
      = (∫⁻ w, φ w * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u, ψ ((2 : ℝ) • u) * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
  have hFm : Measurable fun x : Pos => ENNReal.ofReal (maxwell β x) :=
    (ThermalChaos.StopSmoothProofs.maxwell_continuous β).measurable.ennreal_ofReal
  have hK : Measurable fun p : Pos × Pos => φ (p.1 - p.2) * ψ (p.1 + p.2) :=
    (hφ.comp (measurable_fst.sub measurable_snd)).mul (hψ.comp (measurable_fst.add measurable_snd))
  have wd : ∀ g : Pos → ENNReal, Measurable g →
      ∫⁻ x, g x ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
        = ∫⁻ x, ENNReal.ofReal (maxwell β x) * g x :=
    fun g hg => lintegral_withDensity_eq_lintegral_mul volume hFm hg
  have hG : ∀ v : Pos, Measurable fun v' : Pos => φ (v - v') * ψ (v + v') :=
    fun v => hK.comp (measurable_const.prodMk measurable_id)
  have h1 : ∀ v : Pos, ∫⁻ v', φ (v - v') * ψ (v + v')
      ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
        = ∫⁻ v', ENNReal.ofReal (maxwell β v') * (φ (v - v') * ψ (v + v')) :=
    fun v => wd _ (hG v)
  have hJ : Measurable fun p : Pos × Pos =>
      ENNReal.ofReal (maxwell β p.2) * (φ (p.1 - p.2) * ψ (p.1 + p.2)) :=
    ((hFm.comp measurable_snd)).mul hK
  have hH : Measurable fun v : Pos => ∫⁻ v', ENNReal.ofReal (maxwell β v') * (φ (v - v') * ψ (v + v')) :=
    hJ.lintegral_prod_right'
  have h2 : ∫⁻ v, ∫⁻ v', φ (v - v') * ψ (v + v')
        ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
        ∂(volume.withDensity fun x : Pos => ENNReal.ofReal (maxwell β x))
      = ∫⁻ v, ∫⁻ v', ENNReal.ofReal (maxwell β v) * (ENNReal.ofReal (maxwell β v')
          * (φ (v - v') * ψ (v + v'))) := by
    simp only [h1]
    rw [wd _ hH]
    apply lintegral_congr
    intro v
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm3 : Measurable fun p : Pos × Pos =>
      ENNReal.ofReal (maxwell β p.1) * (ENNReal.ofReal (maxwell β p.2) * (φ (p.1 - p.2) * ψ (p.1 + p.2))) :=
    (hFm.comp measurable_fst).mul ((hFm.comp measurable_snd).mul hK)
  rw [h2, lintegral_lintegral_swap hm3.aemeasurable]
  have h4 : ∀ v' : Pos,
      ∫⁻ v, ENNReal.ofReal (maxwell β v) * (ENNReal.ofReal (maxwell β v') * (φ (v - v') * ψ (v + v')))
        = ∫⁻ w, ENNReal.ofReal (maxwell β (w + v')) * (ENNReal.ofReal (maxwell β v')
            * (φ w * ψ (w + v' + v'))) := by
    intro v'
    rw [← lintegral_add_right_eq_self
      (fun v => ENNReal.ofReal (maxwell β v) * (ENNReal.ofReal (maxwell β v') * (φ (v - v') * ψ (v + v')))) v']
    simp only [add_sub_cancel_right]
  simp_rw [h4]
  have hm5 : Measurable fun p : Pos × Pos =>
      ENNReal.ofReal (maxwell β (p.2 + p.1)) * (ENNReal.ofReal (maxwell β p.1)
        * (φ p.2 * ψ (p.2 + p.1 + p.1))) :=
    (hFm.comp (measurable_snd.add measurable_fst)).mul
      ((hFm.comp measurable_fst).mul
        ((hφ.comp measurable_snd).mul (hψ.comp ((measurable_snd.add measurable_fst).add measurable_fst))))
  rw [lintegral_lintegral_swap hm5.aemeasurable]
  have h6 : ∀ w : Pos, ∫⁻ v', ENNReal.ofReal (maxwell β (w + v')) * (ENNReal.ofReal (maxwell β v')
        * (φ w * ψ (w + v' + v')))
      = φ w * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        * ∫⁻ u, ψ ((2 : ℝ) • u) * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
    intro w
    have hB : Measurable fun u : Pos => ψ ((2 : ℝ) • u)
        * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
      have hc : Continuous fun u : Pos => (β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2) := by
        fun_prop
      exact (hψ.comp (measurable_const_smul (2 : ℝ))).mul hc.measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hB]
    rw [← lintegral_add_right_eq_self
      (fun v' => ENNReal.ofReal (maxwell β (w + v')) * (ENNReal.ofReal (maxwell β v')
        * (φ w * ψ (w + v' + v')))) ((-(1 / 2 : ℝ)) • w)]
    apply lintegral_congr
    intro u
    beta_reduce
    have e3 : w + (u + (-(1 / 2 : ℝ)) • w) + (u + (-(1 / 2 : ℝ)) • w) = (2 : ℝ) • u := by module
    have e1 : w + (u + (-(1 / 2 : ℝ)) • w) = u + (1 / 2 : ℝ) • w := by module
    have e2 : u + (-(1 / 2 : ℝ)) • w = u - (1 / 2 : ℝ) • w := by module
    rw [e3, e1, e2]
    have hFF : ENNReal.ofReal (maxwell β (u + (1 / 2 : ℝ) • w)) * ENNReal.ofReal (maxwell β (u - (1 / 2 : ℝ) • w))
        = ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
          * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
      rw [← ENNReal.ofReal_mul (ThermalChaos.StopSmoothProofs.maxwell_nonneg β hβ.le _),
        maxwell_mul_shift β hβ u w, ENNReal.ofReal_mul (by positivity)]
    calc _ = φ w * ψ ((2 : ℝ) • u) * (ENNReal.ofReal (maxwell β (u + (1 / 2 : ℝ) • w))
            * ENNReal.ofReal (maxwell β (u - (1 / 2 : ℝ) • w))) := by ring
      _ = _ := by rw [hFF]; ring
  have hA : Measurable fun w : Pos => φ w
      * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    have hc : Continuous fun w : Pos => (β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4) := by
      fun_prop
    exact hφ.mul hc.measurable.ennreal_ofReal
  simp_rw [h6]
  exact lintegral_mul_const _ hA

/-- Total mass of the Maxwellian velocity law. -/
theorem maxwell_mass_one (β : ℝ) (hβ : 0 < β) :
    ∫⁻ _v, (1 : ENNReal) ∂(volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) = 1 := by
  have h := ThermalChaos.StopSmoothProofs.gauss_single_mgf β hβ 0 0
  simpa using h

/-- Two-coordinate marginal of a product measure with probability factors. -/
theorem pi_pair_lintegral {N : ℕ} {α : Type*} [MeasurableSpace α] (μ : Fin N → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i j : Fin N) (hij : i ≠ j)
    (f : α × α → ENNReal) (hf : Measurable f) :
    ∫⁻ V, f (V i, V j) ∂(Measure.pi μ) = ∫⁻ p, f p ∂((μ i).prod (μ j)) := by
  have hind : ProbabilityTheory.IndepFun (fun V : Fin N → α => V i) (fun V : Fin N → α => V j) (Measure.pi μ) :=
    (ProbabilityTheory.iIndepFun_pi (X := fun _ => (id : α → α)) (μ := μ)
      (fun _ => aemeasurable_id)).indepFun hij
  have hev : ∀ k, (Measure.pi μ).map (fun V : Fin N → α => V k) = μ k := by
    intro k
    rw [show (fun V : Fin N → α => V k) = Function.eval k from rfl, Measure.pi_map_eval μ k]
    simp
  have hmeas : Measurable fun V : Fin N → α => (V i, V j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmap : (Measure.pi μ).map (fun V : Fin N → α => (V i, V j)) = (μ i).prod (μ j) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).1 hind, hev, hev]
  rw [← lintegral_map hf hmeas, hmap]

theorem maxwell_prob (β : ℝ) (hβ : 0 < β) :
    IsProbabilityMeasure (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
  constructor
  have h := maxwell_mass_one β hβ
  simpa using h

/-- Centre factor of `two_body`: `(β/π)^{3/2} e^{-β|u|²}` is the Maxwellian at inverse temperature `2β`,
so it has Lebesgue integral one. -/
theorem centre_mass (β : ℝ) (hβ : 0 < β) :
    ∫⁻ u : Pos, (1 : ENNReal) * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) = 1 := by
  have hpt : ∀ u : Pos, (1 : ENNReal) * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))
      = ENNReal.ofReal (maxwell (2 * β) u) := by
    intro u
    unfold maxwell
    rw [one_mul, mul_div_mul_left β Real.pi two_ne_zero,
      show -(2 * β) * ‖u‖ ^ 2 / 2 = -β * ‖u‖ ^ 2 by ring]
  have hm : Measurable fun u : Pos => ENNReal.ofReal (maxwell (2 * β) u) :=
    (ThermalChaos.StopSmoothProofs.maxwell_continuous (2 * β)).measurable.ennreal_ofReal
  have h := maxwell_mass_one (2 * β) (by linarith)
  rw [lintegral_withDensity_eq_lintegral_mul volume hm measurable_const] at h
  simp only [Pi.mul_apply, mul_one] at h
  rw [lintegral_congr hpt]
  exact h

/-- (d, p = 0, attractive, `S > 1`): the velocity integral of the relative-energy restriction is
bounded by the single maximal pair, and `two_body` with `maxwell_integral` (hypothesis `hmax`) gives
`e^{β(S-1)} ∫ 1 dM^{⊗N} ≤ C S^{1/2}`. -/
theorem vel_attract_zero (β : ℝ) (hβ : 0 < β)
    (hmax : ∃ C : ℝ, 0 < C ∧ ∀ (s : Sign) (S : ℝ), 1 ≤ S → ∀ p : ℕ, p ≤ 1 →
      ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
        ∫⁻ w in {w : Pos | s.val * S - 1 < ‖w‖ ^ 2 / 4},
          ENNReal.ofReal (‖w‖ ^ p * (β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) ≤
      ENNReal.ofReal (C * S ^ (((1 : ℝ) + p) / 2)))
    {N : ℕ} (q : ℝ) (R : Fin N → Fin N → ℝ) (S : ℝ) (hS1 : 1 < S)
    (hSdef : S = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q / R i j else 0)) :
    ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal (Real.exp (β * (S - 1))) *
      ∫⁻ V : Fin N → Pos,
        Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
          (fun _ => (1 : ENNReal)) V
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (C * S ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hmC⟩ := hmax
  refine ⟨C, hC, ?_⟩
  haveI := maxwell_prob β hβ
  have hT1 : 1 < ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    have h := hS1
    rw [hSdef] at h
    exact (lt_max_iff.1 h).resolve_left (lt_irrefl 1)
  haveI : Nonempty (Fin N) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exfalso
      rw [Real.iSup_of_isEmpty] at hT1
      linarith
    · exact ⟨⟨0, h⟩⟩
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite
    (f := fun i : Fin N => ⨆ j : Fin N, (if i < j then q / R i j else 0))
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin N => (if i0 < j then q / R i0 j else 0))
  have hval : (if i0 < j0 then q / R i0 j0 else 0)
      = ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    rw [hj0]
    exact hi0
  have hlt : i0 < j0 := by
    by_contra h
    rw [if_neg h] at hval
    linarith
  rw [if_pos hlt] at hval
  have hSeq : S = q / R i0 j0 := by
    rw [hSdef, max_eq_right hT1.le, hval]
  have hpt : ∀ V : Fin N → Pos,
      Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V ≤
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0) := by
    intro V
    by_cases hV : ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j
    · have hw : V i0 - V j0 ∈ {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} := by
        have h := hV i0 j0 (ne_of_lt hlt)
        show S - 1 < ‖V i0 - V j0‖ ^ 2 / 4
        rw [hSeq]
        linarith
      rw [Set.indicator_of_mem (show V ∈ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (show V ∉ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV)]
      exact zero_le
  have hAm : MeasurableSet {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hφm : Measurable (Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hAm
  have hfm : Measurable fun p : Pos × Pos =>
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (p.1 - p.2) :=
    hφm.comp (measurable_fst.sub measurable_snd)
  have hpair := pi_pair_lintegral
    (fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) i0 j0
    (ne_of_lt hlt)
    (fun p => Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (p.1 - p.2)) hfm
  dsimp only at hpair
  have hTB := two_body β hβ (Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)))
    (fun _ => (1 : ENNReal)) hφm measurable_const
  beta_reduce at hTB
  rw [centre_mass β hβ] at hTB
  simp only [mul_one] at hTB
  have hfinal : ∫⁻ V : Fin N → Pos,
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ∫⁻ w, Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    rw [hpair, lintegral_prod _ hfm.aemeasurable]
    exact hTB
  have hI : ∀ w : Pos,
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4}
          (fun w => ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) w := by
    intro w
    by_cases hw : w ∈ {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} <;> simp [hw]
  have hm := hmC Sign.attract S hS1.le 0 (by norm_num)
  simp only [Sign.val, one_mul, pow_zero, Nat.cast_zero, add_zero] at hm
  calc ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
            (fun _ => (1 : ENNReal)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ w in {w : Pos | S - 1 < ‖w‖ ^ 2 / 4},
          ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
        rw [hfinal, lintegral_congr hI, lintegral_indicator hAm]
    _ ≤ ENNReal.ofReal (C * S ^ (1 / 2 : ℝ)) := hm

/-- Indicator mass of the Maxwellian product law is at most one. -/
theorem indicator_mass_le (β : ℝ) (hβ : 0 < β) {N : ℕ} (E : Set (Fin N → Pos)) :
    ∫⁻ V, E.indicator (fun _ => (1 : ENNReal)) V
      ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) ≤ 1 := by
  haveI := maxwell_prob β hβ
  calc _ ≤ ∫⁻ _V, (1 : ENNReal)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
        apply lintegral_mono
        intro V
        by_cases hV : V ∈ E
        · rw [Set.indicator_of_mem hV]
        · rw [Set.indicator_of_notMem hV]
          exact zero_le
    _ = 1 := by simp

/-- Exponential prefactor is at most one, and equals one when `S = 1`. -/
theorem sign_exp_le_one (β : ℝ) (hβ : 0 < β) (s : Sign) (S : ℝ) (hS : 1 ≤ S)
    (hcase : s = Sign.repel ∨ S = 1) :
    ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) ≤ 1 := by
  rcases hcase with rfl | rfl
  · have h0 : 0 ≤ β * (S - 1) := mul_nonneg hβ.le (by linarith)
    have hle : Real.exp (Sign.repel.val * β * (S - 1)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      simp only [Sign.val]
      linarith
    exact ENNReal.ofReal_le_one.2 hle
  · simp

/-- (b, p = 0) Easy case: repulsive sign or `S = 1`. -/
theorem vel_easy_zero (β : ℝ) (hβ : 0 < β) {N : ℕ} (s : Sign) (S : ℝ) (hS : 1 ≤ S)
    (hcase : s = Sign.repel ∨ S = 1) (E : Set (Fin N → Pos)) :
    ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
      ∫⁻ V, E.indicator (fun _ => (1 : ENNReal)) V
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (1 * S ^ (1 / 2 : ℝ)) := by
  have hI := indicator_mass_le β hβ E
  calc _ ≤ 1 * 1 := mul_le_mul' (sign_exp_le_one β hβ s S hS hcase) hI
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal (1 * S ^ (1 / 2 : ℝ)) := ENNReal.ofReal_le_ofReal (by
        have : (1 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.one_le_rpow hS (by norm_num)
        linarith)

/-- (b, p = 1) Easy case: the absolute linear functional is bounded by the Gaussian first moment. -/
theorem vel_easy_one (β : ℝ) (hβ : 0 < β) {N : ℕ} (s : Sign) (S : ℝ) (hS : 1 ≤ S)
    (hcase : s = Sign.repel ∨ S = 1) (E : Set (Fin N → Pos)) (d : Fin N → Pos) :
    ENNReal.ofReal (Real.exp (s.val * β * (S - 1))) *
      ∫⁻ V, E.indicator (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2) * S) := by
  have hA := gauss_abs β hβ d
  have hpt : ∀ V : Fin N → Pos, E.indicator (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|
      ≤ ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| := by
    intro V
    by_cases hV : V ∈ E
    · rw [Set.indicator_of_mem hV, one_mul]
    · rw [Set.indicator_of_notMem hV, zero_mul]
      exact zero_le
  have hle := sign_exp_le_one β hβ s S hS hcase
  have hD : 0 ≤ 2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2) := by positivity
  calc _ ≤ 1 * ∫⁻ V, ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
        mul_le_mul' hle (lintegral_mono hpt)
    _ ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2)) := by
        rw [one_mul]
        exact hA
    _ ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * Real.sqrt (∑ i, ‖d i‖ ^ 2) * S) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Pair/rest independence under a product law: a function of the pair of coordinates `(i0, j0)`
times a function that ignores those coordinates integrates to a product. -/
theorem lintegral_pair_mul_rest {N : ℕ} (μ0 : Measure Pos) [IsProbabilityMeasure μ0]
    (i0 j0 : Fin N) (hne : i0 ≠ j0) (F : Pos × Pos → ENNReal) (hF : Measurable F)
    (G : (Fin N → Pos) → ENNReal) (hG : Measurable G)
    (hdep : ∀ V W : Fin N → Pos, (∀ k, k ≠ i0 → k ≠ j0 → V k = W k) → G V = G W) :
    ∫⁻ V, F (V i0, V j0) * G V ∂(Measure.pi fun _ : Fin N => μ0)
      = (∫⁻ p, F p ∂(μ0.prod μ0)) * ∫⁻ V, G V ∂(Measure.pi fun _ : Fin N => μ0) := by
  let S : Finset (Fin N) := {i0, j0}
  let T : Finset (Fin N) := Finset.univ \ S
  have hST : Disjoint S T := Finset.disjoint_sdiff
  have hind : ProbabilityTheory.iIndepFun (fun (i : Fin N) (ω : Fin N → Pos) => ω i)
      (Measure.pi fun _ : Fin N => μ0) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => (id : Pos → Pos)) (μ := fun _ => μ0)
      (fun _ => aemeasurable_id)
  have hI := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let h1 : (S → Pos) → Pos × Pos := fun y => (y ⟨i0, by simp [S]⟩, y ⟨j0, by simp [S]⟩)
  have hh1 : Measurable h1 :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  let extT : (T → Pos) → (Fin N → Pos) := fun x k => if h : k ∈ T then x ⟨k, h⟩ else 0
  let G' : (T → Pos) → ENNReal := fun x => G (extT x)
  have hext : Measurable extT := by
    apply measurable_pi_lambda
    intro k
    by_cases h : k ∈ T
    · simp only [extT, dif_pos h]
      exact measurable_pi_apply _
    · simp only [extT, dif_neg h]
      exact measurable_const
  have hG' : Measurable G' := hG.comp hext
  have hGeq : ∀ V : Fin N → Pos, G V = G' (fun k : T => V k) := by
    intro V
    apply hdep
    intro k hk1 hk2
    have hkT : k ∈ T := by simp [T, S, hk1, hk2]
    simp [extT, hkT]
  have hIndepF : ProbabilityTheory.IndepFun (fun V : Fin N → Pos => F (V i0, V j0))
      (fun V : Fin N → Pos => G V) (Measure.pi fun _ : Fin N => μ0) := by
    have h2 := hI.comp (hF.comp hh1) hG'
    have e1 : (fun V : Fin N → Pos => F (V i0, V j0))
        = (F ∘ h1) ∘ (fun (a : Fin N → Pos) (i : S) => a i) := rfl
    have e2 : (fun V : Fin N → Pos => G V) = G' ∘ (fun (a : Fin N → Pos) (i : T) => a i) := by
      funext V
      exact hGeq V
    rw [e1, e2]
    exact h2
  have hmeasF : Measurable fun V : Fin N → Pos => F (V i0, V j0) :=
    hF.comp ((measurable_pi_apply i0).prodMk (measurable_pi_apply j0))
  rw [← pi_pair_lintegral (fun _ : Fin N => μ0) i0 j0 hne F hF]
  exact ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hmeasF hG hIndepF

/-- The Maxwellian density integrates to one against Lebesgue measure. -/
theorem maxwell_lintegral_one (β : ℝ) (hβ : 0 < β) :
    ∫⁻ u : Pos, ENNReal.ofReal (maxwell β u) = 1 := by
  have h := maxwell_mass_one β hβ
  have hm : Measurable fun u : Pos => ENNReal.ofReal (maxwell β u) :=
    (ThermalChaos.StopSmoothProofs.maxwell_continuous β).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hm measurable_const] at h
  simpa using h

/-- First moment of the centre Gaussian: `∫ ‖2u‖ (β/π)^{3/2} e^{-β|u|²} du < ∞`. -/
theorem moment_finite (β : ℝ) (hβ : 0 < β) :
    ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) ≠ ⊤ := by
  have ha0 : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.2 (by linarith)
  have ha2 : Real.sqrt (2 * β) ^ 2 = 2 * β := Real.sq_sqrt (by linarith)
  have hc0 : 0 < (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by positivity
  have hpt : ∀ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))
      ≤ ENNReal.ofReal (2 * ((β / Real.pi) ^ (3 / 2 : ℝ))
          / (Real.sqrt (2 * β) * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ))) * ENNReal.ofReal (maxwell β u) := by
    intro u
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ht : ‖(2 : ℝ) • u‖ = 2 * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [ht]
    set t := ‖u‖ with htdef
    have ht0 : 0 ≤ t := norm_nonneg u
    set a := Real.sqrt (2 * β) with hadef
    set c := (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) with hcdef
    set c2 := (β / Real.pi) ^ (3 / 2 : ℝ) with hc2def
    have key : a * t ≤ Real.exp (β * t ^ 2 / 2) := by
      nlinarith [sq_nonneg (1 - a * t / 2), Real.add_one_le_exp (β * t ^ 2 / 2)]
    have hE : t ≤ Real.exp (β * t ^ 2 / 2) / a := by
      rw [le_div_iff₀ ha0]
      linarith
    have hmax' : maxwell β u = c * Real.exp (-β * t ^ 2 / 2) := by
      unfold maxwell
      rw [htdef]
    have hprod : Real.exp (-β * t ^ 2) * Real.exp (β * t ^ 2 / 2) = Real.exp (-β * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmax']
    have hk : 2 * c2 / (a * c) * (c * Real.exp (-β * t ^ 2 / 2)) = 2 * c2 / a * Real.exp (-β * t ^ 2 / 2) := by
      field_simp
    rw [hk]
    have h1 : 2 * t * (c2 * Real.exp (-β * t ^ 2)) ≤ 2 * c2 * (Real.exp (β * t ^ 2 / 2) / a)
        * Real.exp (-β * t ^ 2) := by
      have hc2nn : 0 ≤ 2 * c2 * Real.exp (-β * t ^ 2) := by positivity
      nlinarith [hE, hc2nn]
    calc 2 * t * (c2 * Real.exp (-β * t ^ 2)) ≤ 2 * c2 * (Real.exp (β * t ^ 2 / 2) / a)
          * Real.exp (-β * t ^ 2) := h1
      _ = 2 * c2 / a * (Real.exp (-β * t ^ 2) * Real.exp (β * t ^ 2 / 2)) := by ring
      _ = 2 * c2 / a * Real.exp (-β * t ^ 2 / 2) := by rw [hprod]
  have hint : ∫⁻ u : Pos, ENNReal.ofReal (2 * ((β / Real.pi) ^ (3 / 2 : ℝ))
          / (Real.sqrt (2 * β) * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ))) * ENNReal.ofReal (maxwell β u)
      = ENNReal.ofReal (2 * ((β / Real.pi) ^ (3 / 2 : ℝ))
          / (Real.sqrt (2 * β) * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ))) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, maxwell_lintegral_one β hβ, mul_one]
  have hle := (lintegral_mono hpt).trans (le_of_eq hint)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- The finite maximum of the pair values `q / R i j` (`i < j`) is attained at a pair `i0 < j0`. -/
theorem attain_pair {N : ℕ} (q : ℝ) (R : Fin N → Fin N → ℝ) (S : ℝ) (hS1 : 1 < S)
    (hSdef : S = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q / R i j else 0)) :
    ∃ i0 j0 : Fin N, i0 < j0 ∧ S = q / R i0 j0 := by
  have hT1 : 1 < ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    have h := hS1
    rw [hSdef] at h
    exact (lt_max_iff.1 h).resolve_left (lt_irrefl 1)
  haveI : Nonempty (Fin N) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exfalso
      rw [Real.iSup_of_isEmpty] at hT1
      linarith
    · exact ⟨⟨0, h⟩⟩
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite
    (f := fun i : Fin N => ⨆ j : Fin N, (if i < j then q / R i j else 0))
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin N => (if i0 < j then q / R i0 j else 0))
  have hval : (if i0 < j0 then q / R i0 j0 else 0)
      = ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    rw [hj0]
    exact hi0
  have hlt : i0 < j0 := by
    by_contra h
    rw [if_neg h] at hval
    linarith
  rw [if_pos hlt] at hval
  refine ⟨i0, j0, hlt, ?_⟩
  rw [hSdef, max_eq_right hT1.le, hval]

/-- Velocity-level two-body identity for a pair of coordinates. -/
theorem pair_velocity_two_body (β : ℝ) (hβ : 0 < β) {N : ℕ} (i0 j0 : Fin N) (hne : i0 ≠ j0)
    (φ ψ : Pos → ENNReal) (hφ : Measurable φ) (hψ : Measurable ψ) :
    ∫⁻ V : Fin N → Pos, φ (V i0 - V j0) * ψ (V i0 + V j0)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = (∫⁻ w, φ w * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u, ψ ((2 : ℝ) • u) * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)) := by
  haveI := maxwell_prob β hβ
  have hf : Measurable fun p : Pos × Pos => φ (p.1 - p.2) * ψ (p.1 + p.2) :=
    (hφ.comp (measurable_fst.sub measurable_snd)).mul (hψ.comp (measurable_fst.add measurable_snd))
  have hp := pi_pair_lintegral (fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
    i0 j0 hne (fun p => φ (p.1 - p.2) * ψ (p.1 + p.2)) hf
  dsimp only at hp
  rw [hp, lintegral_prod _ hf.aemeasurable]
  exact two_body β hβ φ ψ hφ hψ

/-- Decomposition of a linear velocity functional over the pair `{i0, j0}` and the rest. -/
theorem sum_inner_split {N : ℕ} (d : Fin N → Pos) (i0 j0 : Fin N) (hne : i0 ≠ j0) (V : Fin N → Pos) :
    ∑ k, inner ℝ (d k) (V k)
      = (∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k))
        + inner ℝ (d i0) (V i0) + inner ℝ (d j0) (V j0) := by
  have h1 : ∀ k, inner ℝ (d k) (V k)
      = inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)
        + inner ℝ (if k = i0 ∨ k = j0 then d k else 0) (V k) := by
    intro k
    by_cases hk : k = i0 ∨ k = j0
    · simp [hk]
    · simp [hk]
  have hb : ∑ k, inner ℝ (if k = i0 ∨ k = j0 then d k else 0) (V k)
      = inner ℝ (d i0) (V i0) + inner ℝ (d j0) (V j0) := by
    have hz : ∀ x ∈ (Finset.univ : Finset (Fin N)), x ∉ ({i0, j0} : Finset (Fin N)) →
        inner ℝ (if x = i0 ∨ x = j0 then d x else 0) (V x) = 0 := by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, j0} : Finset (Fin N))) hz, Finset.sum_pair hne]
    simp
  calc ∑ k, inner ℝ (d k) (V k)
      = ∑ k, (inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)
        + inner ℝ (if k = i0 ∨ k = j0 then d k else 0) (V k)) :=
        Finset.sum_congr rfl (fun k _ => h1 k)
    _ = (∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k))
        + ∑ k, inner ℝ (if k = i0 ∨ k = j0 then d k else 0) (V k) := Finset.sum_add_distrib
    _ = _ := by rw [hb]; ring

/-- `‖x‖ + ‖y‖ ≤ ‖x+y‖ + ‖x-y‖`. -/
theorem norm_sum_le_pair (x y : Pos) : ‖x‖ + ‖y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
  have h1 : 2 * ‖x‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    have e : (x + y) + (x - y) = (2 : ℝ) • x := by module
    have := norm_add_le (x + y) (x - y)
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
    exact this
  have h2 : 2 * ‖y‖ ≤ ‖x + y‖ + ‖x - y‖ := by
    have e : (x + y) - (x - y) = (2 : ℝ) • y := by module
    have := norm_sub_le (x + y) (x - y)
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
    exact this
  linarith

/-- Each direction of `d` is bounded by the Euclidean norm of the whole family. -/
theorem norm_le_sqrt_sum {N : ℕ} (d : Fin N → Pos) (i : Fin N) :
    ‖d i‖ ≤ Real.sqrt (∑ k, ‖d k‖ ^ 2) := by
  calc ‖d i‖ = Real.sqrt (‖d i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ k, ‖d k‖ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg ‖d k‖) (Finset.mem_univ i))

/-- (d, p = 1, attractive, `S > 1`): velocity integral of the absolute linear functional.  The rest
(pairs other than `{i0, j0}`) is controlled by the Gaussian first moment via pair/rest independence;
the pair part by `two_body`, the moment `moment_finite`, and `maxwell_integral` (hypothesis `hmax`). -/
theorem vel_attract_one (β : ℝ) (hβ : 0 < β)
        {N : ℕ} (q : ℝ) (R : Fin N → Fin N → ℝ) (S : ℝ) (hS1 : 1 < S)
    (hSdef : S = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q / R i j else 0))
    (d : Fin N → Pos) :
    ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal (Real.exp (β * (S - 1))) *
      ∫⁻ V : Fin N → Pos,
        Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
          (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (C * S * Real.sqrt (∑ k, ‖d k‖ ^ 2)) := by
  obtain ⟨C0, hC0, hm⟩ := ThermalChaos.StopProofs.maxwell_integral_proof β hβ
  obtain ⟨i0, j0, hlt, hSeq⟩ := attain_pair q R S hS1 hSdef
  have hne : i0 ≠ j0 := ne_of_lt hlt
  haveI := maxwell_prob β hβ
  obtain ⟨A, hA⟩ : ∃ A : Set Pos, A = {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sqrt (∑ k, ‖d k‖ ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hAm : MeasurableSet A := by
    rw [hA]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hφ : Measurable (A.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hAm
  -- the pair-free part of the functional
  have hrealb : ∀ V : Fin N → Pos,
      |∑ k, inner ℝ (d k) (V k)| ≤
        |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          + D * ‖V i0 + V j0‖ + D * ‖V i0 - V j0‖ := by
    intro V
    rw [sum_inner_split d i0 j0 hne V]
    have h1 : |inner ℝ (d i0) (V i0)| ≤ D * ‖V i0‖ := by
      have := abs_real_inner_le_norm (d i0) (V i0)
      have hn : ‖d i0‖ ≤ D := hD ▸ norm_le_sqrt_sum d i0
      nlinarith [norm_nonneg (V i0), norm_nonneg (d i0)]
    have h2 : |inner ℝ (d j0) (V j0)| ≤ D * ‖V j0‖ := by
      have := abs_real_inner_le_norm (d j0) (V j0)
      have hn : ‖d j0‖ ≤ D := hD ▸ norm_le_sqrt_sum d j0
      nlinarith [norm_nonneg (V j0), norm_nonneg (d j0)]
    have h3 := norm_sum_le_pair (V i0) (V j0)
    have h4 : D * (‖V i0‖ + ‖V j0‖) ≤ D * (‖V i0 + V j0‖ + ‖V i0 - V j0‖) :=
      mul_le_mul_of_nonneg_left h3 hD0
    have h5 := abs_add_three (∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k))
      (inner ℝ (d i0) (V i0)) (inner ℝ (d j0) (V j0))
    nlinarith
  -- pointwise bound on the integrand
  have hpt : ∀ V : Fin N → Pos,
      Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
      ≤ A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖) := by
    intro V
    by_cases hV : ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j
    · have hw : V i0 - V j0 ∈ A := by
        rw [hA]
        have h := hV i0 j0 hne
        show S - 1 < ‖V i0 - V j0‖ ^ 2 / 4
        rw [hSeq]
        linarith
      rw [Set.indicator_of_mem (show V ∈ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), Set.indicator_of_mem hw]
      simp only [one_mul]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact hrealb V
    · rw [Set.indicator_of_notMem (show V ∉ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), zero_mul]
      exact zero_le
  -- measurability of the three pieces
  have hrest_meas : Measurable fun V : Fin N → Pos =>
      |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)| :=
    (by fun_prop : Continuous fun V : Fin N → Pos =>
      |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|).measurable
  have hpair_meas : Measurable fun V : Fin N → Pos => (V i0 - V j0) := by
    fun_prop
  have hφV : Measurable fun V : Fin N → Pos => A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) :=
    hφ.comp hpair_meas
  have m1 : Measurable fun V : Fin N → Pos =>
      A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
        * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)| :=
    hφV.mul hrest_meas.ennreal_ofReal
  have m2 : Measurable fun V : Fin N → Pos =>
      A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖) :=
    hφV.mul (by fun_prop : Continuous fun V : Fin N → Pos => D * ‖V i0 + V j0‖).measurable.ennreal_ofReal
  have hsplit : ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
    calc _ ≤ ∫⁻ V, (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖))
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
          lintegral_mono hpt
      _ = _ := by
          have hm12 : Measurable fun V : Fin N → Pos =>
              A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
                * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖) :=
            m1.add m2
          rw [lintegral_add_left hm12, lintegral_add_left m1]
  -- the rest term: independence from the pair
  have hdep : ∀ V W : Fin N → Pos, (∀ k, k ≠ i0 → k ≠ j0 → V k = W k) →
      ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        = ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (W k)| := by
    intro V W hVW
    have hs : ∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)
        = ∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (W k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i0 ∨ k = j0
      · simp [hk]
      · push_neg at hk
        rw [if_neg (not_or.2 hk), hVW k hk.1 hk.2]
    rw [hs]
  have E1 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = (∫⁻ p, A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)
          ∂((volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)).prod
            (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))))
        * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
    lintegral_pair_mul_rest (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) i0 j0 hne
      (fun p => A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2))
      (hφ.comp (measurable_fst.sub measurable_snd))
      (fun V => ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|)
      hrest_meas.ennreal_ofReal hdep
  have hF2 : Measurable fun p : Pos × Pos => A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2) :=
    hφ.comp (measurable_fst.sub measurable_snd)
  have hφ' : Measurable fun w : Pos => A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖ :=
    hφ.mul (measurable_norm.ennreal_ofReal)
  -- pair identity for the indicator
  have J0eq : ∫⁻ p, A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)
        ∂((volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)).prod
          (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    rw [lintegral_prod _ hF2.aemeasurable]
    have h2 := two_body β hβ (A.indicator fun _ => (1 : ENNReal)) (fun _ => (1 : ENNReal)) hφ
      measurable_const
    simp only [mul_one] at h2
    rw [centre_mass β hβ, mul_one] at h2
    exact h2
  -- the centre moment is finite
  have hK := moment_finite β hβ
  -- pair-norm term (T2)
  have E2 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
          * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))) := by
    have hpt2 : ∀ V : Fin N → Pos,
        A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          = ENNReal.ofReal D * (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
              * ENNReal.ofReal ‖V i0 + V j0‖) := by
      intro V
      rw [ENNReal.ofReal_mul hD0]
      ring
    simp_rw [hpt2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h3 := pair_velocity_two_body β hβ i0 j0 hne (A.indicator fun _ => (1 : ENNReal))
      (fun s => ENNReal.ofReal ‖s‖) hφ measurable_norm.ennreal_ofReal
    exact h3
  -- pair-norm term (T3)
  have E3 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    have hpt3 : ∀ V : Fin N → Pos,
        A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
          = ENNReal.ofReal D * (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
              * ENNReal.ofReal ‖V i0 - V j0‖) := by
      intro V
      rw [ENNReal.ofReal_mul hD0]
      ring
    simp_rw [hpt3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h4 := pair_velocity_two_body β hβ i0 j0 hne
      (fun w => A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖) (fun _ => (1 : ENNReal)) hφ'
      measurable_const
    simp only [mul_one] at h4
    rw [centre_mass β hβ, mul_one] at h4
    exact h4
  -- the maxwell bounds at p = 0 and p = 1 (attractive sign)
  have hJ0 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) := by
    have hm0 := hm Sign.attract S hS1.le 0 (by norm_num)
    simp only [Sign.val, one_mul, pow_zero, Nat.cast_zero, add_zero] at hm0
    rw [← hA] at hm0
    have hI0 : ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = ∫⁻ w, A.indicator (fun w : Pos => ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
            * Real.exp (-β * ‖w‖ ^ 2 / 4))) w := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul]
      · simp [hw]
    rw [hI0, lintegral_indicator hAm]
    exact hm0
  have hJ1 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal (C0 * S) := by
    have hm1 := hm Sign.attract S hS1.le 1 (by norm_num)
    simp only [Sign.val, one_mul, pow_one, Nat.cast_one] at hm1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one] at hm1
    rw [← hA] at hm1
    have hI1 : ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = ∫⁻ w, A.indicator (fun w : Pos => ENNReal.ofReal (‖w‖ * ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
            * Real.exp (-β * ‖w‖ ^ 2 / 4)))) w := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul,
          ← ENNReal.ofReal_mul (norm_nonneg w)]
      · simp [hw]
    rw [hI1, lintegral_indicator hAm]
    have hcongr : ∫⁻ w in A, ENNReal.ofReal (‖w‖ * ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
          * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        = ∫⁻ w in A, ENNReal.ofReal (‖w‖ * (β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
          * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
      apply lintegral_congr
      intro w
      congr 1
      ring
    rw [hcongr]
    exact hm1
  have hIr : ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D) := by
    have hsq : Real.sqrt (∑ k, ‖(if k = i0 ∨ k = j0 then (0 : Pos) else d k)‖ ^ 2) ≤ D := by
      rw [hD]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = i0 ∨ k = j0
      · simp [hk]
      · simp [hk]
    have hg := gauss_abs β hβ (fun k => if k = i0 ∨ k = j0 then (0 : Pos) else d k)
    exact le_trans hg (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (by positivity)))
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))).toReal := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by
    rw [hKr]
    exact ENNReal.toReal_nonneg
  have hKof : (∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)))
      = ENNReal.ofReal Kr := by
    rw [hKr, ENNReal.ofReal_toReal hK]
  have hs : S ^ (1 / 2 : ℝ) ≤ S := by
    calc S ^ (1 / 2 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1.le (by norm_num)
      _ = S := Real.rpow_one S
  refine ⟨C0 * (2 * Real.exp (1 / (2 * β)) + Kr + 1), by positivity, ?_⟩
  rw [← hD]
  have hS0 : 0 ≤ S := by linarith
  have hpos1 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) := mul_nonneg hC0.le (Real.rpow_nonneg hS0 _)
  have hpos2 : 0 ≤ C0 * S := mul_nonneg hC0.le hS0
  have hexp0 : 0 ≤ ENNReal.ofReal (Real.exp (β * (S - 1))) := by positivity
  have hfin : ENNReal.ofReal (Real.exp (β * (S - 1))) *
        (∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ENNReal.ofReal (Real.exp (β * (S - 1))) *
          ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
            * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
        + ENNReal.ofReal (Real.exp (β * (S - 1))) *
          (ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
            * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
              * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))))
        + ENNReal.ofReal (Real.exp (β * (S - 1))) * (ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ‖w‖
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) := by
    rw [E1, E2, E3, J0eq]
    ring
  have b1 : ENNReal.ofReal (Real.exp (β * (S - 1))) *
      ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D) := by
    calc _ = (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))) *
            ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
          ring
      _ ≤ _ := mul_le_mul' hJ0 hIr
  have b2 : ENNReal.ofReal (Real.exp (β * (S - 1))) *
      (ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
          * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr) := by
    rw [← hKof]
    calc _ = (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))))
            * (ENNReal.ofReal D * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
              * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ0 (by positivity)
  have b3 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ‖w‖
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal D * ENNReal.ofReal (C0 * S) := by
    calc _ = ENNReal.ofReal D * (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ‖w‖
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ1 (by positivity)
  have hsplit2 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
          (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D)
        + ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr)
        + ENNReal.ofReal D * ENNReal.ofReal (C0 * S) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsplit hexp0) ?_
    rw [hfin]
    exact add_le_add (add_le_add b1 b2) b3
  refine le_trans hsplit2 ?_
  have t1 : ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D)
      = ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D)) :=
    (ENNReal.ofReal_mul hpos1).symm
  have t2 : ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr)
      = ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ) * (D * Kr)) := by
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul hpos1]
  have t3 : ENNReal.ofReal D * ENNReal.ofReal (C0 * S) = ENNReal.ofReal (D * (C0 * S)) :=
    (ENNReal.ofReal_mul hD0).symm
  have n1 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D) :=
    mul_nonneg hpos1 (by positivity)
  have n2 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) * (D * Kr) := mul_nonneg hpos1 (mul_nonneg hD0 hKr0)
  have n3 : 0 ≤ D * (C0 * S) := mul_nonneg hD0 hpos2
  rw [t1, t2, t3, ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3]
  apply ENNReal.ofReal_le_ofReal
  have k1 : C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D)
      ≤ C0 * S * (2 * Real.exp (1 / (2 * β)) * D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC0.le) (by positivity)
  have k2 : C0 * S ^ (1 / 2 : ℝ) * (D * Kr) ≤ C0 * S * (D * Kr) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC0.le) (mul_nonneg hD0 hKr0)
  linarith
end ThermalChaos.StopProofs
