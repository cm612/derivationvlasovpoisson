module
public import ThermalChaos.Stop.Smooth.Gaussian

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

end ThermalChaos.StopProofs
