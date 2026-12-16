module

public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Gronwall for the trajectories (rev4 Remark 5, third step)

Realises the Gronwall step of Remark 5 (rev4 L760-764, R4.5.1; node A.S5.4): "Gronwall applied to
the characteristic equations with Lipschitz field `E_t`", the deterministic inequality
`sup_{t ≤ T} |Z_i(t) - Z̄_i(t)|² ≲_T ∫_0^T |ΔF_i(t)|² dt`, pathwise, with `Z̄_i(t) = φ_{t,0}(Z_i(0))`.

Proof route: `u = X - X̄`, `w = V - V̄` satisfy `u̇ = w`, `ẇ = ΔF_i + (E_t(X) - E_t(X̄))`
(from `IsParticleFlow` and `IsVlasovCharacteristic`), so `g = |u|² + |w|²` has
`ġ ≤ (3 + L²) g + m`, `g(0) = 0`, hence `g(t) ≤ e^{(3+L²)T} ∫_0^T m` (integrated form, via
`intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le` for `e^{-Kt} g`). Here
`m = (|ẇ| - L|u|)₊² ≤ |ΔF_i|²` is measurable (`ẇ` is a derivative), so no measurability of
`ΔF_i` in `t` is needed.
Differs from the paper: `|Z|²` is `phaseDist²` (equivalent up to a factor 2); the integral and
the supremum are `ENNReal`-valued (`lintegral`, `⨆`), so that no integrability or boundedness is
claimed; the Lipschitz constant `L` of `E_t` on `[0, T]` is an explicit hypothesis (it is
`C` of `eq:bounds`, A.S2.1).

Main declarations: `sup_Z_sub_barZ_sq_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Remark 5, step (3): Gronwall** (A.S5.4). If `E_s` is `L`-Lipschitz for `s ∈ [0, T]`, there
is `C` depending only on `L, T` such that for every sign `ω`, solution `f`, characteristic `φ`
of `f`, `N`, particle flow `Φ`, configuration `Z₀` and label `i`,
`sup_{t ≤ T} d(Z_i(t), φ_{t,0} Z_i(0))² ≤ C ∫_0^T |ΔF_i(t)|² dt`. -/
theorem sup_Z_sub_barZ_sq_le (L T : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsVlasovCharacteristic ω f φ →
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x y, ‖selfField ω f s x - selfField ω f s y‖ ≤ L * ‖x - y‖) →
      ∀ (N : ℕ) (Φ : ℝ → Config N → Config N),
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ (Z₀ : Config N) (i : Fin N),
          ⨆ t ∈ Set.Icc (0 : ℝ) T,
              ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ≤
            ENNReal.ofReal C *
              ∫⁻ t in Set.Icc (0 : ℝ) T,
                ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) := by
  set K : ℝ := 3 + L ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 * Real.exp (K * T), ?_⟩
  intro ω f φ hφ hE N Φ hΦ Z₀ i
  set Kε := maxCutoffKernel ω (shortCutoff N)
  -- the two trajectories
  set Z : ℝ → Phase := fun t => Φ t Z₀ i with hZdef
  set Zb : ℝ → Phase := fun t => φ t 0 (Z₀ i) with hZbdef
  have hZ : ∀ t, HasDerivAt Z ((Z t).2, particleForce Kε (Φ t Z₀) i) t := fun t =>
    hasDerivAt_pi.1 (hΦ.deriv Z₀ t) i
  have hZb : ∀ t, HasDerivAt Zb ((Zb t).2, selfField ω f t (Zb t).1) t := fun t =>
    hφ.deriv 0 (Z₀ i) t
  set u : ℝ → Pos := fun t => (Z t).1 - (Zb t).1 with hudef
  set w : ℝ → Pos := fun t => (Z t).2 - (Zb t).2 with hwdef
  set D : ℝ → Pos := fun t => particleForce Kε (Φ t Z₀) i - selfField ω f t (Zb t).1 with hDdef
  have hu : ∀ t, HasDerivAt u (w t) t := by
    intro t
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZ t)
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZb t)
    exact h1.sub h2
  have hw : ∀ t, HasDerivAt w (D t) t := by
    intro t
    have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZ t)
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos)).comp_hasDerivAt t (hZb t)
    exact h1.sub h2
  have hDeq : ∀ t, deriv w t = D t := fun t => (hw t).deriv
  -- the measurable forcing term
  set m : ℝ → ℝ := fun t => (max (‖deriv w t‖ - L * ‖u t‖) 0) ^ 2 with hmdef
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  have hm_meas : Measurable m := by
    have : Measurable (deriv w) := measurable_deriv w
    exact ((this.norm.sub (measurable_const.mul hu_cont.measurable.norm)).max
      measurable_const).pow_const 2
  have hm_nn : ∀ t, 0 ≤ m t := fun t => sq_nonneg _
  -- pointwise comparison with the force defect
  have hD_le : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖D t‖ ≤ ‖forceDefect ω f t (Φ t Z₀) i‖ + L * ‖u t‖ := by
    intro t ht
    have : D t = forceDefect ω f t (Φ t Z₀) i +
        (selfField ω f t (Z t).1 - selfField ω f t (Zb t).1) := by
      simp only [hDdef, forceDefect, hZdef]; abel
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hE t ht _ _))
  have hm_le : ∀ t ∈ Set.Icc (0 : ℝ) T, m t ≤ ‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2 := by
    intro t ht
    have h1 := hD_le t ht
    rw [← hDeq t] at h1
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith) (norm_nonneg _)) 2
  -- the energy `g` and the differential inequality
  set g : ℝ → ℝ := fun t => ‖u t‖ ^ 2 + ‖w t‖ ^ 2 with hgdef
  set g' : ℝ → ℝ := fun t => 2 * inner ℝ (u t) (w t) + 2 * inner ℝ (w t) (D t) with hg'def
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t => ((hu t).norm_sq).add ((hw t).norm_sq)
  have hg'_le : ∀ t ∈ Set.Icc (0 : ℝ) T, g' t ≤ K * g t + m t := by
    intro t ht
    have h1 := hD_le t ht
    have hDt : ‖D t‖ ≤ max (‖D t‖ - L * ‖u t‖) 0 + L * ‖u t‖ := by
      have := le_max_left (‖D t‖ - L * ‖u t‖) 0; linarith
    have hmt : m t = (max (‖D t‖ - L * ‖u t‖) 0) ^ 2 := by simp only [hmdef, hDeq]
    have i1 : inner ℝ (u t) (w t) ≤ ‖u t‖ * ‖w t‖ := real_inner_le_norm _ _
    have i2 : inner ℝ (w t) (D t) ≤ ‖w t‖ * ‖D t‖ := real_inner_le_norm _ _
    set a := ‖u t‖; set b := ‖w t‖; set c := ‖D t‖
    set s := max (c - L * a) 0
    have hs : 0 ≤ s := le_max_right _ _
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    simp only [hg'def, hgdef, hmt]
    have hbc : b * c ≤ b * (s + L * a) := mul_le_mul_of_nonneg_left hDt hb
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - s), sq_nonneg (L * a - b), mul_nonneg ha hb,
      sq_nonneg L]
  -- `h = e^{-Kt} g`
  set h : ℝ → ℝ := fun t => Real.exp (-(K * t)) * g t with hhdef
  set h' : ℝ → ℝ := fun t => -K * Real.exp (-(K * t)) * g t + Real.exp (-(K * t)) * g' t
    with hh'def
  have hh : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(K * t))) (Real.exp (-(K * t)) * (-K)) t := by
      have := ((hasDerivAt_id t).const_mul K).neg.exp
      simpa using this
    convert he.mul (hg t) using 1
    simp only [hh'def]; ring
  have hh'_le : ∀ t ∈ Set.Icc (0 : ℝ) T, h' t ≤ m t := by
    intro t ht
    have he0 : 0 < Real.exp (-(K * t)) := Real.exp_pos _
    have he1 : Real.exp (-(K * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have := hg'_le t ht
    have : h' t = Real.exp (-(K * t)) * (g' t - K * g t) := by simp only [hh'def]; ring
    rw [this]
    calc Real.exp (-(K * t)) * (g' t - K * g t) ≤ Real.exp (-(K * t)) * m t :=
          mul_le_mul_of_nonneg_left (by linarith) he0.le
      _ ≤ 1 * m t := mul_le_mul_of_nonneg_right he1 (hm_nn t)
      _ = m t := one_mul _
  have hh0 : h 0 = 0 := by
    have hZ0 : Z 0 = Z₀ i := by simp only [hZdef, hΦ.zero]
    have hZb0 : Zb 0 = Z₀ i := hφ.self 0 (Z₀ i)
    simp [hhdef, hgdef, hudef, hwdef, hZ0, hZb0]
  have hh_cont : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  -- the conclusion
  by_cases hI : ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (m t) = ⊤
  · have hge : ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (m t) ≤
        ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) :=
      setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hm_le t ht)
    rw [hI, top_le_iff] at hge
    rw [hge, ENNReal.mul_top (by simp [Real.exp_pos])]
    exact le_top
  have hmi : IntegrableOn m (Set.Icc (0 : ℝ) T) :=
    ⟨hm_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hm_nn)).2 (lt_top_iff_ne_top.2 hI)⟩
  set I := ∫ t in Set.Icc (0 : ℝ) T, m t with hIdef
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun t _ => hm_nn t
  have hgt : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ Real.exp (K * T) * I := by
    intro t ht
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc le_rfl ht.2
    have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1 hh_cont.continuousOn
      (fun x _ => (hh x).hasDerivWithinAt) (hmi.mono_set hsub)
      (fun x hx => hh'_le x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
    rw [hh0, sub_zero, intervalIntegral.integral_of_le ht.1] at key
    have hle : ∫ y in Set.Ioc (0 : ℝ) t, m y ≤ I :=
      setIntegral_mono_set hmi (ae_of_all _ hm_nn)
        (Filter.Eventually.of_forall fun x hx => (Set.Ioc_subset_Icc_self.trans hsub) hx)
    have hht : h t = Real.exp (-(K * t)) * g t := rfl
    have hg_eq : g t = Real.exp (K * t) * h t := by
      rw [hht, ← mul_assoc, ← Real.exp_add]; simp
    rw [hg_eq]
    have hexp : Real.exp (K * t) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK0)
    calc Real.exp (K * t) * h t ≤ Real.exp (K * t) * I :=
          mul_le_mul_of_nonneg_left (key.trans hle) (Real.exp_pos _).le
      _ ≤ Real.exp (K * T) * I := mul_le_mul_of_nonneg_right hexp hI_nn
  have hlin : ENNReal.ofReal I = ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (m t) :=
    ofReal_integral_eq_lintegral_ofReal hmi (ae_of_all _ hm_nn)
  refine iSup₂_le fun t ht => ?_
  have hpd : phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) = ‖u t‖ + ‖w t‖ := rfl
  have hsq : phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2 ≤ 2 * Real.exp (K * T) * I := by
    rw [hpd]
    have := hgt t ht
    have : g t = ‖u t‖ ^ 2 + ‖w t‖ ^ 2 := rfl
    nlinarith [sq_nonneg (‖u t‖ - ‖w t‖)]
  calc ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2)
      ≤ ENNReal.ofReal (2 * Real.exp (K * T) * I) := ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (2 * Real.exp (K * T)) * ENNReal.ofReal I :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by
        rw [hlin]
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_Icc fun t ht =>
          ENNReal.ofReal_le_ofReal (hm_le t ht)) _

end CoulombCutoff
