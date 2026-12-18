module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import CoulombCutoff.Long.S5Paths.Exponents

/-!
# Auxiliary calculus for the Gronwall step of `eq:partner` (rev3 L1913-1918; B.5.8)

A two-stage Gronwall lemma on a normed space: `e' = v`, `v' = p + d` with `P' = p`, `P(0) = 0`,
`‖P‖ ≤ A` and `‖d‖ ≤ ℓ ‖e‖` gives `‖e(s)‖ ≤ A s e^{(1+ℓ) s}`, `‖v(s)‖ ≤ A + A s e^{(1+ℓ)s}`.
The forcing `p` (the part of the force that is only controlled in integrated form: the
`G/N` part and the far-field error) enters through the primitive `P`; `d` is the Lipschitz
(`E(X_j) - E(x_s)`) part.  Used in `partner_gronwall_det` (`ProofPaths.lean`).

Main declarations: `gronwall_two_stage`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Two-stage Gronwall** (see the module docstring). -/
theorem gronwall_two_stage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e v P p d : ℝ → V) (ℓ A m : ℝ) (hℓ : 0 ≤ ℓ) (hm : 0 ≤ m)
    (he0 : e 0 = 0) (hv0 : v 0 = 0) (hP0 : P 0 = 0)
    (he' : ∀ s ∈ Set.Icc (0 : ℝ) m, HasDerivAt e (v s) s)
    (hv' : ∀ s ∈ Set.Icc (0 : ℝ) m, HasDerivAt v (p s + d s) s)
    (hP' : ∀ s ∈ Set.Icc (0 : ℝ) m, HasDerivAt P (p s) s)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖d s‖ ≤ ℓ * ‖e s‖)
    (hPA : ∀ s ∈ Set.Icc (0 : ℝ) m, ‖P s‖ ≤ A) :
    ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖e s‖ ≤ A * s * Real.exp ((1 + ℓ) * s) ∧
      ‖v s‖ ≤ A + A * s * Real.exp ((1 + ℓ) * s) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hPA 0 ⟨le_rfl, hm⟩)
  set Q : ℝ → V := fun s => v s - P s with hQ
  set F : ℝ → V × V := fun s => (e s, Q s) with hF
  have hF' : ∀ s ∈ Set.Icc (0 : ℝ) m, HasDerivAt F (v s, d s) s := by
    intro s hs
    have hQd : HasDerivAt Q (d s) s := by
      have := (hv' s hs).sub (hP' s hs)
      rw [add_sub_cancel_left] at this
      exact this
    exact (he' s hs).prodMk hQd
  have hcont : ContinuousOn F (Set.Icc 0 m) := fun s hs => (hF' s hs).continuousAt.continuousWithinAt
  have hF0 : ‖F 0‖ ≤ 0 := by simp [hF, hQ, he0, hv0, hP0]
  have hK : 0 < 1 + ℓ := by linarith
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := fun s => (v s, d s))
    (δ := 0) (K := 1 + ℓ) (ε := A) (a := 0) (b := m) hcont
    (fun s hs => (hF' s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hF0 (by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) m := ⟨hs.1, hs.2.le⟩
      have h1 : ‖v s‖ ≤ A + ‖Q s‖ := by
        have : v s = P s + Q s := by simp [hQ]
        calc ‖v s‖ = ‖P s + Q s‖ := by rw [← this]
          _ ≤ ‖P s‖ + ‖Q s‖ := norm_add_le _ _
          _ ≤ A + ‖Q s‖ := by linarith [hPA s hs']
      have h2 := hd s hs'
      have h3 : ‖e s‖ ≤ ‖F s‖ := norm_fst_le (F s)
      have h4 : ‖Q s‖ ≤ ‖F s‖ := norm_snd_le (F s)
      show max ‖v s‖ ‖d s‖ ≤ _
      refine max_le ?_ ?_
      · nlinarith [norm_nonneg (e s)]
      · nlinarith [norm_nonneg (e s)])
  intro s hs
  have hb := key s hs
  rw [gronwallBound_of_K_ne_0 hK.ne'] at hb
  simp only [zero_mul, zero_add, sub_zero] at hb
  have hexp : A / (1 + ℓ) * (Real.exp ((1 + ℓ) * s) - 1) ≤ A * s * Real.exp ((1 + ℓ) * s) := by
    have h1 : Real.exp ((1 + ℓ) * s) - 1 ≤ (1 + ℓ) * s * Real.exp ((1 + ℓ) * s) := by
      have := Real.add_one_le_exp (-((1 + ℓ) * s))
      rw [Real.exp_neg] at this
      have hpos := Real.exp_pos ((1 + ℓ) * s)
      have : 1 - (1 + ℓ) * s ≤ (Real.exp ((1 + ℓ) * s))⁻¹ := by linarith
      calc Real.exp ((1 + ℓ) * s) - 1
          = Real.exp ((1 + ℓ) * s) * (1 - (Real.exp ((1 + ℓ) * s))⁻¹) := by
            field_simp
        _ ≤ Real.exp ((1 + ℓ) * s) * ((1 + ℓ) * s) := by
            apply mul_le_mul_of_nonneg_left _ hpos.le
            have h2 : 1 - (Real.exp ((1 + ℓ) * s))⁻¹ ≤ (1 + ℓ) * s := by
              have h3 := Real.add_one_le_exp (-((1 + ℓ) * s))
              rw [Real.exp_neg] at h3
              have := Real.add_one_le_exp ((1 + ℓ) * s)
              -- `1 - e^{-y} ≤ y` from `1 - y ≤ e^{-y}`
              linarith
            exact h2
        _ = _ := by ring
    calc A / (1 + ℓ) * (Real.exp ((1 + ℓ) * s) - 1)
        ≤ A / (1 + ℓ) * ((1 + ℓ) * s * Real.exp ((1 + ℓ) * s)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hA hK.le)
      _ = A * s * Real.exp ((1 + ℓ) * s) := by field_simp
  have hFb : ‖F s‖ ≤ A * s * Real.exp ((1 + ℓ) * s) := hb.trans hexp
  refine ⟨(norm_fst_le (F s)).trans hFb, ?_⟩
  have : v s = P s + Q s := by simp [hQ]
  calc ‖v s‖ = ‖P s + Q s‖ := by rw [← this]
    _ ≤ ‖P s‖ + ‖Q s‖ := norm_add_le _ _
    _ ≤ A + A * s * Real.exp ((1 + ℓ) * s) :=
        add_le_add (hPA s hs) ((norm_snd_le (F s)).trans hFb)


/-- `ξ > 0`, `H L^{-eFar} ≤ L^{-0.05} ξ` (`far_field_xi_std/ext`) and `1 ≤ L^{15} ξ` on every path
scale (rev3 L1914, L1958-1959). -/
theorem xi_scale_facts {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    0 < H ∧ 0 < (rangeOf β).xi β N H U ∧
      H * lScale N ^ (-(rangeOf β).eFar) ≤ lScale N ^ (-(0.05 : ℝ)) * (rangeOf β).xi β N H U ∧
      1 ≤ lScale N ^ (15 : ℝ) * (rangeOf β).xi β N H U := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN hs
  set r := rangeOf β with hrdef
  set h := hExpo N H with hhdef
  set z := r.zStar N H U with hzdef
  have hHL : H = lScale N ^ (-h) := by
    rw [hhdef, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hxi : r.xi β N H U = lScale N ^ (-(QExp β + r.thetaE h z)) := by
    rw [PathRange.xi, etaScale_eq β (by omega), PathRange.theta_eq, ← hhdef, ← hzdef,
      ← Real.rpow_add hL0]
    congr 1; ring
  have key : -h - r.eFar + QExp β + r.thetaE h z ≤ -0.05 ∧ QExp β + r.thetaE h z ≤ 15 := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hrdef, he] at hr
        exact absurd (congrArg PathRange.eP hr) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hr] at h1 z1 ⊢
      have hse : StdExp (QExp β) h z :=
        ⟨q0, q1, h0, by simpa [stdRange] using h1, z0, by norm_num [stdRange] at z1 ⊢; linarith⟩
      refine ⟨far_field_xi_std hse, ?_⟩
      obtain ⟨-, -, -, h1', -, z1'⟩ := hse
      simp only [PathRange.thetaE, stdRange]; linarith
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hrdef, he] at hr
        exact absurd (congrArg PathRange.eP hr) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hr] at h1 z1 ⊢
      have hse : ExtExp (QExp β) h z :=
        ⟨q0, q1, h0, by simpa [extRange] using h1, z0, by norm_num [extRange] at z1 ⊢; linarith⟩
      refine ⟨by have := far_field_xi_ext hse; linarith, ?_⟩
      obtain ⟨-, -, -, h1', -, z1'⟩ := hse
      simp only [PathRange.thetaE, extRange]; linarith
  have hxpos : 0 < r.xi β N H U := by rw [hxi]; exact Real.rpow_pos_of_pos hL0 _
  refine ⟨hH0, hxpos, ?_, ?_⟩
  · rw [hxi, hHL, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [key.1])
  · rw [hxi, ← Real.rpow_add hL0]
    exact Real.one_le_rpow hL.le (by linarith [key.2])


open Filter Topology in
/-- The three small quantities of the Gronwall step tend to `0` as `N → ∞` (`L = N^{1/42}`):
`L^{-δ/8}`, `M₁ L^{-0.05}`, `M₃ L^{40} e^{-c' L^5}`. -/
theorem partner_asymptotics (c' M₁ M₃ ε : ℝ) (hc' : 0 < c') (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ lScale N ^ (-(deltaPath / 8)) ≤ ε ∧
      M₁ * lScale N ^ (-(0.05 : ℝ)) ≤ ε ∧
      M₃ * lScale N ^ (40 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) ≤ ε := by
  have hL : Tendsto lScale atTop atTop := by
    unfold lScale
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun x : ℝ => x ^ (-(deltaPath / 8))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by unfold deltaPath; norm_num)
  have t2 : Tendsto (fun x : ℝ => M₁ * x ^ (-(0.05 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.05)).const_mul M₁
  have t3 : Tendsto (fun x : ℝ => M₃ * x ^ (40 : ℕ) * Real.exp (-(c' * x ^ (5 : ℕ)))) atTop
      (𝓝 0) := by
    have h5 : Tendsto (fun x : ℝ => c' * x ^ (5 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).const_mul_atTop hc'
    have h8 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp h5
    have h9 := h8.const_mul (M₃ / c' ^ 8)
    rw [mul_zero] at h9
    refine h9.congr (fun x => ?_)
    simp only [Function.comp]
    have hc8 : c' ^ 8 ≠ 0 := by positivity
    have : (c' * x ^ 5) ^ 8 = c' ^ 8 * x ^ 40 := by ring
    rw [this]
    field_simp
  have e1 := (t1.comp hL).eventually (gt_mem_nhds hε)
  have e2 := (t2.comp hL).eventually (gt_mem_nhds hε)
  have e3 := (t3.comp hL).eventually (gt_mem_nhds hε)
  have e0 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  obtain ⟨N₀, hN₀⟩ := (e0.and (e1.and (e2.and e3))).exists_forall_of_atTop
  exact ⟨N₀, fun N hN => by
    obtain ⟨a, b, c, d⟩ := hN₀ N hN
    exact ⟨a, b.le, c.le, d.le⟩⟩

/-- **The numerical budget of the Gronwall step** (rev3 L1913-1918): for `N` large (the three
smallness hypotheses `hd₁ hd₂ hd₃`, from `partner_asymptotics` with `ε = 1/(6Λ)`), every path
scale and `m' ≤ T_m H`, the total forcing `A(m') = L^{-δ/8} ξ + max(C_F L^{-eFar}, 0) m' +
(C_K/b² + C_E) C' e^{-c'𝒫}` satisfies `A Λ ≤ ξ/2`. -/
theorem gronwall_numeric {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN2 : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hsc : IsPathScale (rangeOf β) N T Δ U H a LJ)
    (c' C' CF CK CE Tm Λ : ℝ) (hΛ0 : 0 < Λ)
    (hd1 : lScale N ^ (-(deltaPath / 8)) ≤ 1 / (6 * Λ))
    (hd2 : (max CF 0 * Tm) * lScale N ^ (-(0.05 : ℝ)) ≤ 1 / (6 * Λ))
    (hd3 : ((|CK| + |CE|) * max C' 0) * lScale N ^ (40 : ℕ) *
      Real.exp (-(c' * lScale N ^ (5 : ℕ))) ≤ 1 / (6 * Λ)) (hc' : 0 < c') (hTm : 0 ≤ Tm) :
    ∀ m' : ℝ, 0 ≤ m' → m' ≤ Tm * H →
      (lScale N ^ (-(deltaPath / 8)) * (rangeOf β).xi β N H U +
        max (CF * lScale N ^ (-(rangeOf β).eFar)) 0 * m' +
        (|CK| / (rangeOf β).bsc N ^ 2 + |CE|) *
          (max C' 0 * Real.exp (-(c' * (rangeOf β).Pcal N)))) * Λ ≤ (rangeOf β).xi β N H U / 2 := by
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  obtain ⟨hH, hξ, hHfar, h15⟩ := xi_scale_facts hβ hN2 hsc
  set ξ := (rangeOf β).xi β N H U with hξdef
  set b := (rangeOf β).bsc N with hbdef
  set Cfar : ℝ := |CK| / b ^ 2 + |CE| with hCfar
  set Fx : ℝ := CF * lScale N ^ (-(rangeOf β).eFar) with hFx
  set X : ℝ := max C' 0 * Real.exp (-(c' * (rangeOf β).Pcal N)) with hX
  set G : ℝ := lScale N ^ (-(deltaPath / 8)) * ξ with hG
  set M₁ : ℝ := max CF 0 * Tm with hM₁
  set M₃ : ℝ := (|CK| + |CE|) * max C' 0 with hM₃
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  intro m' hm'0 hm'H
  have hmax : max Fx 0 = max CF 0 * lScale N ^ (-(rangeOf β).eFar) := by
    rw [hFx, max_mul_of_nonneg _ _ (Real.rpow_nonneg hL0.le _), zero_mul]
  have e1 : max Fx 0 * m' ≤ M₁ * lScale N ^ (-(0.05 : ℝ)) * ξ := by
    rw [hmax]
    calc max CF 0 * lScale N ^ (-(rangeOf β).eFar) * m'
        ≤ max CF 0 * lScale N ^ (-(rangeOf β).eFar) * (Tm * H) :=
          mul_le_mul_of_nonneg_left hm'H (by positivity)
      _ = max CF 0 * Tm * (H * lScale N ^ (-(rangeOf β).eFar)) := by ring
      _ ≤ max CF 0 * Tm * (lScale N ^ (-(0.05 : ℝ)) * ξ) :=
          mul_le_mul_of_nonneg_left hHfar (by positivity)
      _ = _ := by rw [hM₁]; ring
  have hb2 : 1 / b ^ 2 = lScale N ^ (25 : ℕ) := by
    have heb : (rangeOf β).eb = -12.5 := by
      unfold rangeOf; split_ifs <;> simp [stdRange, extRange]
    rw [hbdef]; unfold PathRange.bsc
    rw [heb, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, one_div, ← Real.rpow_neg hL0.le]
    norm_num
  have hP5 : lScale N ^ (5 : ℕ) ≤ (rangeOf β).Pcal N := by
    have heP : (5 : ℝ) ≤ (rangeOf β).eP := by
      unfold rangeOf; split_ifs <;> simp [stdRange, extRange] <;> norm_num
    unfold PathRange.Pcal
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by simpa using heP)
  have hL25 : (1 : ℝ) ≤ lScale N ^ (25 : ℕ) := one_le_pow₀ hL.le
  have hexp : Real.exp (-(c' * (rangeOf β).Pcal N)) ≤ Real.exp (-(c' * lScale N ^ (5 : ℕ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h15' : 1 ≤ lScale N ^ (15 : ℕ) * ξ := by
    have := h15
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have e2 : Cfar * X ≤ M₃ * lScale N ^ (40 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) * ξ := by
    have hCf : Cfar ≤ (|CK| + |CE|) * lScale N ^ (25 : ℕ) := by
      have : |CK| / b ^ 2 = |CK| * lScale N ^ (25 : ℕ) := by rw [← hb2]; ring
      rw [hCfar, this]
      nlinarith [abs_nonneg CK, abs_nonneg CE]
    have hXle : X ≤ max C' 0 * Real.exp (-(c' * lScale N ^ (5 : ℕ))) :=
      mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
    calc Cfar * X ≤ ((|CK| + |CE|) * lScale N ^ (25 : ℕ)) *
          (max C' 0 * Real.exp (-(c' * lScale N ^ (5 : ℕ)))) :=
          mul_le_mul hCf hXle hX0 (by positivity)
      _ = M₃ * lScale N ^ (25 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) * 1 := by
          rw [hM₃]; ring
      _ ≤ M₃ * lScale N ^ (25 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) *
          (lScale N ^ (15 : ℕ) * ξ) :=
          mul_le_mul_of_nonneg_left h15' (by positivity)
      _ = M₃ * lScale N ^ (40 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) * ξ := by ring
  have hG' : G ≤ ξ / (6 * Λ) := by
    rw [hG]
    calc lScale N ^ (-(deltaPath / 8)) * ξ ≤ 1 / (6 * Λ) * ξ :=
          mul_le_mul_of_nonneg_right hd1 hξ.le
      _ = _ := by ring
  have e1' : max Fx 0 * m' ≤ ξ / (6 * Λ) :=
    e1.trans (by
      calc M₁ * lScale N ^ (-(0.05 : ℝ)) * ξ ≤ 1 / (6 * Λ) * ξ :=
            mul_le_mul_of_nonneg_right (by simpa using hd2) hξ.le
        _ = _ := by ring)
  have e2' : Cfar * X ≤ ξ / (6 * Λ) :=
    e2.trans (by
      calc M₃ * lScale N ^ (40 : ℕ) * Real.exp (-(c' * lScale N ^ (5 : ℕ))) * ξ
          ≤ 1 / (6 * Λ) * ξ := mul_le_mul_of_nonneg_right (by simpa using hd3) hξ.le
        _ = _ := by ring)
  have hsum : G + max Fx 0 * m' + Cfar * X ≤ 3 * (ξ / (6 * Λ)) := by
    generalize ξ / (6 * Λ) = q at hG' e1' e2' ⊢
    linarith
  calc (G + max Fx 0 * m' + Cfar * X) * Λ ≤ (3 * (ξ / (6 * Λ))) * Λ :=
        mul_le_mul_of_nonneg_right hsum hΛ0.le
    _ = ξ / 2 := by field_simp; ring


/-- **The stopping-time argument** (rev3 L1915-1918): `ev` is the norm of `\dot e`, `ep` that of `e`,
`imp` the impulse.  If `ev` is continuous with `ev 0 < ξ`, the impulse is `≤ G` up to the individual
stop (`hno`), and the Gronwall bound `hfinal` holds on every `[0, m']` on which the impulse is `≤ G`
(it gives `ev ≤ ξ/2` and `ep ≤ B`), then the stop is never reached on `[0, m]` and `ep ≤ B`. -/
theorem stop_argument (ev ep imp : ℝ → ℝ) (m ξ G B : ℝ) (hξ : 0 < ξ)
    (hm0 : 0 ≤ m) (hcont : ContinuousOn ev (Set.Icc 0 m)) (hev0 : ev 0 < ξ)
    (hno : ∀ s ∈ Set.Icc (0 : ℝ) m, (∀ s' ∈ Set.Ico (0 : ℝ) s, ev s' < ξ) → imp s ≤ G)
    (hfinal : ∀ m' ∈ Set.Icc (0 : ℝ) m, (∀ s ∈ Set.Icc (0 : ℝ) m', imp s ≤ G) →
      ∀ s ∈ Set.Icc (0 : ℝ) m', ep s ≤ B ∧ ev s ≤ ξ / 2) :
    (∀ s ∈ Set.Icc (0 : ℝ) m, ev s < ξ) ∧ ∀ s ∈ Set.Icc (0 : ℝ) m, ep s ≤ B := by
  have hstop : ∀ s ∈ Set.Icc (0 : ℝ) m, ev s < ξ := by
    by_contra hcon
    push Not at hcon
    set S : Set ℝ := Set.Icc 0 m ∩ {s | ξ ≤ ev s} with hS
    have hne : S.Nonempty := by
      obtain ⟨s, hs, h⟩ := hcon
      exact ⟨s, hs, h⟩
    have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    have hclosed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hmem := hclosed.csInf_mem hne hbdd
    set s₁ := sInf S with hs₁
    have hs₁m : s₁ ∈ Set.Icc (0 : ℝ) m := hmem.1
    have hbefore : ∀ s' ∈ Set.Ico (0 : ℝ) s₁, ev s' < ξ := by
      intro s' hs'
      by_contra hge
      push Not at hge
      have : s₁ ≤ s' := csInf_le hbdd ⟨⟨hs'.1, hs'.2.le.trans hs₁m.2⟩, hge⟩
      linarith [hs'.2]
    have hres := (hfinal s₁ hs₁m (fun s hs => hno s ⟨hs.1, hs.2.trans hs₁m.2⟩
      (fun s' hs' => hbefore s' ⟨hs'.1, lt_of_lt_of_le hs'.2 hs.2⟩))) s₁ ⟨hs₁m.1, le_rfl⟩
    have := hmem.2
    simp only [Set.mem_ofPred_eq] at this
    linarith [hres.2]
  refine ⟨hstop, ?_⟩
  intro s hs
  exact (hfinal m ⟨hm0, le_rfl⟩ (fun s hs => hno s hs (fun s' hs' => hstop s' ⟨hs'.1,
    hs'.2.le.trans hs.2⟩))) s hs |>.1

/-- Arithmetic of the Gronwall bounds: `‖e‖ ≤ A s e^{(1+ℓ)s}`, `‖\dot e‖ ≤ A + A s e^{(1+ℓ)s}`,
`s ≤ min(T, T_m H)` and `A (1 + T_m) e^{(1+ℓ)T} ≤ ξ/2` give `‖e‖ ≤ Hξ/2`, `‖\dot e‖ ≤ ξ/2`. -/
theorem gronwall_bounds {A s T Tm H ξ ℓ e v : ℝ} (hA0 : 0 ≤ A) (hT : 0 < T) (hℓ : 0 ≤ ℓ)
    (hTTm : T ≤ Tm) (hH : 0 < H) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hsH : s ≤ Tm * H)
    (hAL : A * ((1 + Tm) * Real.exp ((1 + ℓ) * T)) ≤ ξ / 2)
    (he : e ≤ A * s * Real.exp ((1 + ℓ) * s))
    (hv : v ≤ A + A * s * Real.exp ((1 + ℓ) * s)) : e ≤ H * ξ / 2 ∧ v ≤ ξ / 2 := by
  have hE1 : 1 ≤ Real.exp ((1 + ℓ) * T) :=
    Real.one_le_exp (mul_nonneg (by linarith) hT.le)
  have hEs : Real.exp ((1 + ℓ) * s) ≤ Real.exp ((1 + ℓ) * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT (by linarith))
  have hEs0 := Real.exp_pos ((1 + ℓ) * s)
  set E := Real.exp ((1 + ℓ) * T) with hE
  have hTm0 : 0 ≤ Tm := hT.le.trans hTTm
  constructor
  · refine he.trans ?_
    have h1 : A * s * Real.exp ((1 + ℓ) * s) ≤ A * (Tm * H) * E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsH hA0) hEs hEs0.le
        (mul_nonneg hA0 (mul_nonneg hTm0 hH.le))
    have h2 : A * (Tm * H) * E ≤ H * (A * ((1 + Tm) * E)) := by
      have : 0 ≤ A * H * E := mul_nonneg (mul_nonneg hA0 hH.le) (by linarith)
      nlinarith [this]
    calc A * s * Real.exp ((1 + ℓ) * s) ≤ H * (A * ((1 + Tm) * E)) := h1.trans h2
      _ ≤ H * (ξ / 2) := mul_le_mul_of_nonneg_left hAL hH.le
      _ = H * ξ / 2 := by ring
  · refine hv.trans ?_
    have h1 : A * s * Real.exp ((1 + ℓ) * s) ≤ A * T * E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsT hA0) hEs hEs0.le (mul_nonneg hA0 hT.le)
    have h2 : A + A * T * E ≤ A * ((1 + Tm) * E) := by
      have : 0 ≤ A * (Tm - T) * E := mul_nonneg (mul_nonneg hA0 (by linarith)) (by linarith)
      nlinarith [mul_nonneg hA0 (sub_nonneg.2 hE1), this]
    linarith

end CoulombCutoff
