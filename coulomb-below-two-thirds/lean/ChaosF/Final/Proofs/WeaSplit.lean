module

public import ChaosF.Final.Proofs.WeaA
public import ChaosF.Final.Proofs.WeaC1
public import ChaosF.Final.Proofs.WeaC2
public import ChaosF.Final.Proofs.WeaRem
public import ChaosF.Final.Proofs.WeaB5
public import ChaosF.Final.Proofs.WeaInt5

/-! # Job W: the split of `wea_det` (prefix `wea_`)

`wea_det` (collision-free good set, `WeakWorkGood` with `Cw` gives `WeakGood` with `Cw + C0`) follows from
* `wea_a`: particle FTC, `q sum phi_t(Z_i)` along the flow, with the particle force `F_i = newtonForce`;
* `wea_b`: Vlasov integration by parts, `int phi_t f_t`;
* `wea_int`: integrability along the flow of `<nu_u, L_u>` and of `Q_u`;
* `wea_rem`: the pathwise remainder `Rem = Ia - Ib - <nu, L> - q Q` is `O(eps^2 + q)`, from
  - `wea_c1`: exact pathwise identity `q sum A.(F - E_eps) = q Q - q^2 sum A.E_eps - (1-q) <nu, Jc>`,
  - `wea_c3`: `int (K_eps * J) rho = - int J.E_eps` (oddness and Fubini),
  - `wea_c2`: `|E_eps - E| + |K_eps*J - K*J| <= C eps^2` (oddness, Lipschitz `rho`, `J`),
  - `wea_c4`: uniform bounds `|E_eps| + |K_eps*J| <= C`.
Notation: `q = (N:ℝ)⁻¹`, `eps = coreRadius β N`, `A = velocityGrad phi`, `J = testCurrent f phi`,
`E_eps = weaCutField`, `Jc = weaCutConv`, `Q = weaQ`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Calculus step: the integral of the difference of two integrands and a `c m` term, with a pointwise bound on the
remainder `R = a - b - l - c m`, is `c int m` plus `O(B |t|)`. -/
theorem wea_calc (a b l m : ℝ → ℝ) (c t B : ℝ) (ha : IntervalIntegrable a volume 0 t)
    (hb : IntervalIntegrable b volume 0 t) (hl : IntervalIntegrable l volume 0 t)
    (hm : IntervalIntegrable m volume 0 t)
    (hr : ∀ u ∈ Set.uIoc 0 t, abs (a u - b u - l u - c * m u) ≤ B) :
    abs ((∫ u in (0 : ℝ)..t, a u) - (∫ u in (0 : ℝ)..t, b u) - ∫ u in (0 : ℝ)..t, l u) ≤
      abs (c * ∫ u in (0 : ℝ)..t, m u) + B * abs (t - 0) := by
  have hR : IntervalIntegrable (fun u => a u - b u - l u - c * m u) volume 0 t :=
    ((ha.sub hb).sub hl).sub (hm.const_mul c)
  have h1 : (∫ u in (0 : ℝ)..t, (a u - b u - l u - c * m u)) =
      ((∫ u in (0 : ℝ)..t, a u) - (∫ u in (0 : ℝ)..t, b u) - ∫ u in (0 : ℝ)..t, l u) - c * ∫ u in (0 : ℝ)..t, m u := by
    rw [intervalIntegral.integral_sub ((ha.sub hb).sub hl) (hm.const_mul c),
      intervalIntegral.integral_sub (ha.sub hb) hl, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const_mul]
  have h2 : ‖(∫ u in (0 : ℝ)..t, (a u - b u - l u - c * m u))‖ ≤ B * abs (t - 0) :=
    intervalIntegral.norm_integral_le_of_norm_le_const hr
  rw [Real.norm_eq_abs] at h2
  have h3 : (∫ u in (0 : ℝ)..t, a u) - (∫ u in (0 : ℝ)..t, b u) - ∫ u in (0 : ℝ)..t, l u =
      (∫ u in (0 : ℝ)..t, (a u - b u - l u - c * m u)) + c * ∫ u in (0 : ℝ)..t, m u := by
    rw [h1]; ring
  rw [h3]
  calc _ ≤ |∫ u in (0 : ℝ)..t, (a u - b u - l u - c * m u)| + |c * ∫ u in (0 : ℝ)..t, m u| := abs_add_le _ _
    _ ≤ B * |t - 0| + |c * ∫ u in (0 : ℝ)..t, m u| := by linarith
    _ = _ := by ring

/-- **`wea_det`** (assembled from the split): on the good set, `WeakWorkGood` with `Cw` gives `WeakGood` with `Cw + C0`. -/
theorem wea_det (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N → ∀ Cw : ℝ, ∀ Z₀ : Config N,
        Z₀ ∈ goodInitial ζ β → WeakWorkGood ζ β T Cw f φ Z₀ → WeakGood ζ β T (Cw + C0) f φ Z₀ := by
  obtain ⟨C, hC, hrem⟩ := wea_rem ζ hζ β hβ T pad C₀ c₀ K hT hpad hK
  have hC0 : 0 ≤ 2 * C * T := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hT.le
    exact this
  refine ⟨2 * C * T + 1, by linarith, ?_⟩
  intro f hf φ hφ N hN Cw Z₀ hZ hw
  unfold WeakGood
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  obtain ⟨ia_int, ia_eq⟩ := wea_a ζ hζ β T pad C₀ c₀ K f φ hf hφ hN Z₀ hZ t ht
  obtain ⟨ib_int, ib_eq⟩ := wea_b T pad C₀ c₀ K f φ hf hφ t ht
  obtain ⟨hQ, hL⟩ := wea_int ζ hζ β hβ T pad C₀ c₀ K hT hpad hK f φ hf hφ hN Z₀ hZ t ht
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by unfold eta; norm_num)
  have hεq : coreRadius β N ^ 2 ≤ (N : ℝ)⁻¹ := by
    unfold coreRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast
    linarith [hβ.1]
  have hq : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hr : ∀ u ∈ Set.uIoc 0 t, abs ((fun u => (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (particleFlow ζ β u Z₀ i) +
      inner ℝ (velocityGrad φ u (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i))) u
      - (fun u => ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z) u
      - (fun u => fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀)) u
      - (N : ℝ)⁻¹ * (fun u => weaQ ζ β f φ u (particleFlow ζ β u Z₀)) u)
      ≤ C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) := by
    intro u hu
    rw [Set.uIoc_of_le ht0] at hu
    exact hrem f hf φ hφ N hN u ⟨hu.1.le, hu.2.trans htT⟩ (particleFlow ζ β u Z₀)
  have hcalc := wea_calc _ _ _ _ ((N : ℝ)⁻¹) t (C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹)) ia_int ib_int hL hQ hr
  have hgoal : fluctuationPairing f t (φ t) (particleFlow ζ β t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀) =
      ((∫ u in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i, (timeTransport φ u (particleFlow ζ β u Z₀ i) +
        inner ℝ (velocityGrad φ u (particleFlow ζ β u Z₀ i)) (newtonForce ζ β (particleFlow ζ β u Z₀) i)))) -
      (∫ u in (0 : ℝ)..t, ∫ z : Phase, (timeTransport φ u z + inner ℝ (E f u z.1) (velocityGrad φ u z)) * f u z) -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀) := by
    unfold fluctuationPairing
    linarith [ia_eq, ib_eq]
  rw [hgoal]
  have hW := hw t ht
  have hc : |(N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, weaQ ζ β f φ u (particleFlow ζ β u Z₀)| ≤
      (N : ℝ)⁻¹ * (Cw * likelihoodScale N) := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hW hq
  rw [sub_zero, abs_of_nonneg ht0] at hcalc
  have hε' : coreRadius β N ^ 2 + (N : ℝ)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by linarith [hεq]
  have h2 : C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) * t ≤ (2 * C * T) * (N : ℝ)⁻¹ * likelihoodScale N := by
    have h3 : C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) ≤ C * (2 * (N : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hε' hC
    have h4 : C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) * t ≤ C * (2 * (N : ℝ)⁻¹) * T :=
      by nlinarith [mul_le_mul_of_nonneg_left htT (mul_nonneg hC (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)⁻¹))]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hT.le) hq) (sub_nonneg.2 hp1)]
  have hfin : (N : ℝ)⁻¹ * (Cw * likelihoodScale N) + (2 * C * T) * (N : ℝ)⁻¹ * likelihoodScale N ≤
      (Cw + (2 * C * T + 1)) * likelihoodScale N / N := by
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ likelihoodScale N) hq]
  have hsum := le_trans hcalc (by linarith [hc, h2] : |(N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, weaQ ζ β f φ u (particleFlow ζ β u Z₀)| + C * (coreRadius β N ^ 2 + (N : ℝ)⁻¹) * t ≤ _)
  linarith [hsum, hfin]

end ChaosF
