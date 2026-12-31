module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrB
public import RieszChaos.Proofs.BeApplyCent

/-! # zsp_11_err, part C: the pair term `m1` of the static error

`m1 z z' = ⟪∇_v Q(z,z'), K(z - z') - 2 E(z)⟫`. The weight `h` of the statement is split into the
two indicator terms and the `N^(-2)` term (`zsp11e_h_split`), and each is integrated by
`zsp11e_hh`, with the small-set factor `β^(1/4) = 2^(1/4) N^(-2)` for `β = 2 N^(-8)`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}

/-- The weight `h(z,z')` of the static error bound, for the one-particle density `G`. -/
noncomputable def zsp11e_h (G : Phase → ℝ) (N : ℕ) (z z' : Phase) : ℝ :=
  ((if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then 1 else 0)
    + (if G z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then 1 else 0) + (N : ℝ) ^ (-(2 : ℝ)))
    * G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ))

/-- The first-index pairing of the velocity gradient with `K(z - z') - 2 E(z)`. -/
noncomputable def zsp11e_m1 (α : ℝ) (E : Pos → Pos) (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (beG Q z z') (RieszChaos.rieszKernel α (z.1 - z'.1) - (2 : ℝ) • E z.1)

theorem zsp11e_h_split (G : Phase → ℝ) (N : ℕ) (z z' : Phase) :
    zsp11e_h G N z z' =
      (if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z ^ (-(1 / 64 : ℝ)) else 0) * G z' ^ (-(1 / 64 : ℝ))
      + G z ^ (-(1 / 64 : ℝ)) *
          (if G z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z' ^ (-(1 / 64 : ℝ)) else 0)
      + (N : ℝ) ^ (-(2 : ℝ)) * (G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ))) := by
  unfold zsp11e_h
  split_ifs <;> ring

/-- ENNReal expansion of `ofReal (W (S k))` for the two-factor shape. -/
theorem zsp11e_ofReal_expand {a b c d e k W : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hk : 0 ≤ k) (hW : 0 ≤ W) :
    ENNReal.ofReal (W * ((a * b + c * d + e * (c * b)) * k)) =
      ENNReal.ofReal W * ((ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal c * ENNReal.ofReal d
        + ENNReal.ofReal e * (ENNReal.ofReal c * ENNReal.ofReal b)) * ENNReal.ofReal k) := by
  have hab : 0 ≤ a * b + c * d := by positivity
  have hecb : 0 ≤ e * (c * b) := by positivity
  have hS : 0 ≤ a * b + c * d + e * (c * b) := by positivity
  rw [ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hS, ENNReal.ofReal_add hab hecb,
    ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ a * b) (by positivity : (0 : ℝ) ≤ c * d),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul he,
    ENNReal.ofReal_mul hc]

/-- The numerical identity closing the pair bound: the two indicator terms and the
`N^(-2)` term sum to `ofReal e * Kc` with `Kc = 2 C₁ C₂ T R + C₁² R`. -/
theorem zsp11e_num (C1 C2 T E' R : ENNReal) :
    C2 * (T * E') * (C1 * R) + C1 * (C2 * (T * E') * R) + E' * C1 * (C1 * R)
      = E' * (2 * C1 * C2 * T * R + C1 * C1 * R) := by
  ring

/-- `β^(1/4) = 2^(1/4) N^(-2)` for `β = 2 N^(-8)`. -/
theorem zsp11e_beta_quarter {N : ℕ} (hN : 1 ≤ N) :
    (2 * (N : ℝ) ^ (-(8 : ℝ))) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN0 _), ← Real.rpow_mul hN0]
  norm_num

/-- **The pair term `m1`.** Under the weight bound on `Q` and `∇_vQ`, the pair integral of
`|m1|` is at most `A W N^(-2)`, with `A` independent of `N`, `s`, `Q`, `W`. -/
theorem zsp11e_m1_bound (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ I, ∀ (Q : Phase → Phase → ℝ) (W : ℝ), 0 ≤ W →
      ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z', |Q z z'| ≤ W * zsp11e_h (F N s) N z z' ∧
        ‖beG Q z z'‖ ≤ W * zsp11e_h (F N s) N z z') →
      Integrable (fun p : Phase × Phase => zsp11e_m1 α (RieszChaos.rieszField α (F N) s) Q p.1 p.2)
        ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) ∧
      ∫ p, |zsp11e_m1 α (RieszChaos.rieszField α (F N) s) Q p.1 p.2|
          ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))
        ≤ A * W * (N : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨c1, hc1, hw1⟩ := zsp11e_weight hS hα0 hα3 (q := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨c2, hc2, hw2⟩ := zsp11e_small hS hα0 hα3 (p := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨CE, hCE, hfield⟩ := hS.field
  have hRow := zsp11e_RowC_nonneg α
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set RR : ENNReal := ENNReal.ofReal (zsp11e_RowC α + 2 * CE) with hRR
  set C1 : ENNReal := ENNReal.ofReal c1 with hC1
  set C2 : ENNReal := ENNReal.ofReal c2 with hC2
  set T : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) with hT
  set Kc : ENNReal := 2 * C1 * C2 * T * RR + C1 * C1 * RR with hKc
  have hKc_ne : Kc ≠ ⊤ := by
    simp [hKc, hC1, hC2, hT, hRR, ENNReal.mul_eq_top, ENNReal.add_eq_top]
  refine ⟨Kc.toReal, ENNReal.toReal_nonneg, fun N hN s hs Q W hW hQc hQ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N hN1 s hs
  set μ := vlasovMeasure (F N) s with hμ
  set E := RieszChaos.rieszField α (F N) s with hE
  have hFm : Measurable (F N s) := (hS.smooth N hN1 s hs).continuous.measurable
  have hF0 : ∀ z, 0 ≤ F N s z := fun z => (hS.pos N hN1 s hs z).le
  have hEm : Measurable E := hS.field_meas N hN1 s hs
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hbeG : Measurable (fun p : Phase × Phase => beG Q p.1 p.2) := be_beG_measurable hQc
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hm : Measurable (fun p : Phase × Phase => zsp11e_m1 α E Q p.1 p.2) := by
    unfold zsp11e_m1
    have h2E : Measurable (fun p : Phase × Phase => (2 : ℝ) • E p.1.1) :=
      (hEm.comp hx).const_smul (2 : ℝ)
    exact Measurable.inner hbeG ((hKm.comp (hx.sub hy)).sub h2E)
  have hwnn : ∀ z, 0 ≤ F N s z ^ (-(1 / 64 : ℝ)) := fun z => Real.rpow_nonneg (hF0 z) _
  have hvnn : ∀ z, 0 ≤ (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
      F N s z ^ (-(1 / 64 : ℝ)) else 0) := fun z => by
    split_ifs with h
    · exact hwnn z
    · exact le_rfl
  -- the ENNReal building blocks
  set u : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) with hu_def
  set v : Phase → ENNReal := fun z =>
    ENNReal.ofReal (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(1 / 64 : ℝ)) else 0)
    with hv_def
  set ε : ENNReal := ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) with hε
  set κ : Phase → Phase → ENNReal := fun z z' =>
    ENNReal.ofReal (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE) with hκ_def
  have hu : Measurable u :=
    ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hv : Measurable v :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hκm : Measurable (fun p : Phase × Phase => κ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp ((((hKm.comp (hx.sub hy))).norm).add_const _)
  -- the Riesz kernel bound on the field
  have hKE : ∀ z z' : Phase, ‖RieszChaos.rieszKernel α (z.1 - z'.1) - (2 : ℝ) • E z.1‖ ≤
      ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE := by
    intro z z'
    have hE' : ‖E z.1‖ ≤ CE := hfield N hN1 s hs z.1
    calc ‖RieszChaos.rieszKernel α (z.1 - z'.1) - (2 : ℝ) • E z.1‖
        ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + ‖(2 : ℝ) • E z.1‖ := norm_sub_le _ _
      _ = ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * ‖E z.1‖ := by
          rw [norm_smul]; norm_num
      _ ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE := by linarith
  -- pointwise bound
  have hpt : ∀ z z' : Phase, ENNReal.ofReal |zsp11e_m1 α E Q z z'| ≤
      ENNReal.ofReal W * ((v z * u z' + u z * v z' + ε * (u z * u z')) * κ z z') := by
    intro z z'
    have hb := hQ z z'
    have h1 : |zsp11e_m1 α E Q z z'| ≤
        W * (zsp11e_h (F N s) N z z' * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE)) := by
      unfold zsp11e_m1
      calc |inner ℝ (beG Q z z') (RieszChaos.rieszKernel α (z.1 - z'.1) - (2 : ℝ) • E z.1)|
          ≤ ‖beG Q z z'‖ * ‖RieszChaos.rieszKernel α (z.1 - z'.1) - (2 : ℝ) • E z.1‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (W * zsp11e_h (F N s) N z z') * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE) :=
            mul_le_mul hb.2 (hKE z z') (norm_nonneg _) (le_trans (norm_nonneg _) hb.2)
        _ = W * (zsp11e_h (F N s) N z z' * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE)) :=
            by ring
    have hk : 0 ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE := by positivity
    calc ENNReal.ofReal |zsp11e_m1 α E Q z z'|
        ≤ ENNReal.ofReal (W * (zsp11e_h (F N s) N z z' *
            (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE))) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (W * (((if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z ^ (-(1 / 64 : ℝ)) else 0) * F N s z' ^ (-(1 / 64 : ℝ))
            + F N s z ^ (-(1 / 64 : ℝ)) * (if F N s z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z' ^ (-(1 / 64 : ℝ)) else 0)
            + (N : ℝ) ^ (-(2 : ℝ)) * (F N s z ^ (-(1 / 64 : ℝ)) * F N s z' ^ (-(1 / 64 : ℝ))))
            * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE))) := by
          rw [zsp11e_h_split]
      _ = ENNReal.ofReal W * ((ENNReal.ofReal (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z ^ (-(1 / 64 : ℝ)) else 0) * ENNReal.ofReal (F N s z' ^ (-(1 / 64 : ℝ)))
            + ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) * ENNReal.ofReal (if F N s z' <
                2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z' ^ (-(1 / 64 : ℝ)) else 0)
            + ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) *
              (ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) * ENNReal.ofReal (F N s z' ^ (-(1 / 64 : ℝ)))))
            * ENNReal.ofReal (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + 2 * CE)) := by
          rw [zsp11e_ofReal_expand (hvnn z) (hwnn z') (hwnn z) (hvnn z') (by positivity) hk hW]
      _ = ENNReal.ofReal W * ((v z * u z' + u z * v z' + ε * (u z * u z')) * κ z z') := rfl
  -- the three weighted pieces
  have hRa : ∀ z, ∫⁻ z', u z' * κ z z' ∂μ ≤ C1 * RR := by
    intro z
    exact (hw1 (2 * CE) (by positivity) N hN1 s hs).2 z.1
  have hbq : ENNReal.ofReal ((2 * (N : ℝ) ^ (-(8 : ℝ))) ^ (1 / 4 : ℝ)) = T * ε := by
    rw [zsp11e_beta_quarter hN1, ENNReal.ofReal_mul hT0]
  have hRb : ∀ z, ∫⁻ z', v z' * κ z z' ∂μ ≤ C2 * (T * ε) * RR := by
    intro z
    have h2 := (hw2 (2 * CE) (by positivity) N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ)))
      (by positivity)).2 z.1
    rw [hbq] at h2
    exact h2
  have hA1 : ∫⁻ z, u z ∂μ ≤ C1 := (hw1 0 le_rfl N hN1 s hs).1
  have hB1 : ∫⁻ z, v z ∂μ ≤ C2 * (T * ε) := by
    have h2 := (hw2 0 le_rfl N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ))) (by positivity)).1
    rw [hbq] at h2
    exact h2
  have hhb := zsp11e_hh (μ := μ) (u1 := u) (v1 := v) (u2 := u) (v2 := v) hu hv hu hv hκm
    (ε := ε) (Ra := C1 * RR) (Rb := C2 * (T * ε) * RR) (A1 := C1) (B1 := C2 * (T * ε))
    hRa hRb hA1 hB1
  have hnum : C2 * (T * ε) * (C1 * RR) + C1 * (C2 * (T * ε) * RR) + ε * C1 * (C1 * RR)
      = ε * Kc := by
    rw [hKc]; ring
  have hmeas_int : Measurable (fun p : Phase × Phase =>
      (v p.1 * u p.2 + u p.1 * v p.2 + ε * (u p.1 * u p.2)) * κ p.1 p.2) :=
    (((hv.comp measurable_fst).mul (hu.comp measurable_snd)).add
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd))).add
      (measurable_const.mul ((hu.comp measurable_fst).mul (hu.comp measurable_snd)))
      |>.mul hκm
  have hM : ENNReal.ofReal W * (ε * Kc) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by
      rw [hε]; exact ENNReal.ofReal_ne_top) hKc_ne)
  have hmain : ∫⁻ p, ENNReal.ofReal |zsp11e_m1 α E Q p.1 p.2| ∂(μ.prod μ)
      ≤ ENNReal.ofReal W * (ε * Kc) := by
    calc ∫⁻ p, ENNReal.ofReal |zsp11e_m1 α E Q p.1 p.2| ∂(μ.prod μ)
        ≤ ∫⁻ p, ENNReal.ofReal W *
            ((v p.1 * u p.2 + u p.1 * v p.2 + ε * (u p.1 * u p.2)) * κ p.1 p.2) ∂(μ.prod μ) :=
          lintegral_mono fun p => hpt p.1 p.2
      _ = ENNReal.ofReal W * ∫⁻ p, (v p.1 * u p.2 + u p.1 * v p.2 + ε * (u p.1 * u p.2))
            * κ p.1 p.2 ∂(μ.prod μ) :=
          lintegral_const_mul _ hmeas_int
      _ ≤ ENNReal.ofReal W * (C2 * (T * ε) * (C1 * RR) + C1 * (C2 * (T * ε) * RR)
            + ε * C1 * (C1 * RR)) := mul_le_mul' le_rfl hhb
      _ = ENNReal.ofReal W * (ε * Kc) := by rw [hnum]
  have hmabs : Measurable (fun p : Phase × Phase => |zsp11e_m1 α E Q p.1 p.2|) :=
    continuous_abs.measurable.comp hm
  obtain ⟨hI, hbd⟩ := be_integral_le_of_lintegral (μ := μ.prod μ)
    (G := fun p : Phase × Phase => |zsp11e_m1 α E Q p.1 p.2|)
    (fun p => abs_nonneg _) hmabs.aestronglyMeasurable hM hmain
  refine ⟨?_, ?_⟩
  · exact (integrable_norm_iff hm.aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using hI)
  · calc ∫ p, |zsp11e_m1 α E Q p.1 p.2| ∂(μ.prod μ)
        ≤ (ENNReal.ofReal W * (ε * Kc)).toReal := hbd
      _ = Kc.toReal * W * (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW, hε,
            ENNReal.toReal_ofReal (by positivity)]
          ring

end RieszChaos.ProofsB
