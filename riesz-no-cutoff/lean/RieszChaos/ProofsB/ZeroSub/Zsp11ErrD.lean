module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrC

/-! # zsp_11_err, part D: the constant term `I0 = ∫ Q · linearisedKernel`

The score factor `‖velocityScore‖ ≤ C G^(-1/512)` is absorbed into the first coordinate, giving
the exponents `9/512` (first) and `1/64` (second). The small-set factor is `β^(1/4) = 2^(1/4) N^(-2)`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ}

theorem zsp11e_I0_split (G : Phase → ℝ) (N : ℕ) (z z' : Phase) (hz : 0 < G z) :
    zsp11e_h G N z z' * G z ^ (-(1 / 512 : ℝ)) =
      (if G z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z ^ (-(9 / 512 : ℝ)) else 0)
          * G z' ^ (-(1 / 64 : ℝ))
        + G z ^ (-(9 / 512 : ℝ)) *
          (if G z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then G z' ^ (-(1 / 64 : ℝ)) else 0)
        + (N : ℝ) ^ (-(2 : ℝ)) * (G z ^ (-(9 / 512 : ℝ)) * G z' ^ (-(1 / 64 : ℝ))) := by
  have key : G z ^ (-(1 / 64 : ℝ)) * G z ^ (-(1 / 512 : ℝ)) = G z ^ (-(9 / 512 : ℝ)) := by
    rw [← Real.rpow_add hz]; norm_num
  unfold zsp11e_h
  rw [← key]
  split_ifs <;> ring

/-- **The constant term `I0`.** Under the weight bound on `Q` and `∇_vQ`, the pair integral of
`|Q · linearisedKernel|` is at most `A W N^(-2)`. -/
theorem zsp11e_I0_bound (hS : Zsp11Setting α F I) (hα0 : 0 < α) (hα3 : α < 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ I, ∀ (Q : Phase → Phase → ℝ) (W : ℝ), 0 ≤ W →
      ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
      (∀ z z', |Q z z'| ≤ W * zsp11e_h (F N s) N z z' ∧
        ‖beG Q z z'‖ ≤ W * zsp11e_h (F N s) N z z') →
      Integrable (fun p : Phase × Phase =>
          Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2)
        ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) ∧
      ∫ p, |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2|
          ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))
        ≤ A * W * (N : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨Cψ, hCψ, hψ⟩ := hS.score
  obtain ⟨CE, hCE, hfield⟩ := hS.field
  obtain ⟨c9, hc9, hw9⟩ := zsp11e_weight hS hα0 hα3 (q := 9 / 512) (by norm_num) (by norm_num)
  obtain ⟨c64, hc64, hw64⟩ := zsp11e_weight hS hα0 hα3 (q := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨cs9, hcs9, hs9⟩ := zsp11e_small hS hα0 hα3 (p := 9 / 512) (by norm_num) (by norm_num)
  obtain ⟨cs64, hcs64, hs64⟩ := zsp11e_small hS hα0 hα3 (p := 1 / 64) (by norm_num) (by norm_num)
  have hRow := zsp11e_RowC_nonneg α
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set RR : ENNReal := ENNReal.ofReal (zsp11e_RowC α + CE) with hRR
  set C9 : ENNReal := ENNReal.ofReal c9 with hC9
  set C64 : ENNReal := ENNReal.ofReal c64 with hC64
  set Cs9 : ENNReal := ENNReal.ofReal cs9 with hCs9
  set Cs64 : ENNReal := ENNReal.ofReal cs64 with hCs64
  set T : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ (1 / 4 : ℝ)) with hT
  set Kc : ENNReal := (Cs9 * T * C64 + C9 * Cs64 * T + C9 * C64) * RR with hKc
  have hKc_ne : Kc ≠ ⊤ := by
    simp [hKc, hC9, hC64, hCs9, hCs64, hT, hRR, ENNReal.mul_eq_top, ENNReal.add_eq_top]
  refine ⟨Cψ * Kc.toReal, by positivity, fun N hN s hs Q W hW hQc hQ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  haveI : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.prob N hN1 s hs
  set μ := vlasovMeasure (F N) s with hμ
  have hFm : Measurable (F N s) := (hS.smooth N hN1 s hs).continuous.measurable
  have hF0 : ∀ z, 0 ≤ F N s z := fun z => (hS.pos N hN1 s hs z).le
  have hEm : Measurable (rieszField α (F N) s) := hS.field_meas N hN1 s hs
  have hKm : Measurable (fun u : Pos => RieszChaos.rieszKernel α u) :=
    RieszChaos.Proofs.pr_rieszKernel_measurable α
  have hx : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := hQc.continuous.measurable
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α (F N) s p.1 p.2) := by
    unfold linearisedKernel linearisedForceKernel
    exact Measurable.inner ((hS.score_meas N hN1 s hs).comp measurable_fst)
      ((hKm.comp (hx.sub hy)).sub (hEm.comp hx))
  have hm : Measurable (fun p : Phase × Phase => Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2) :=
    hQm.mul hLm
  have hwnn : ∀ z, 0 ≤ F N s z ^ (-(1 / 64 : ℝ)) := fun z => Real.rpow_nonneg (hF0 z) _
  have hu1m : Measurable (fun z : Phase => ENNReal.ofReal (F N s z ^ (-(9 / 512 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hu2m : Measurable (fun z : Phase => ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (hFm.pow_const _)
  have hv1m : Measurable (fun z : Phase => ENNReal.ofReal
      (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(9 / 512 : ℝ)) else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hv2m : Measurable (fun z : Phase => ENNReal.ofReal
      (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(1 / 64 : ℝ)) else 0)) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite (measurableSet_lt hFm measurable_const) (hFm.pow_const _) measurable_const)
  have hκm : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (‖RieszChaos.rieszKernel α (p.1.1 - p.2.1)‖ + CE)) :=
    ENNReal.measurable_ofReal.comp ((((hKm.comp (hx.sub hy))).norm).add_const _)
  -- the kernel-field bound
  have hKE : ∀ z z' : Phase, ‖RieszChaos.rieszKernel α (z.1 - z'.1) - rieszField α (F N) s z.1‖
      ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE := by
    intro z z'
    have hE' : ‖rieszField α (F N) s z.1‖ ≤ CE := hfield N hN1 s hs z.1
    calc ‖RieszChaos.rieszKernel α (z.1 - z'.1) - rieszField α (F N) s z.1‖
        ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + ‖rieszField α (F N) s z.1‖ := norm_sub_le _ _
      _ ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE := by linarith
  set u1 : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(9 / 512 : ℝ))) with hu1_def
  set u2 : Phase → ENNReal := fun z => ENNReal.ofReal (F N s z ^ (-(1 / 64 : ℝ))) with hu2_def
  set v1 : Phase → ENNReal := fun z => ENNReal.ofReal
    (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(9 / 512 : ℝ)) else 0) with hv1_def
  set v2 : Phase → ENNReal := fun z => ENNReal.ofReal
    (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(1 / 64 : ℝ)) else 0) with hv2_def
  set ε : ENNReal := ENNReal.ofReal ((N : ℝ) ^ (-(2 : ℝ))) with hε
  set κ : Phase → Phase → ENNReal := fun z z' =>
    ENNReal.ofReal (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) with hκ_def
  -- pointwise bound
  have hpt : ∀ z z' : Phase, ENNReal.ofReal |Q z z' * linearisedKernel α (F N) s z z'| ≤
      ENNReal.ofReal (W * Cψ) * ((v1 z * u2 z' + u1 z * v2 z' + ε * (u1 z * u2 z')) * κ z z') := by
    intro z z'
    have hb := hQ z z'
    have hz : 0 < F N s z := hS.pos N hN1 s hs z
    have hLk : |linearisedKernel α (F N) s z z'| ≤
        Cψ * F N s z ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) := by
      unfold linearisedKernel
      have hpsi := hψ N hN1 s hs z
      have hK : ‖linearisedForceKernel α (F N) s z z'‖
          ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE := hKE z z'
      calc |inner ℝ (velocityScore (F N) s z) (linearisedForceKernel α (F N) s z z')|
          ≤ ‖velocityScore (F N) s z‖ * ‖linearisedForceKernel α (F N) s z z'‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (Cψ * F N s z ^ (-(1 / 512 : ℝ))) *
              (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) :=
            mul_le_mul hpsi hK (norm_nonneg _) (le_trans (norm_nonneg _) hpsi)
        _ = Cψ * F N s z ^ (-(1 / 512 : ℝ)) * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE) := by
            ring
    have hk : 0 ≤ ‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE := by positivity
    have hg : 0 ≤ F N s z ^ (-(1 / 512 : ℝ)) := Real.rpow_nonneg (hF0 z) _
    have hreal : |Q z z' * linearisedKernel α (F N) s z z'| ≤
        (W * Cψ) * ((((if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(9 / 512 : ℝ)) else 0))
          * F N s z' ^ (-(1 / 64 : ℝ))
          + F N s z ^ (-(9 / 512 : ℝ)) * (if F N s z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z' ^ (-(1 / 64 : ℝ)) else 0)
          + (N : ℝ) ^ (-(2 : ℝ)) * (F N s z ^ (-(9 / 512 : ℝ)) * F N s z' ^ (-(1 / 64 : ℝ))))
          * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE)) := by
      rw [← zsp11e_I0_split (F N s) N z z' hz]
      calc |Q z z' * linearisedKernel α (F N) s z z'|
          = |Q z z'| * |linearisedKernel α (F N) s z z'| := abs_mul _ _
        _ ≤ (W * zsp11e_h (F N s) N z z') * (Cψ * F N s z ^ (-(1 / 512 : ℝ)) *
              (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE)) :=
            mul_le_mul hb.1 hLk (abs_nonneg _) (le_trans (abs_nonneg _) hb.1)
        _ = (W * Cψ) * ((zsp11e_h (F N s) N z z' * F N s z ^ (-(1 / 512 : ℝ)))
              * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE)) := by ring
    have hva : 0 ≤ (if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z ^ (-(9 / 512 : ℝ)) else 0) := by
      split_ifs
      · exact Real.rpow_nonneg (hF0 z) _
      · exact le_rfl
    have hvb : 0 ≤ (if F N s z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then F N s z' ^ (-(1 / 64 : ℝ)) else 0) := by
      split_ifs
      · exact Real.rpow_nonneg (hF0 z') _
      · exact le_rfl
    have hexp := zsp11e_ofReal_expand hva (hwnn z') (Real.rpow_nonneg (hF0 z) (-(9 / 512 : ℝ))) hvb
      (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ))) hk (by positivity : (0 : ℝ) ≤ W * Cψ)
    calc ENNReal.ofReal |Q z z' * linearisedKernel α (F N) s z z'|
        ≤ ENNReal.ofReal ((W * Cψ) * ((((if F N s z < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z ^ (-(9 / 512 : ℝ)) else 0)) * F N s z' ^ (-(1 / 64 : ℝ))
          + F N s z ^ (-(9 / 512 : ℝ)) * (if F N s z' < 2 * (N : ℝ) ^ (-(8 : ℝ)) then
              F N s z' ^ (-(1 / 64 : ℝ)) else 0)
          + (N : ℝ) ^ (-(2 : ℝ)) * (F N s z ^ (-(9 / 512 : ℝ)) * F N s z' ^ (-(1 / 64 : ℝ))))
          * (‖RieszChaos.rieszKernel α (z.1 - z'.1)‖ + CE))) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (W * Cψ) * ((v1 z * u2 z' + u1 z * v2 z' + ε * (u1 z * u2 z')) * κ z z') :=
          hexp
  have hbq : ENNReal.ofReal ((2 * (N : ℝ) ^ (-(8 : ℝ))) ^ (1 / 4 : ℝ)) = T * ε := by
    rw [zsp11e_beta_quarter hN1, ENNReal.ofReal_mul hT0]
  have hRa : ∀ z, ∫⁻ z', u2 z' * κ z z' ∂μ ≤ C64 * RR := fun z => (hw64 CE hCE N hN1 s hs).2 z.1
  have hRb : ∀ z, ∫⁻ z', v2 z' * κ z z' ∂μ ≤ Cs64 * (T * ε) * RR := by
    intro z
    have h2 := (hs64 CE hCE N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ)))
      (by positivity)).2 z.1
    rw [hbq] at h2
    exact h2
  have hA1 : ∫⁻ z, u1 z ∂μ ≤ C9 := (hw9 0 le_rfl N hN1 s hs).1
  have hB1 : ∫⁻ z, v1 z ∂μ ≤ Cs9 * (T * ε) := by
    have h2 := (hs9 0 le_rfl N hN1 s hs (2 * (N : ℝ) ^ (-(8 : ℝ))) (by positivity)).1
    rw [hbq] at h2
    exact h2
  have hhb := zsp11e_hh (μ := μ) (u1 := u1) (v1 := v1) (u2 := u2) (v2 := v2) hu1m hv1m hu2m hv2m
    hκm (ε := ε) (Ra := C64 * RR) (Rb := Cs64 * (T * ε) * RR) (A1 := C9) (B1 := Cs9 * (T * ε))
    hRa hRb hA1 hB1
  have hnum : Cs9 * (T * ε) * (C64 * RR) + C9 * (Cs64 * (T * ε) * RR) + ε * C9 * (C64 * RR)
      = ε * Kc := by
    rw [hKc]; ring
  have hmeas_int : Measurable (fun p : Phase × Phase =>
      (v1 p.1 * u2 p.2 + u1 p.1 * v2 p.2 + ε * (u1 p.1 * u2 p.2)) * κ p.1 p.2) :=
    (((hv1m.comp measurable_fst).mul (hu2m.comp measurable_snd)).add
      ((hu1m.comp measurable_fst).mul (hv2m.comp measurable_snd))).add
      (measurable_const.mul ((hu1m.comp measurable_fst).mul (hu2m.comp measurable_snd)))
      |>.mul hκm
  have hM : ENNReal.ofReal (W * Cψ) * (ε * Kc) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by
      rw [hε]; exact ENNReal.ofReal_ne_top) hKc_ne)
  have hmain : ∫⁻ p, ENNReal.ofReal |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2| ∂(μ.prod μ)
      ≤ ENNReal.ofReal (W * Cψ) * (ε * Kc) := by
    calc ∫⁻ p, ENNReal.ofReal |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2| ∂(μ.prod μ)
        ≤ ∫⁻ p, ENNReal.ofReal (W * Cψ) *
            ((v1 p.1 * u2 p.2 + u1 p.1 * v2 p.2 + ε * (u1 p.1 * u2 p.2)) * κ p.1 p.2) ∂(μ.prod μ) :=
          lintegral_mono fun p => hpt p.1 p.2
      _ = ENNReal.ofReal (W * Cψ) * ∫⁻ p, (v1 p.1 * u2 p.2 + u1 p.1 * v2 p.2
            + ε * (u1 p.1 * u2 p.2)) * κ p.1 p.2 ∂(μ.prod μ) :=
          lintegral_const_mul _ hmeas_int
      _ ≤ ENNReal.ofReal (W * Cψ) * (Cs9 * (T * ε) * (C64 * RR) + C9 * (Cs64 * (T * ε) * RR)
            + ε * C9 * (C64 * RR)) := mul_le_mul' le_rfl hhb
      _ = ENNReal.ofReal (W * Cψ) * (ε * Kc) := by rw [hnum]
  have hmabs : Measurable (fun p : Phase × Phase =>
      |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2|) :=
    continuous_abs.measurable.comp hm
  obtain ⟨hI, hbd⟩ := be_integral_le_of_lintegral (μ := μ.prod μ)
    (G := fun p : Phase × Phase => |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2|)
    (fun p => abs_nonneg _) hmabs.aestronglyMeasurable hM hmain
  refine ⟨?_, ?_⟩
  · exact (integrable_norm_iff hm.aestronglyMeasurable).1
      (by simpa only [Real.norm_eq_abs] using hI)
  · calc ∫ p, |Q p.1 p.2 * linearisedKernel α (F N) s p.1 p.2| ∂(μ.prod μ)
        ≤ (ENNReal.ofReal (W * Cψ) * (ε * Kc)).toReal := hbd
      _ = Cψ * Kc.toReal * W * (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hW hCψ),
            hε, ENNReal.toReal_ofReal (by positivity)]
          ring

end RieszChaos.ProofsB
