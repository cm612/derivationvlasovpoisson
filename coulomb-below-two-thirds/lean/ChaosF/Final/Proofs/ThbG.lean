module

public import ChaosF.Final.Proofs.ThbF

/-! # Thermal part, B3 (3/3): the upper tail `P(B_t^N > C_a p) <= exp(-a p)`.

Moments of order `s = 2(a+1)p`, `p = likelihoodScale N = N^{0.100315}`, of the normalised core sum, via
`thb_B_glz_tail`.  The constant `Ca` depends only on `a` and on the uniform constants (`Cg`, the row bound `K`
of `thb_row_L2`, `g0 = int_0^infty g`); `N0` depends only on `a`, uniformly in `beta` in `BetaRange`
(because `p N^{beta-1} -> 0`, i.e. `p q / eps -> 0`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- Real-variable core of the moment bound: the GLZ numerator divided by `Ca p` is at most `1/2`. -/
lemma thb_base_le {Cg a K g0 p b N s : ℝ} (hCg : 0 < Cg) (ha : 0 < a) (hg0 : 0 ≤ g0) (hb : 0 ≤ b)
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hs : s = 2 * (a + 1) * p) (hsN : s ≤ N) (hsb : s * b / N ≤ 1) :
    0 ≤ Cg * (Real.sqrt s * Real.sqrt K + s * (|K| + 1) + s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
        s ^ 2 / N * (4 * (g0 * b))) / ((4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1)) * p) ∧
    Cg * (Real.sqrt s * Real.sqrt K + s * (|K| + 1) + s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
        s ^ 2 / N * (4 * (g0 * b))) / ((4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1)) * p) ≤
      1 / 2 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : 0 < p := by linarith
  have hs2 : 2 ≤ s := by rw [hs]; nlinarith
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hKa : 0 ≤ |K| + 1 := by positivity
  have hMc : 0 < 2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1 := by linarith
  have hsq : Real.sqrt s ≤ s := by nlinarith [Real.sq_sqrt hs0, Real.sqrt_nonneg s]
  have hsqN : Real.sqrt s ≤ Real.sqrt N := Real.sqrt_le_sqrt hsN
  have hpow : s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have T3 : s ^ (3 / 2 : ℝ) / Real.sqrt N ≤ s := by
    rw [hpow, div_le_iff₀ hsN0]
    nlinarith [Real.sqrt_nonneg s]
  have h1 : Real.sqrt s * Real.sqrt K ≤ s * Real.sqrt K := mul_le_mul_of_nonneg_right hsq hK0
  have h3 : s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K ≤ s * Real.sqrt K :=
    mul_le_mul_of_nonneg_right T3 hK0
  have h4 : s ^ 2 / N * (4 * (g0 * b)) = 4 * g0 * (s * b / N) * s := by ring
  have h4' : 4 * g0 * (s * b / N) * s ≤ 4 * g0 * s := by
    have hx : 0 ≤ 4 * g0 * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsb hx]
  have hnum : Real.sqrt s * Real.sqrt K + s * (|K| + 1) + s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
      s ^ 2 / N * (4 * (g0 * b)) ≤ s * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) := by
    rw [h4]
    nlinarith
  have hnn : 0 ≤ Real.sqrt s * Real.sqrt K + s * (|K| + 1) + s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
      s ^ 2 / N * (4 * (g0 * b)) := by
    have : 0 ≤ s ^ 2 / N * (4 * (g0 * b)) := by
      have := mul_nonneg hg0 hb
      positivity
    have h5 : 0 ≤ s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg hs0 _) hsN0.le) hK0
    have h6 : 0 ≤ Real.sqrt s * Real.sqrt K := mul_nonneg (Real.sqrt_nonneg s) hK0
    have h7 : 0 ≤ s * (|K| + 1) := mul_nonneg hs0 hKa
    linarith
  have hden : 0 < (4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1)) * p := by
    apply mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hCg) hMc) (by linarith)) hp0
  constructor
  · exact div_nonneg (mul_nonneg hCg.le hnn) hden.le
  · have hnum2 : Cg * (Real.sqrt s * Real.sqrt K + s * (|K| + 1) + s ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt K +
        s ^ 2 / N * (4 * (g0 * b))) ≤ Cg * (s * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1)) :=
      mul_le_mul_of_nonneg_left hnum hCg.le
    calc _ ≤ Cg * (s * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1)) / ((4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1)) * p) :=
          div_le_div_of_nonneg_right hnum2 hden.le
      _ = 1 / 2 := by
          rw [hs]
          have hCg' : Cg ≠ 0 := hCg.ne'
          have hMc' : (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) ≠ 0 := hMc.ne'
          have ha' : a + 1 ≠ 0 := by linarith
          have hp' : p ≠ 0 := hp0.ne'
          field_simp
          ring

/-- `N^e <= 1/c` eventually, for `e < 0`: an explicit threshold `N0 >= 1`. -/
lemma thb_exp_small {c e : ℝ} (hc : 0 < c) (he : e < 0) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → c * (N : ℝ) ^ e ≤ 1 := by
  have h := tendsto_rpow_neg_atTop (show 0 < -e by linarith)
  simp only [neg_neg] at h
  have h2 := h.comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ e < 1 / c :=
    h2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 h3
  refine ⟨max N1 1, le_max_right _ _, fun N hN => ?_⟩
  have hle := (hN1 N (le_trans (le_max_left _ _) hN)).le
  have hc' : c * (N : ℝ) ^ e ≤ c * (1 / c) := mul_le_mul_of_nonneg_left hle hc.le
  rwa [mul_one_div_cancel hc.ne'] at hc'

/-- B3 (upper tail, `I:coretails`): for every `a > 0` there are `Ca` and `N0`, independent of the density `f`,
such that `P(B_t^N > Ca p) <= exp(-a p)`, `p = likelihoodScale N`, for `N >= N0`, `beta` in `BetaRange`, `t` in `[0,T]`. -/
theorem thb_upper_tail_bound {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, ∃ N0 : ℕ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ N : ℕ, N0 ≤ N → ∀ β : ℝ, BetaRange β → ∀ t ∈ Icc (0 : ℝ) T,
      (productLaw f t N {Z : Config N | Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f t Z}).toReal
        ≤ Real.exp (-(a * likelihoodScale N)) := by
  intro a ha
  obtain ⟨Cg, hCg, hG⟩ := thb_B_glz_tail (T := T) (pad := pad) (C := C) (c := c)
  obtain ⟨K, hK⟩ := thb_row_L2 (T := T) (pad := pad) (C := C) (c := c) hζ
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℝ, g0 = ∫ r in Ioi (0 : ℝ), coreProfile ζ r := ⟨_, rfl⟩
  have hg0nn : 0 ≤ g0 := by rw [hg0]; exact thb_tail_nonneg hζ le_rfl
  obtain ⟨N0, hN0, hsmall⟩ :=
    thb_exp_small (c := 2 * (a + 1)) (e := -(160685 / 1000000 : ℝ)) (by positivity) (by norm_num)
  have hMc : 0 < 2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1 := by
    have := Real.sqrt_nonneg K
    have := abs_nonneg K
    linarith
  refine ⟨4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1), N0, fun f hf N hN β hβ t ht => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0.trans hN
  have hN0pos : (0 : ℝ) < N := by linarith
  have hNne : (N : ℝ) ≠ 0 := hN0pos.ne'
  have hsm : 2 * (a + 1) * (N : ℝ) ^ (-(160685 / 1000000 : ℝ)) ≤ 1 := hsmall N hN
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by unfold eta; norm_num)
  have hp0 : 0 < likelihoodScale N := by linarith
  have hs0 : 0 ≤ 2 * (a + 1) * likelihoodScale N := by nlinarith
  have hs2 : 2 ≤ 2 * (a + 1) * likelihoodScale N := by nlinarith
  have hb1 : 1 ≤ (N : ℝ) ^ β := Real.one_le_rpow hN1 (by linarith [hβ.1])
  have hb0 : 0 ≤ (N : ℝ) ^ β := Real.rpow_nonneg hN0pos.le _
  have hpb : likelihoodScale N * (N : ℝ) ^ β / N = (N : ℝ) ^ (100315 * eta + β - 1) := by
    unfold likelihoodScale
    rw [Real.rpow_sub_one hNne, Real.rpow_add hN0pos]
  have hexp : 100315 * eta + β - 1 ≤ -(160685 / 1000000 : ℝ) := by
    unfold eta
    linarith [hβ.2]
  have hpbN : likelihoodScale N * (N : ℝ) ^ β / N ≤ (N : ℝ) ^ (-(160685 / 1000000 : ℝ)) := by
    rw [hpb]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hpN : likelihoodScale N / N ≤ (N : ℝ) ^ (-(160685 / 1000000 : ℝ)) := by
    refine le_trans ?_ hpbN
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hp0.le hb1) hN0pos.le
  have hsN : 2 * (a + 1) * likelihoodScale N ≤ N := by
    have hp1' : likelihoodScale N ≤ (N : ℝ) ^ (-(160685 / 1000000 : ℝ)) * N := (div_le_iff₀ hN0pos).1 hpN
    calc 2 * (a + 1) * likelihoodScale N
        ≤ 2 * (a + 1) * ((N : ℝ) ^ (-(160685 / 1000000 : ℝ)) * N) :=
          mul_le_mul_of_nonneg_left hp1' (by linarith)
      _ = (2 * (a + 1) * (N : ℝ) ^ (-(160685 / 1000000 : ℝ))) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hsm hN0pos.le
      _ = N := one_mul _
  have hsb : 2 * (a + 1) * likelihoodScale N * (N : ℝ) ^ β / N ≤ 1 := by
    have e : 2 * (a + 1) * likelihoodScale N * (N : ℝ) ^ β / N =
        2 * (a + 1) * (likelihoodScale N * (N : ℝ) ^ β / N) := by ring
    rw [e]
    calc 2 * (a + 1) * (likelihoodScale N * (N : ℝ) ^ β / N)
        ≤ 2 * (a + 1) * (N : ℝ) ^ (-(160685 / 1000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpbN (by linarith)
      _ ≤ 1 := hsm
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0pos _
  have hε1 : coreRadius β N ≤ 1 := by
    unfold coreRadius
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hβ.1])
  have hεb : g0 / coreRadius β N = g0 * (N : ℝ) ^ β := by
    unfold coreRadius
    rw [Real.rpow_neg hN0pos.le, div_inv_eq_mul]
  have ht' : t ∈ paddedWindow T pad :=
    Set.mem_Ioo.2 ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hK' := hK f hf (coreRadius β N) hε hε1 t ht'
  have hCa : 0 < 4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hCg) hMc) (by linarith)
  have hu : 0 < 4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) * likelihoodScale N :=
    mul_pos hCa hp0
  have hgl := hG f hf hζ ht' hε hK' N (le_trans hN0 hN) (2 * (a + 1) * likelihoodScale N) hs2
    (4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) * likelihoodScale N) hu
  rw [← hg0, hεb] at hgl
  obtain ⟨hX0, hX1⟩ := thb_base_le (K := K) hCg ha hg0nn hb0 hN1 hp1 rfl hsN hsb
  have hchain : ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 2 →
      X ^ (2 * (a + 1) * likelihoodScale N) ≤ Real.exp (-(a * likelihoodScale N)) := by
    intro X hX0' hX1'
    calc X ^ (2 * (a + 1) * likelihoodScale N) ≤ (1 / 2 : ℝ) ^ (2 * (a + 1) * likelihoodScale N) :=
          Real.rpow_le_rpow hX0' hX1' hs0
      _ ≤ (Real.exp (-1 / 2)) ^ (2 * (a + 1) * likelihoodScale N) :=
          Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]) hs0
      _ = Real.exp (-1 / 2 * (2 * (a + 1) * likelihoodScale N)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-(a * likelihoodScale N)) := Real.exp_le_exp.2 (by nlinarith)
  have hmeas : productLaw f t N {Z : Config N | 4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) *
      likelihoodScale N < thb_B ζ (coreRadius β N) f t Z} ≤
      productLaw f t N {Z : Config N | 4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) *
        likelihoodScale N ≤ |charge N * pairSum Finset.univ (thb_cen ζ (coreRadius β N) f t) Z|} :=
    measure_mono (fun Z hZ => by
      simp only [Set.mem_setOf_eq] at hZ ⊢
      exact le_trans hZ.le (le_abs_self _))
  have hbound : productLaw f t N {Z : Config N | 4 * Cg * (2 * Real.sqrt K + (|K| + 1) + 4 * g0 + 1) * (a + 1) *
      likelihoodScale N < thb_B ζ (coreRadius β N) f t Z} ≤
      ENNReal.ofReal (Real.exp (-(a * likelihoodScale N))) :=
    le_trans hmeas (le_trans hgl (ENNReal.ofReal_le_ofReal (hchain _ hX0 hX1)))
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hbound

end ChaosF
