module

public import ChaosF.Section2.Proofs.ImpUnionAll

/-! # Part F, Section 2: one event for all dyadic pieces and the near field (file ImpAll)

`iv_all`: for a step `a → b` of length at most `N^(-δh)`, one measurable event `G` of failure at most
`exp(-a₀ p)` (with `p = likelihoodScale N`) on which every dyadic piece `(m,k)` satisfies `iu_Good`, and the
near-field conclusion of `in_near` holds with a removed set `R`.  Helper prefix `ia_`.  The exponent of the
logarithm in the conclusion is `K + 1` (`K` from `omit_rows`), because the card bound of `in_near` carries
`J + 1 ≈ log N` extra factors. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-- Finite intersection of events: one measurable set inside all of them, with failure at most the sum. -/
lemma ia_fin_inter {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*} (I : Finset ι)
    (G : ι → Set X) (hG : ∀ i, MeasurableSet (G i)) :
    ∃ H : Set X, MeasurableSet H ∧ (∀ x ∈ H, ∀ i ∈ I, x ∈ G i) ∧ μ Hᶜ ≤ ∑ i ∈ I, μ (G i)ᶜ := by
  refine ⟨⋂ i ∈ I, G i, Finset.measurableSet_biInter I (fun i _ => hG i), ?_, ?_⟩
  · intro x hx i hi
    exact Set.mem_iInter₂.1 hx i hi
  · rw [Set.compl_iInter₂]
    exact measure_biUnion_finset_le I (fun i => (G i)ᶜ)

/-- `uIoc` of the sorted endpoints is the same interval. -/
lemma ia_uIoc_minmax (a b : ℝ) : uIoc (min a b) (max a b) = uIoc a b := by
  unfold Set.uIoc
  rw [min_eq_left (min_le_max (a := a) (b := b)), max_eq_right (min_le_max (a := a) (b := b))]

/-- Monotonicity in the constant of a bound `x ≤ Λ s l`. -/
lemma ia_mono {x s l Λp Λ : ℝ} (h : x ≤ Λp * s * l) (hΛ : Λp ≤ Λ) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    x ≤ Λ * s * l :=
  le_trans h (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ hs) hl)

/-- The near constants: `4 C L^K h (r + 22 q/X) ≤ Λ L^(K+1) h (r + q/X)` for `Λ ≥ 88 C`. -/
lemma ia_near_form {C Λ L h r q X : ℝ} {K : ℕ} (hC : 0 ≤ C) (hΛ : 88 * C ≤ Λ) (hL : 1 ≤ L)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hq : 0 ≤ q) (hX : 0 < X) :
    4 * (C * L ^ K) * (h * (r + 22 * q / X)) ≤ Λ * L ^ (K + 1) * (h * (r + q / X)) := by
  have hZ : 0 ≤ L ^ K := pow_nonneg (by linarith) K
  have hLK : L ^ K ≤ L ^ (K + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right hZ hL
  have hY : 0 ≤ h * (r + q / X) := mul_nonneg hh (add_nonneg hr (div_nonneg hq hX.le))
  have hT : h * (r + 22 * q / X) ≤ 22 * (h * (r + q / X)) := by
    have e1 : h * (r + 22 * q / X) = h * r + 22 * (h * (q / X)) := by ring
    have e2 : 22 * (h * (r + q / X)) = 22 * (h * r) + 22 * (h * (q / X)) := by ring
    have : h * r ≤ 22 * (h * r) := by nlinarith [mul_nonneg hh hr]
    linarith
  calc 4 * (C * L ^ K) * (h * (r + 22 * q / X)) ≤ 4 * (C * L ^ K) * (22 * (h * (r + q / X))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 88 * C * L ^ K * (h * (r + q / X)) := by ring
    _ ≤ Λ * L ^ K * (h * (r + q / X)) := by
        apply mul_le_mul_of_nonneg_right _ hY
        exact mul_le_mul_of_nonneg_right hΛ hZ
    _ ≤ Λ * L ^ (K + 1) * (h * (r + q / X)) := by
        apply mul_le_mul_of_nonneg_right _ hY
        exact mul_le_mul_of_nonneg_left hLK (by linarith)

/-- The card bound of the near field: `2 (J+1) C p L^K ≤ Λ p L^(K+1)` when `J + 1 ≤ 6 L` and `12 C ≤ Λ`. -/
lemma ia_card_form {J L C p Λ : ℝ} {K : ℕ} (hJ : J + 1 ≤ 6 * L) (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : 0 ≤ p)
    (hΛ : 12 * C ≤ Λ) (hJ0 : 0 ≤ J) :
    2 * (J + 1) * C * p * L ^ K ≤ Λ * L ^ (K + 1) * p := by
  have hZ : 0 ≤ L ^ K := pow_nonneg hL K
  have h1 : 2 * (J + 1) * C * p * L ^ K ≤ 2 * (6 * L) * C * p * L ^ K := by
    have : 0 ≤ 2 * C * p * L ^ K := by positivity
    nlinarith
  have h2 : 2 * (6 * L) * C * p * L ^ K = 12 * C * p * L ^ (K + 1) := by ring
  have h3 : 12 * C * p * L ^ (K + 1) ≤ Λ * L ^ (K + 1) * p := by
    have : 0 ≤ p * L ^ (K + 1) := by positivity
    nlinarith
  linarith

/-- The failure budget: `(32 card + J1) exp(-A p) ≤ exp(-a₀ p)` for `A ≥ a₀ + 2`, `22 log N ≤ p`. -/
lemma ia_budget {N : ℕ} {a₀ A p card J1 : ℝ} (hN : 65 ≤ (N : ℝ)) (hp : 22 * Real.log N ≤ p)
    (hA : a₀ + 2 ≤ A) (hp0 : 0 ≤ p) (hc : card ≤ 2 * (N : ℝ) ^ 21) (hc0 : 0 ≤ card)
    (hJ1 : J1 ≤ N) (hJ0 : 0 ≤ J1) :
    card * (32 * Real.exp (-(A * p))) + J1 * Real.exp (-(A * p)) ≤ Real.exp (-(a₀ * p)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hNpow : (N : ℝ) ^ 22 ≤ Real.exp p := by
    have h1 : (N : ℝ) ^ 22 = Real.exp (22 * Real.log N) := by
      rw [show (22 : ℝ) * Real.log N = ((22 : ℕ) : ℝ) * Real.log N by norm_num, Real.exp_nat_mul,
        Real.exp_log hN0]
    rw [h1]
    exact Real.exp_le_exp.2 hp
  have hX : 32 * card + J1 ≤ (N : ℝ) ^ 22 := by
    have hN21 : (N : ℝ) ≤ (N : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h22 : (N : ℝ) ^ 22 = (N : ℝ) * (N : ℝ) ^ 21 := by ring
    have hpos : 0 ≤ (N : ℝ) ^ 21 := by positivity
    rw [h22]
    nlinarith
  have hX2 : 32 * card + J1 ≤ Real.exp (2 * p) :=
    hX.trans (hNpow.trans (Real.exp_le_exp.2 (by linarith)))
  have hE : Real.exp (-(A * p)) ≤ Real.exp (-((a₀ + 2) * p)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsplit : Real.exp (2 * p) * Real.exp (-((a₀ + 2) * p)) = Real.exp (-(a₀ * p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hEnn : 0 ≤ Real.exp (-(A * p)) := (Real.exp_pos _).le
  calc card * (32 * Real.exp (-(A * p))) + J1 * Real.exp (-(A * p))
      = (32 * card + J1) * Real.exp (-(A * p)) := by ring
    _ ≤ Real.exp (2 * p) * Real.exp (-(A * p)) := mul_le_mul_of_nonneg_right hX2 hEnn
    _ ≤ Real.exp (2 * p) * Real.exp (-((a₀ + 2) * p)) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ = Real.exp (-(a₀ * p)) := hsplit

/-- **All dyadic pieces and the near field on one event.** -/
theorem iv_all {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} (hCf : 0 < Cf)
    {δd δh : ℝ} (hexp : ExteriorExponents (100315 * eta) δd δh) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ β : ℝ, BetaRange β →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, a ≠ b →
      |b - a| ≤ (N : ℝ) ^ (-δh) → ∀ Sf : Finset (Fin N), ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-(a₀ * likelihoodScale N))) ∧
        ∀ Z ∈ G, (∀ m, 1 ≤ m → m ≤ iu_n N → ∀ k < 2 ^ m,
            iu_Good χ ζ β δd δh f φ a b Sf Λ m k Z) ∧
          ∃ R : Finset (Fin N), (R.card : ℝ) ≤ Λ * logScale N ^ K * likelihoodScale N ∧
            ∀ i ∉ R, ∑ k ∈ univ.filter (fun k => k ≠ i),
              ∫ u in uIoc a b, charge N * ‖outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))
                  ((φ u a (Z i)).1 - (φ u a (Z k)).1) -
                outForce χ ζ (coreRadius β N) (iv_r N) ((φ u a (Z i)).1 - (φ u a (Z k)).1)‖ ≤
              Λ * logScale N ^ K * ((N : ℝ) ^ (-δh) * (iv_r N + charge N / ((N : ℝ) ^ (-δd)) ^ 2)) := by
  classical
  have hθ : (0 : ℝ) < 100315 * eta := hexp.theta_pos
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 7 / 10 - δd := ⟨_, rfl⟩
  have hg : 0 < g := by rw [hgdef]; linarith [hexp.core]
  obtain ⟨A, hA1, hA6, hAa⟩ : ∃ A : ℝ, 1 ≤ A ∧ 6 ^ (100315 * eta) / (100315 * eta) ≤ A ∧
      a₀ + 2 ≤ A :=
    ⟨max (a₀ + 2) (6 ^ (100315 * eta) / (100315 * eta)),
      le_trans (by linarith) (le_max_left _ _), le_max_right _ _, le_max_left _ _⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨Λp, hΛp, N₀p, hP⟩ := iv_piece (T := T) (pad := pad) (cf := cf) hχ hζ hCf hexp hA1 hA6
  have hB : 0 < 64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1 := by
    have h1 : 0 ≤ RepulsiveChaos.rhoBound Cf cf := by
      unfold RepulsiveChaos.rhoBound
      exact mul_nonneg hCf.le (integral_nonneg fun v => (Real.exp_pos _).le)
    have h2 : 0 ≤ RepulsiveChaos.ballVol := by
      unfold RepulsiveChaos.ballVol
      exact measureReal_nonneg
    nlinarith [mul_nonneg h1 h2]
  obtain ⟨Co, hCo, K, N₀o, hOm⟩ := RepulsiveChaos.omit_rows (α := Phase) (100315 * eta) A
    (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1) 0 hθ hA0 hB
  obtain ⟨Mn, hMn⟩ := iu_numeric (100315 * eta) hθ
  obtain ⟨Mg, hMg0, hMg⟩ : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x : ℝ, Mg ≤ x → 16 ≤ x ^ g := by
    refine ⟨(16 : ℝ) ^ (1 / g), Real.rpow_nonneg (by norm_num) _, fun x hx => ?_⟩
    have h16 : ((16 : ℝ) ^ (1 / g)) ^ g = 16 := by
      rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hg.ne', Real.rpow_one]
    calc (16 : ℝ) = ((16 : ℝ) ^ (1 / g)) ^ g := h16.symm
      _ ≤ x ^ g := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx hg.le
  obtain ⟨Λ, hΛ1, hΛp', hΛC⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ Λp ≤ Λ ∧ 88 * Co ≤ Λ :=
    ⟨max (max 1 Λp) (88 * Co), le_trans (le_max_left 1 Λp) (le_max_left _ _),
      le_trans (le_max_right 1 Λp) (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨N₀, hN₀def⟩ : ∃ N₀ : ℕ, N₀ = ⌈Mn⌉₊ + ⌈Mg⌉₊ + N₀p + N₀o + 2 := ⟨_, rfl⟩
  refine ⟨Λ, hΛ1, K + 1, N₀, ?_⟩
  intro f hf φ hφ β hβ N hN hN2 a ha b hb hab hlen Sf
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hMnN : Mn ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil Mn) (by exact_mod_cast (show ⌈Mn⌉₊ ≤ N by omega))
  have hMgN : Mg ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil Mg) (by exact_mod_cast (show ⌈Mg⌉₊ ≤ N by omega))
  have hN0pN : N₀p ≤ N := by omega
  have hN0oN : N₀o ≤ N := by omega
  obtain ⟨hp22, hlb20, h65⟩ := hMn (N : ℝ) hMnN
  have hgN : 16 ≤ (N : ℝ) ^ g := hMg (N : ℝ) hMgN
  obtain ⟨hpow_lo, hpow_hi⟩ := iu_pow_bounds (show 1 ≤ N by omega)
  have hlb0 : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
  have hlb1 : 1 ≤ Real.logb 2 N := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hN0).2 hN2R
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hnlt : ((iu_n N : ℕ) : ℝ) < 20 * Real.logb 2 N + 1 := by
    unfold iu_n
    exact Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlb0)
  have hnN : ((iu_n N : ℕ) : ℝ) ≤ N := by linarith
  have hLdef : logScale N = Real.log (2 * N) := rfl
  have hL1 : 1 ≤ logScale N := by
    have he : Real.exp 1 ≤ 2 * (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [hLdef]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * N) := Real.log_le_log (Real.exp_pos 1) he
  -- the radii
  obtain ⟨hd, hdr, hr0, hr1⟩ := iu_dr hexp hN2
  have hεpos : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hβ1 : 7 / 10 ≤ β := hβ.1
  have hεd : coreRadius β N ≤ (N : ℝ) ^ (-δd) / 16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    unfold coreRadius
    calc (N : ℝ) ^ (-β) * 16 ≤ (N : ℝ) ^ g * (N : ℝ) ^ (-β) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgN (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (g + -β) := (Real.rpow_add hN0 _ _).symm
      _ ≤ (N : ℝ) ^ (-δd) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hεr : coreRadius β N ≤ iv_r N / 16 := by linarith
  have hh : 0 < (N : ℝ) ^ (-δh) := Real.rpow_pos_of_pos hN0 _
  have hq : 0 ≤ charge N := by rw [iv_charge]; positivity
  have hNq : (N : ℝ) * charge N = 1 := by
    rw [iv_charge]; exact mul_inv_cancel₀ hN0.ne'
  have hpad : 0 < pad := hf.pad_pos
  have hcmin : min a b ∈ Icc (0 : ℝ) T := (iu_minmax_mem ha hb).1
  have hcmax : max a b ∈ Icc (0 : ℝ) T := (iu_minmax_mem ha hb).2
  -- the near field index J
  have hJ1 : iv_r N / 4 ≤ in_y ((N : ℝ) ^ (-δd)) (⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊) := by
    obtain ⟨hJa, _⟩ := iu_J hd hdr
    unfold in_y
    linarith
  have hJ2 : (2 : ℝ) ^ (⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊) * (N : ℝ) ^ (-δd) ≤ 2 * iv_r N :=
    (iu_J hd hdr).2
  have hrd1 : 1 ≤ iv_r N / (N : ℝ) ^ (-δd) := (one_le_div hd).2 hdr
  have hlogJ0 : 0 ≤ Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd)) := Real.logb_nonneg (by norm_num) hrd1
  have hJup : ((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) <
      Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd)) + 1 := Nat.ceil_lt_add_one hlogJ0
  have hrdN : iv_r N / (N : ℝ) ^ (-δd) ≤ N := by
    rw [div_le_iff₀ hd]
    have h1 : (N : ℝ) ^ (0 : ℝ) ≤ (N : ℝ) ^ (1 - δd) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hexp.core])
    have h2 : (N : ℝ) ^ (1 - δd) = (N : ℝ) * (N : ℝ) ^ (-δd) := by
      rw [show 1 - δd = 1 + -δd by ring, Real.rpow_add hN0, Real.rpow_one]
    rw [Real.rpow_zero] at h1
    linarith [hr1]
  have hlogbN : Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd)) ≤ Real.logb 2 N :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos hr0 hd) hN0).2 hrdN
  have hJN : ((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
    linarith
  have hJL : ((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) + 1 ≤ 6 * logScale N := by
    have hlbl : Real.logb 2 N ≤ 2 * Real.log N := by
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have := Real.log_two_gt_d9
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    have hlogle : Real.log N ≤ logScale N := by
      rw [hLdef]; exact Real.log_le_log hN0 (by linarith)
    linarith
  -- the near field event (in_near for the whole step)
  have hnear := in_near hχ hζ hCf hf hφ hCo
    (show in_OmitProp (100315 * eta) A (64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol + 1)
      Co K N₀o from hOm)
    hN0oN hN2 hεpos hd hdr hεd hεr hh hq hNq (iv_mem hpad ha) (iv_mem hpad hcmin)
    (iv_mem hpad hcmax) (by rw [iu_max_sub_min, abs_abs, abs_sub_comm]; exact hlen)
    (⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊) hJ1 hJ2
  obtain ⟨Gn, hGnm, hGnb, hGnZ⟩ := hnear
  -- one piece event for each index (m,k); `univ` when `k ≥ 2^m`
  have hpc : ∀ p : ℕ × ℕ, ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤
        ENNReal.ofReal (32 * Real.exp (-(A * likelihoodScale N))) ∧
      (p.2 < 2 ^ p.1 → ∀ Z ∈ G, iu_Good χ ζ β δd δh f φ a b Sf Λ p.1 p.2 Z) := by
    intro p
    by_cases hk : p.2 < 2 ^ p.1
    · have hw0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p.1 := by positivity
      have hwk : ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 ≤ 1 := iu_w_le hk
      have hkw : ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 = (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 +
          (1 / 2 : ℝ) ^ p.1 := by ring
      have hx : a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a) ∈ Icc (0 : ℝ) T := by
        rw [show a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a) =
          a + ((p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1) * (b - a) by ring]
        exact iu_pt_mem ha hb (by positivity) (by linarith)
      have hy : a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a) ∈ Icc (0 : ℝ) T := by
        rw [show a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a) =
          a + (((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1) * (b - a) by ring]
        exact iu_pt_mem ha hb (by positivity) hwk
      have hmm := iu_minmax_mem hx hy
      have hlen_pos : 0 < max (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) -
          min (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) := by
        rw [iu_len]
        exact mul_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 hab.symm))
      have hcl : max (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) -
          min (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) ≤ (N : ℝ) ^ (-δh) := by
        rw [iu_len]
        have hm1 : (1 / 2 : ℝ) ^ p.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (1 / 2 : ℝ) ^ p.1 * |b - a| ≤ 1 * |b - a| :=
              mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
          _ = |b - a| := one_mul _
          _ ≤ (N : ℝ) ^ (-δh) := hlen
      obtain ⟨G₀, hG₀m, hG₀b, hG₀Z⟩ := hP f hf φ hφ β hβ N hN0pN hN2 (a := a) (b := b)
        (c := min (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)))
        (e := max (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)))
        ha hb hmm.1 hmm.2 (by linarith) hcl Sf
      refine ⟨G₀, hG₀m, hG₀b, fun _ Z hZ => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG₀Z Z hZ
      have hsd : (0 : ℝ) ≤ likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 :=
        div_nonneg (mul_nonneg (by unfold likelihoodScale; positivity) hq) (sq_nonneg _)
      have hsL : (0 : ℝ) ≤ logScale N ^ 3 := pow_nonneg (by linarith) 3
      have hsr : (0 : ℝ) ≤ iv_r N := hr0.le
      have hlen0 : (0 : ℝ) ≤ max (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) -
          min (a + (p.2 : ℝ) * (1 / 2 : ℝ) ^ p.1 * (b - a))
          (a + ((p.2 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1 * (b - a)) := hlen_pos.le
      unfold iu_Good
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [iu_norm_id, ← iu_len a b p.1 p.2]
        exact ia_mono (h1 i) hΛp' hsd hlen0
      · simp only [iu_norm_id]
        rw [← iu_len a b p.1 p.2]
        exact ia_mono h2 hΛp' hsL hlen0
      · intro i
        rw [iu_norm_id, ← iu_len a b p.1 p.2]
        exact ia_mono (h3 i) hΛp' hsr hlen0
      · intro i
        rw [iu_norm_id, ← iu_len a b p.1 p.2]
        exact ia_mono (h4 i) hΛp' hsd hlen0
      · simp only [iu_norm_id]
        rw [← iu_len a b p.1 p.2]
        exact ia_mono h5 hΛp' hsL hlen0
      · intro i
        rw [iu_norm_id, ← iu_len a b p.1 p.2]
        exact ia_mono (h6 i) hΛp' hsr hlen0
    · refine ⟨Set.univ, MeasurableSet.univ, by simp, fun h => absurd h hk⟩
  choose G hGm hGb hGZ using hpc
  set I : Finset (ℕ × ℕ) := Finset.Icc 1 (iu_n N) ×ˢ Finset.range (2 ^ iu_n N) with hIdef
  obtain ⟨H, hHm, hHZ, hHb⟩ := ia_fin_inter (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a))
    I G hGm
  have hIcard : ((I.card : ℕ) : ℝ) = (iu_n N : ℝ) * 2 ^ iu_n N := by
    rw [hIdef, Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
    push_cast; ring
  have hexpeq : -A * (N : ℝ) ^ (100315 * eta) = -(A * likelihoodScale N) := by
    unfold likelihoodScale; ring
  rw [hexpeq] at hGnb
  have hcard : ((I.card : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 21 := by
    rw [hIcard]
    calc (iu_n N : ℝ) * 2 ^ iu_n N ≤ (N : ℝ) * (2 * (N : ℝ) ^ 20) :=
          mul_le_mul hnN hpow_hi (by positivity) (by positivity)
      _ = 2 * (N : ℝ) ^ 21 := by ring
  have hcard0 : (0 : ℝ) ≤ ((I.card : ℕ) : ℝ) := by positivity
  have hp0 : (0 : ℝ) ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hbud := ia_budget (N := N) (a₀ := a₀) (A := A) (p := likelihoodScale N)
    (card := ((I.card : ℕ) : ℝ)) (J1 := ((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) + 1)
    h65 hp22 hAa hp0 hcard hcard0 hJN (by positivity)
  have hsumI : ∑ p ∈ I, Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) (G p)ᶜ ≤
      ∑ p ∈ I, ENNReal.ofReal (32 * Real.exp (-(A * likelihoodScale N))) :=
    Finset.sum_le_sum (fun p _ => hGb p)
  rw [Finset.sum_const, nsmul_eq_mul] at hsumI
  refine ⟨H ∩ Gn, hHm.inter hGnm, ?_, ?_⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    calc Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Hᶜ +
          Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gnᶜ
        ≤ ((I.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal (32 * Real.exp (-(A * likelihoodScale N))) +
          ENNReal.ofReal ((((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) + 1) *
            Real.exp (-(A * likelihoodScale N))) :=
          add_le_add (hHb.trans hsumI) hGnb
      _ = ENNReal.ofReal (((I.card : ℕ) : ℝ) * (32 * Real.exp (-(A * likelihoodScale N))) +
          (((⌈Real.logb 2 (iv_r N / (N : ℝ) ^ (-δd))⌉₊ : ℕ) : ℝ) + 1) *
            Real.exp (-(A * likelihoodScale N))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp (-(a₀ * likelihoodScale N))) := ENNReal.ofReal_le_ofReal (by
          have := hbud
          linarith)
  · intro Z hZ
    have hZH : Z ∈ H := hZ.1
    obtain ⟨R, hRc, hRs⟩ := hGnZ Z hZ.2
    refine ⟨fun m hm1 hmn k hk => ?_, R, ?_, ?_⟩
    · have hmem : (m, k) ∈ I := by
        rw [hIdef, Finset.mem_product]
        exact ⟨Finset.mem_Icc.2 ⟨hm1, hmn⟩, Finset.mem_range.2
          (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hmn))⟩
      exact (hGZ (m, k) hk Z (hHZ Z hZH (m, k) hmem))
    · refine le_trans hRc (ia_card_form (C := Co) (Λ := Λ) (L := logScale N)
        (p := (N : ℝ) ^ (100315 * eta)) hJL hCo.le (by linarith) (by positivity)
        (by linarith) (by positivity))
    · intro i hi
      have hS := hRs i hi
      simp only [ia_uIoc_minmax] at hS
      exact hS.trans (ia_near_form hCo.le hΛC hL1 hh.le hr0.le hq (by positivity))


end ChaosF.Proofs
