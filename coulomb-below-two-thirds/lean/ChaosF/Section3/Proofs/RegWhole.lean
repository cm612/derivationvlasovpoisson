module

public import ChaosF.Section3.Proofs.RegCrossField

/-! # Part F, Section 3: the whole-time crossing bound `rx_whole` (FILE 6, prefix `rw_`, `rx_`)

`rx_whole` is item 6 of the crossing bounds: for a target `i` and `u ≤ t` before its entry, the impulse of the
regular partners on `[0,u]` is `≤ N^(-c)` times `δ₀ + 𝒜` (nonsecondary), `≤ N^(-c) min(H, d_s)` (secondary), and
`≤ N^(-c) (H + 𝒜)` in all cases. The exponents are checked by `linarith` from `section3_exponents`-type facts. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rw_eta : eta = 1 / 1000000 := rfl

lemma rw_eta_pos : 0 < eta := by rw [rw_eta]; norm_num

/-- `charge / coreRadius = N^(β-1) = sc (2 es)`. -/
lemma rw_charge_eps (β : ℝ) {n : ℕ} (hn : 1 ≤ n) : charge n / coreRadius β n = sc (2 * es β) n := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  unfold charge coreRadius sc es
  rw [show 2 * ((β - 1) / 2) = β - 1 by ring, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hx.le]
  field_simp

lemma rw_inv_sc (a : ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 / sc a n = sc (-a) n := by
  have hx : (0 : ℝ) ≤ n := by positivity
  unfold sc
  rw [Real.rpow_neg hx, one_div]

lemma rw_sc_split (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) : sc a n * sc b n = sc (a + b) n := rs_sc_mul a b n hn

lemma rw_logScale_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ logScale n := by
  unfold logScale RepulsiveChaos.logScale
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- `L^4 ≤ M sc(d)`, uniformly in `N ≥ 1`. -/
lemma rw_log_pow (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → logScale n ^ 4 ≤ M * sc d n := by
  refine ⟨2 ^ d / (d / 4) ^ 4, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ (d / 4) / (d / 4) :=
    Real.log_le_rpow_div hx (by linarith)
  have hpow : ((2 * (n : ℝ)) ^ (d / 4)) ^ 4 = (2 * (n : ℝ)) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hmul : (2 * (n : ℝ)) ^ d = 2 ^ d * sc d n := by
    unfold sc
    rw [Real.mul_rpow (by norm_num) (by positivity)]
  show Real.log (2 * (n : ℝ)) ^ 4 ≤ 2 ^ d / (d / 4) ^ 4 * sc d n
  calc Real.log (2 * (n : ℝ)) ^ 4 ≤ ((2 * (n : ℝ)) ^ (d / 4) / (d / 4)) ^ 4 :=
        pow_le_pow_left₀ hL0 hL 4
    _ = ((2 * (n : ℝ)) ^ (d / 4)) ^ 4 / (d / 4) ^ 4 := div_pow _ _ _
    _ = 2 ^ d * sc d n / (d / 4) ^ 4 := by rw [hpow, hmul]
    _ = 2 ^ d / (d / 4) ^ 4 * sc d n := by ring

/-- `L^4 sc(a) ≤ M sc(b)` whenever `a + d ≤ b`, with `M` depending only on `d`. -/
lemma rw_L4 (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → ∀ a b : ℝ, a + d ≤ b →
    logScale n ^ 4 * sc a n ≤ M * sc b n := by
  obtain ⟨M, hM, hL⟩ := rw_log_pow d hd
  refine ⟨M, hM, fun n hn a b hab => ?_⟩
  have h1 : logScale n ^ 4 * sc a n ≤ M * sc d n * sc a n :=
    mul_le_mul_of_nonneg_right (hL n hn) (rs_sc_pos a n hn).le
  have h2 : sc d n * sc a n = sc (d + a) n := rw_sc_split d a hn
  have h3 : sc (d + a) n ≤ sc b n := rg_sc_le (by linarith) n hn
  calc logScale n ^ 4 * sc a n ≤ M * sc d n * sc a n := h1
    _ = M * (sc d n * sc a n) := by ring
    _ = M * sc (d + a) n := by rw [h2]
    _ ≤ M * sc b n := mul_le_mul_of_nonneg_left h3 hM.le

lemma rw_hi_pos (D : Block N) (H : Entries N) (hN : 1 ≤ N) (t : ℝ) (i : Fin N) : 0 < H.hi D t i := by
  unfold Entries.hi
  exact lt_of_lt_of_le (rs_sc_pos _ N hN) (le_max_left _ _)

/-- `1 / 𝓗_i` is at most `1/h₀ + ê/b`, for a positive `ê`. -/
lemma rw_hi_le (D : Block N) (H : Entries N) (hN : 1 ≤ N) {t : ℝ} {i : Fin N}
    (hê : 0 < H.eHat D t i) : 1 / H.hi D t i ≤ sc (-eh0) N + H.eHat D t i * sc (-eb) N := by
  have ha : 0 < sc eh0 N := rs_sc_pos _ N hN
  have hb : 0 < sc eb N / H.eHat D t i := div_pos (rs_sc_pos _ N hN) hê
  have hsa : sc (-eh0) N = 1 / sc eh0 N := (rw_inv_sc eh0 hN).symm
  have hsb : H.eHat D t i * sc (-eb) N = H.eHat D t i / sc eb N := by
    rw [← rw_inv_sc eb hN, mul_one_div]
  rw [hsa, hsb]
  have hge : min (sc eh0 N) (sc eb N / H.eHat D t i) ≤ H.hi D t i := by
    unfold Entries.hi
    exact le_max_right _ _
  have hnn : 0 ≤ H.eHat D t i / sc eb N := div_nonneg hê.le (rs_sc_pos _ N hN).le
  have hpa : 0 ≤ 1 / sc eh0 N := by positivity
  rcases le_total (sc eh0 N) (sc eb N / H.eHat D t i) with h | h
  · have h1 : sc eh0 N ≤ H.hi D t i := (min_eq_left h) ▸ hge
    have := one_div_le_one_div_of_le ha h1
    linarith
  · have h1 : sc eb N / H.eHat D t i ≤ H.hi D t i := (min_eq_right h) ▸ hge
    have := one_div_le_one_div_of_le hb h1
    rw [one_div_div] at this
    linarith

/-- The exponent of the delta: the regular target `i` has `δ₀ i = N^e`, with the gap needed for the
impulse of the regular partners. -/
lemma rw_delta (D : Block N) (hβ : BetaRange D.β) (i : Fin N) (hk : D.kind i ≠ Cls.secondary) :
    ∃ e : ℝ, D.δ₀ i = sc e N ∧ ed0 ≤ e ∧ e ≤ eH ∧
      2 * es D.β - (if D.kind i = Cls.primary then eU else eUm) + eta ≤ e - 10 * eta := by
  obtain ⟨hb1, hb2⟩ := hβ
  by_cases hp : D.kind i = Cls.primary
  · refine ⟨ed0, ?_, le_rfl, ?_, ?_⟩
    · unfold Block.δ₀; rw [if_pos hp]
    · simp only [ed0, eH, rw_eta]; linarith
    · rw [if_pos hp]; simp only [es, ed0, eU, rw_eta]; linarith
  · refine ⟨eD lStar, ?_, ?_, ?_, ?_⟩
    · unfold Block.δ₀; rw [if_neg hp]
    · simp only [ed0, eD, eP, lStar, rw_eta]; linarith
    · simp only [eD, eP, ed0, eH, lStar, rw_eta]; linarith
    · rw [if_neg hp]; simp only [es, eUm, eU, eD, eP, ed0, lStar, rw_eta]; linarith

/-- The exponent comparisons of the item-6 bounds, uniformly for `β ∈ [7/10, 739/1000]`, with the margin `10 η`. -/
lemma rw_exps (β : ℝ) (hβ : BetaRange β) :
    2 * es β + (eH + -eh0) + eta ≤ ed0 + -(10 * eta) ∧
    2 * es β + (eH + -eb) + eta ≤ -(10 * eta) ∧
    2 * es β + -eUm + eta ≤ eH + -(10 * eta) ∧
    2 * es β + (eH + -ehs) + eta ≤ eH + -(10 * eta) ∧
    eH ≤ eds := by
  obtain ⟨hb1, hb2⟩ := hβ
  simp only [es, ed0, eH, eh0, eb, eUm, eU, eP, lStar, ehs, eds, rw_eta]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Real arithmetic of the nonsecondary bound. -/
lemma rw_real_nonsec {C₁ M₀ w δ A P5 X : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hP : 9 * C₁ * M₀ ≤ P5) (hP5 : 0 ≤ P5) (Tot : X ≤ C₁ * (M₀ * (δ * w) + 2 * (M₀ * (δ * w)) + 6 * (δ + A) * (M₀ * w))) :
    X ≤ P5 * w * (δ + A) := by
  have h1 : C₁ * (M₀ * (δ * w) + 2 * (M₀ * (δ * w)) + 6 * (δ + A) * (M₀ * w)) ≤ 9 * C₁ * M₀ * w * (δ + A) := by
    have e : 9 * C₁ * M₀ * w * (δ + A) - C₁ * (M₀ * (δ * w) + 2 * (M₀ * (δ * w)) + 6 * (δ + A) * (M₀ * w)) =
        3 * (C₁ * M₀ * w * A) := by ring
    have : 0 ≤ C₁ * M₀ * w * A := by positivity
    linarith
  have h2 : 9 * C₁ * M₀ * w * (δ + A) ≤ P5 * w * (δ + A) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hw) (by linarith)
  linarith

/-- Real arithmetic of the secondary bound. -/
lemma rw_real_sec {C₁ M₀ w E P5 X : ℝ} (hC : 0 ≤ C₁) (hM : 0 ≤ M₀) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hP : 3 * C₁ * M₀ ≤ P5) (Tot : X ≤ C₁ * (M₀ * (w * E) + 2 * (M₀ * (w * E)))) : X ≤ P5 * w * E := by
  have h1 : C₁ * (M₀ * (w * E) + 2 * (M₀ * (w * E))) ≤ 3 * C₁ * M₀ * w * E := by
    have e : 3 * C₁ * M₀ * w * E = C₁ * (M₀ * (w * E) + 2 * (M₀ * (w * E))) := by ring
    linarith
  have h2 : 3 * C₁ * M₀ * w * E ≤ P5 * w * E :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hw) hE
  linarith

/-- **Item 6 (`rx_whole`)**: the impulse of the regular partners of `i` on `[0,u]`, for `u ≤ t` before the entry of `i`. -/
theorem rx_whole (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f → D.tf < pad →
      D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → ∀ H : Entries N, H.IsHistory D →
      ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, ∀ u : ℝ, u ∈ Icc 0 t → u ≤ H.entry D i →
        (D.kind i ≠ Cls.secondary → H.crossI D 0 u i ≤ sc (-c) N * (D.δ₀ i + H.Amax D u i)) ∧
        (D.kind i = Cls.secondary → H.crossI D 0 u i ≤ sc (-c) N * min (sc eH N) (sc eds N)) ∧
        H.crossI D 0 u i ≤ sc (-c) N * (sc eH N + H.Amax D u i) := by
  obtain ⟨K, hK, hcross⟩ := rx_cross_all T pad Cf cf
  refine ⟨K, hK, fun m₀ CR hCR => ?_⟩
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := hcross m₀ CR hCR
  obtain ⟨M₀, hM₀, hL⟩ := rw_L4 eta rw_eta_pos
  obtain ⟨N₂, hN₂⟩ := rg_pow_small 0 (5 * eta) (9 * C₁ * M₀) 1 (by linarith [rw_eta_pos])
    (by positivity) one_pos
  refine ⟨5 * eta, by linarith [rw_eta_pos], max N₁ (max N₂ 2), fun f hC N hN D hD hpad hm hR H hH t hyp ht i u hu hui => ?_⟩
  rw [max_le_iff, max_le_iff] at hN
  obtain ⟨h1, h2, h3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hsN := hN₂ N h2
  have hsc0 : sc 0 N = 1 := by unfold sc; simp
  rw [hsc0, mul_one, one_mul] at hsN
  have hut : u ≤ D.tf := hu.2.trans ht
  have hD2 : u ≤ 2 * sc eH N := hut.trans hD.range.2
  have hyp_u := rb_Hyp_mono hyp hu.2
  have hcr := (hN₁ f hC N h1 D hD hpad hm hR H hH i 0 u ⟨le_refl 0, hD.range.1⟩ ⟨hu.1, hut⟩ hui hyp_u).1
  have hcrI : H.crossI D 0 u i ≤ C₁ * logScale N ^ 4 * sc (2 * es D.β) N *
      (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + u / H.hi D u i) := by
    have e := hcr
    rw [show D.ε = coreRadius D.β N from rfl, rw_charge_eps D.β hN1, sub_zero] at e
    exact e
  have hS : 0 ≤ sc (2 * es D.β) N := (rs_sc_pos _ N hN1).le
  have hL4 : 0 ≤ logScale N ^ 4 := pow_nonneg (rw_logScale_nonneg hN1) 4
  have hCS : 0 ≤ C₁ * logScale N ^ 4 * sc (2 * es D.β) N := by positivity
  have hw0 : 0 ≤ sc (-(10 * eta)) N := (rs_sc_pos _ N hN1).le
  have hw5 : sc (5 * eta) N * sc (-(10 * eta)) N = sc (-(5 * eta)) N := by
    rw [rw_sc_split _ _ hN1]; congr 1; ring
  have hP9 : 9 * C₁ * M₀ ≤ sc (5 * eta) N := by linarith [hsN]
  have hP3 : 3 * C₁ * M₀ ≤ sc (5 * eta) N := by nlinarith [hsN, hC₁, hM₀]
  have hP5 : 0 ≤ sc (5 * eta) N := (rs_sc_pos _ N hN1).le
  obtain ⟨E2, E3, E4, E5, F1⟩ := rw_exps D.β hD.beta
  -- the nonsecondary targets
  have hnon : D.kind i ≠ Cls.secondary → H.crossI D 0 u i ≤ sc (-(5 * eta)) N * (D.δ₀ i + H.Amax D u i) := by
    intro hk
    obtain ⟨e, hδe, hed0, heH, hXe⟩ := rw_delta D hD.beta i hk
    have hA := rh_Amax_nonneg D hD H hH hu.1 i
    have hδ0 : 0 ≤ D.δ₀ i := rh_delta_nonneg D hN1 i
    have hê : H.eHat D u i = 3 * (D.δ₀ i + H.Amax D u i) := by
      unfold Entries.eHat; rw [if_neg hk]
    have hêp : 0 < H.eHat D u i := rh_eHat_pos D hD H hH hN1 hu.1 i
    have hhi := rw_hi_le D H hN1 hêp
    have hinv : u / H.hi D u i ≤ 2 * sc eH N * (sc (-eh0) N + H.eHat D u i * sc (-eb) N) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hD2 hhi (by have := rw_hi_pos D H hN1 u i; positivity)
        (by have := rs_sc_pos eH N hN1; positivity)
    rw [rw_inv_sc _ hN1] at hcrI
    have hcore : H.crossI D 0 u i ≤ C₁ * logScale N ^ 4 * sc (2 * es D.β) N *
        (sc (-(if D.kind i = Cls.primary then eU else eUm)) N +
          2 * sc eH N * (sc (-eh0) N + H.eHat D u i * sc (-eb) N)) :=
      le_trans hcrI (mul_le_mul_of_nonneg_left (by linarith) hCS)
    rw [hê] at hcore
    have hexp : C₁ * logScale N ^ 4 * sc (2 * es D.β) N *
        (sc (-(if D.kind i = Cls.primary then eU else eUm)) N +
          2 * sc eH N * (sc (-eh0) N + 3 * (D.δ₀ i + H.Amax D u i) * sc (-eb) N)) =
        C₁ * ((logScale N ^ 4 * (sc (2 * es D.β) N * sc (-(if D.kind i = Cls.primary then eU else eUm)) N)) +
          2 * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eh0) N))) +
          6 * (D.δ₀ i + H.Amax D u i) * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eb) N)))) := by
      ring
    rw [hexp] at hcore
    -- the three exponent bounds
    have T1 : logScale N ^ 4 * (sc (2 * es D.β) N * sc (-(if D.kind i = Cls.primary then eU else eUm)) N) ≤
        M₀ * sc (e + -(10 * eta)) N := by
      rw [rw_sc_split _ _ hN1]
      exact hL N hN1 _ _ (by linarith [hXe])
    have T2 : logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eh0) N)) ≤ M₀ * sc (ed0 + -(10 * eta)) N := by
      rw [rw_sc_split _ _ hN1, rw_sc_split _ _ hN1]
      exact hL N hN1 _ _ E2
    have T3 : logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eb) N)) ≤ M₀ * sc (-(10 * eta)) N := by
      rw [rw_sc_split _ _ hN1, rw_sc_split _ _ hN1]
      exact hL N hN1 _ _ E3
    have hZ : 0 ≤ D.δ₀ i + H.Amax D u i := by linarith
    have hsum : C₁ * ((logScale N ^ 4 * (sc (2 * es D.β) N * sc (-(if D.kind i = Cls.primary then eU else eUm)) N)) +
          2 * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eh0) N))) +
          6 * (D.δ₀ i + H.Amax D u i) * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-eb) N)))) ≤
        C₁ * (M₀ * sc (e + -(10 * eta)) N + 2 * (M₀ * sc (ed0 + -(10 * eta)) N) +
          6 * (D.δ₀ i + H.Amax D u i) * (M₀ * sc (-(10 * eta)) N)) := by
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      have h6 : 0 ≤ 6 * (D.δ₀ i + H.Amax D u i) := by linarith
      have h2' := mul_le_mul_of_nonneg_left T2 (by norm_num : (0:ℝ) ≤ 2)
      have h3' := mul_le_mul_of_nonneg_left T3 h6
      linarith
    have hA1 : sc (ed0 + -(10 * eta)) N = sc ed0 N * sc (-(10 * eta)) N := (rw_sc_split _ _ hN1).symm
    have hA2 : sc (e + -(10 * eta)) N = D.δ₀ i * sc (-(10 * eta)) N := by
      rw [hδe]; exact (rw_sc_split _ _ hN1).symm
    have hA3 : sc ed0 N ≤ D.δ₀ i := by rw [hδe]; exact rg_sc_le hed0 N hN1
    have hX2 : H.crossI D 0 u i ≤ C₁ * (M₀ * (D.δ₀ i * sc (-(10 * eta)) N) +
        2 * (M₀ * (D.δ₀ i * sc (-(10 * eta)) N)) + 6 * (D.δ₀ i + H.Amax D u i) * (M₀ * sc (-(10 * eta)) N)) := by
      refine hcore.trans (hsum.trans ?_)
      rw [hA2]
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      have : M₀ * sc (ed0 + -(10 * eta)) N ≤ M₀ * (D.δ₀ i * sc (-(10 * eta)) N) := by
        rw [hA1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA3 hw0) hM₀.le
      linarith
    have key := rw_real_nonsec hC₁.le hM₀.le hw0 hδ0 hA hP9 hP5 hX2
    rw [hw5] at key
    exact key
  have hmin : min (sc eH N) (sc eds N) = sc eH N := min_eq_left (rg_sc_le F1 N hN1)
  have hsec : D.kind i = Cls.secondary → H.crossI D 0 u i ≤ sc (-(5 * eta)) N * min (sc eH N) (sc eds N) := by
    intro hk
    have hne : D.kind i ≠ Cls.primary := by rw [hk]; decide
    have hi_ge : sc ehs N ≤ H.hi D u i := by unfold Entries.hi; exact le_max_left _ _
    have hsh : 1 / H.hi D u i ≤ sc (-ehs) N := by
      rw [← rw_inv_sc ehs hN1]; exact one_div_le_one_div_of_le (rs_sc_pos _ N hN1) hi_ge
    have hinv : u / H.hi D u i ≤ 2 * sc eH N * sc (-ehs) N := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hD2 hsh (by have := rw_hi_pos D H hN1 u i; positivity)
        (by have := rs_sc_pos eH N hN1; positivity)
    rw [if_neg hne, rw_inv_sc eUm hN1] at hcrI
    have hcore : H.crossI D 0 u i ≤ C₁ * logScale N ^ 4 * sc (2 * es D.β) N *
        (sc (-eUm) N + 2 * sc eH N * sc (-ehs) N) :=
      le_trans hcrI (mul_le_mul_of_nonneg_left (by linarith) hCS)
    have hexp : C₁ * logScale N ^ 4 * sc (2 * es D.β) N * (sc (-eUm) N + 2 * sc eH N * sc (-ehs) N) =
        C₁ * ((logScale N ^ 4 * (sc (2 * es D.β) N * sc (-eUm) N)) +
          2 * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-ehs) N)))) := by ring
    rw [hexp] at hcore
    have T1 : logScale N ^ 4 * (sc (2 * es D.β) N * sc (-eUm) N) ≤ M₀ * sc (eH + -(10 * eta)) N := by
      rw [rw_sc_split _ _ hN1]; exact hL N hN1 _ _ E4
    have T2 : logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-ehs) N)) ≤ M₀ * sc (eH + -(10 * eta)) N := by
      rw [rw_sc_split _ _ hN1, rw_sc_split _ _ hN1]; exact hL N hN1 _ _ E5
    have hA4 : sc (eH + -(10 * eta)) N = sc (-(10 * eta)) N * sc eH N := by
      rw [add_comm]; exact (rw_sc_split _ _ hN1).symm
    have hX2 : H.crossI D 0 u i ≤ C₁ * (M₀ * (sc (-(10 * eta)) N * sc eH N) +
        2 * (M₀ * (sc (-(10 * eta)) N * sc eH N))) := by
      refine hcore.trans ?_
      have := mul_le_mul_of_nonneg_left (show logScale N ^ 4 * (sc (2 * es D.β) N * sc (-eUm) N) +
          2 * (logScale N ^ 4 * (sc (2 * es D.β) N * (sc eH N * sc (-ehs) N))) ≤
          M₀ * sc (eH + -(10 * eta)) N + 2 * (M₀ * sc (eH + -(10 * eta)) N) by linarith [T1, T2]) hC₁.le
      rw [hA4] at this
      linarith [this]
    have key := rw_real_sec hC₁.le hM₀.le hw0 (rs_sc_pos _ N hN1).le hP3 hX2
    rw [hw5] at key
    rw [hmin]
    exact key
  refine ⟨fun hk => hnon hk, hsec, ?_⟩
  have hw5' : 0 ≤ sc (-(5 * eta)) N := (rs_sc_pos _ N hN1).le
  have hAm := rh_Amax_nonneg D hD H hH hu.1 i
  by_cases hk : D.kind i = Cls.secondary
  · refine (hsec hk).trans (mul_le_mul_of_nonneg_left ?_ hw5')
    rw [hmin]; linarith
  · obtain ⟨e, hδe, -, heH, -⟩ := rw_delta D hD.beta i hk
    have hδH : D.δ₀ i ≤ sc eH N := by rw [hδe]; exact rg_sc_le heH N hN1
    refine (hnon hk).trans (mul_le_mul_of_nonneg_left ?_ hw5')
    linarith

end ChaosF.Proofs
