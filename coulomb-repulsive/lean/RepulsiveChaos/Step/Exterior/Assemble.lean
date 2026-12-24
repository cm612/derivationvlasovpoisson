module

public import RepulsiveChaos.Step.Exterior.Inst

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory

/-- E6 event: every centre has at most `2 + 8e² ρ̄ vol p³ + …` neighbours within `ρs`. -/
lemma cnt_event (χ : ℝ → ℝ) {Cd cd T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {N : ℕ} (hN : 2 ≤ N) (ρs D p a : ℝ) (hρ : 0 < ρs) (hρD : ρs = p * D)
    (hND : (N : ℝ) * D ^ 3 = 1) (ha : 0 ≤ a) (hp : 0 < p) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * p))) ∧
      ∀ Z ∈ G, ∀ a' : Fin N,
        ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a').1‖ ≤ ρs)).card : ℝ) ≤
          2 + 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 + Real.log N +
            ((a + 2) * p + Real.log ((N : ℝ) + 1)) := by
  classical
  have hr0 : (0 : ℝ) ≤ ρs / 2 := by linarith
  have hPpos : 0 < (a + 2) * p + Real.log (((1 : ℕ) : ℝ) * ((N : ℝ) + 1)) := by
    have hlog : 0 ≤ Real.log (((1 : ℕ) : ℝ) * ((N : ℝ) + 1)) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      norm_num
    nlinarith
  obtain ⟨G, hGm, hGp, hG⟩ := count_good_event hf ht hN hr0 1 hPpos
  refine ⟨G, hGm, ?_, ?_⟩
  · refine hGp.trans ?_
    have := count_prob N 1 le_rfl p a hp.le ha
    simpa using this
  · intro Z hZ a'
    have hc := hG Z hZ a' 0 (by norm_num)
    have e : (2 : ℝ) ^ (0 + 2) * (ρs / 2) = 2 * ρs := by norm_num; ring
    rw [e] at hc
    have hcl := close_count ρs hρ Z a' _ hc
    have hnum : 1 + (1 + Real.exp 2 * ((N : ℝ) * (rhoBound Cd cd * ((2 * ρs) ^ 3 * ballVol))) / 1 +
        Real.log N + ((a + 2) * p + Real.log (((1 : ℕ) : ℝ) * ((N : ℝ) + 1)))) =
        2 + 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 + Real.log N +
          ((a + 2) * p + Real.log ((N : ℝ) + 1)) := by
      have h8 : (N : ℝ) * (rhoBound Cd cd * ((2 * ρs) ^ 3 * ballVol)) =
          8 * rhoBound Cd cd * ballVol * p ^ 3 := by
        rw [hρD]
        have : (N : ℝ) * (rhoBound Cd cd * ((2 * (p * D)) ^ 3 * ballVol)) =
            8 * rhoBound Cd cd * ballVol * p ^ 3 * ((N : ℝ) * D ^ 3) := by ring
        rw [this, hND, mul_one]
      have hcast : ((1 : ℕ) : ℝ) * ((N : ℝ) + 1) = (N : ℝ) + 1 := by simp
      rw [hcast]
      have : Real.exp 2 * ((N : ℝ) * (rhoBound Cd cd * ((2 * ρs) ^ 3 * ballVol))) / 1 =
          Real.exp 2 * (8 * rhoBound Cd cd * ballVol * p ^ 3) := by
        rw [div_one, ← h8]
      rw [this]
      ring
    linarith [hcl, hnum]

/-! ### Explicit constants (independent of `N`, `t`, `f`, `J`). -/

noncomputable def kCb (rb V c₀ : ℝ) : ℝ := 16 / c₀ ^ 2 + 8 + 2 * (rb * (3 * V) + 1)
noncomputable def kCv (rb V c₀ : ℝ) : ℝ := (12 / c₀ + 48) * (rb * V)
noncomputable def kKt (rb V c₀ a : ℝ) : ℝ :=
  12 * (kCb rb V c₀ * (a + 6) + kCv rb V c₀ / kCb rb V c₀)
noncomputable def kCr (rb V c₀ a : ℝ) : ℝ :=
  Real.sqrt 3 * ((2 * (24 * rb * V / c₀ + 2 * (rb * (3 * V) + 1) ^ 2) * (a + 2) + 1) +
    2 / 3 * (16 / c₀ ^ 2 + (rb * (3 * V) + 1)) * (a + 2))
noncomputable def kCc (rb V a : ℝ) : ℝ := 6 + a + 8 * Real.exp 2 * rb * V
noncomputable def kCbt (rb V c₀ Cd : ℝ) : ℝ := rb * (3 * V * c₀ / 2) + 2 * Cd
noncomputable def kC3 (rb V c₀ a : ℝ) : ℝ :=
  1 + 128 * Real.exp 2 * rb * V + 64 / (3 * c₀ ^ 2) * (a + 6 + 4 / c₀)
noncomputable def kCfin (rb V c₀ a Cd : ℝ) : ℝ :=
  (kCr rb V c₀ a + kCbt rb V c₀ Cd) +
    (2 * kKt rb V c₀ a ^ 2 + 4 * kCc rb V a * kCr rb V c₀ a ^ 2 + 2 * kCbt rb V c₀ Cd ^ 2) +
    kC3 rb V c₀ a + 1

lemma two_sq_bound (u C : ℝ) : (u + C) ^ 2 ≤ 2 * u ^ 2 + 2 * C ^ 2 := by
  nlinarith [sq_nonneg (u - C)]

lemma consts_nonneg {rb V c₀ a Cd : ℝ} (hrb : 0 ≤ rb) (hV : 0 ≤ V) (hCd : 0 ≤ Cd)
    (hc₀ : 0 < c₀) (ha : 0 ≤ a) :
    0 ≤ kCb rb V c₀ ∧ 0 ≤ kKt rb V c₀ a ∧ 0 ≤ kCr rb V c₀ a ∧ 0 ≤ kCc rb V a ∧
      0 ≤ kCbt rb V c₀ Cd ∧ 0 ≤ kC3 rb V c₀ a ∧ 0 ≤ kCfin rb V c₀ a Cd := by
  have hM : 0 ≤ rb * (3 * V) + 1 := by
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hV); linarith
  have hcb : 0 ≤ kCb rb V c₀ := by unfold kCb; positivity
  have hcv : 0 ≤ kCv rb V c₀ := by unfold kCv; positivity
  have hkt : 0 ≤ kKt rb V c₀ a := by
    unfold kKt
    have : 0 ≤ kCv rb V c₀ / kCb rb V c₀ := div_nonneg hcv hcb
    have : 0 ≤ kCb rb V c₀ * (a + 6) := mul_nonneg hcb (by linarith)
    linarith
  have hcr : 0 ≤ kCr rb V c₀ a := by
    unfold kCr
    apply mul_nonneg (Real.sqrt_nonneg _)
    have h1 : 0 ≤ 24 * rb * V / c₀ := by positivity
    have h2 : 0 ≤ 2 * (24 * rb * V / c₀ + 2 * (rb * (3 * V) + 1) ^ 2) * (a + 2) := by
      have : 0 ≤ 24 * rb * V / c₀ + 2 * (rb * (3 * V) + 1) ^ 2 := by positivity
      have : 0 ≤ 2 * (24 * rb * V / c₀ + 2 * (rb * (3 * V) + 1) ^ 2) := by linarith
      exact mul_nonneg this (by linarith)
    have h3 : 0 ≤ 2 / 3 * (16 / c₀ ^ 2 + (rb * (3 * V) + 1)) * (a + 2) := by
      have : 0 ≤ 16 / c₀ ^ 2 + (rb * (3 * V) + 1) := by positivity
      exact mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)
    linarith
  have hcc : 0 ≤ kCc rb V a := by
    unfold kCc
    have : 0 ≤ 8 * Real.exp 2 * rb * V := by positivity
    linarith
  have hcbt : 0 ≤ kCbt rb V c₀ Cd := by
    unfold kCbt; positivity
  have hc3 : 0 ≤ kC3 rb V c₀ a := by
    unfold kC3
    have : 0 ≤ 128 * Real.exp 2 * rb * V := by positivity
    have : 0 ≤ 64 / (3 * c₀ ^ 2) * (a + 6 + 4 / c₀) := by positivity
    linarith
  have hfin : 0 ≤ kCfin rb V c₀ a Cd := by
    unfold kCfin
    have : 0 ≤ 2 * kKt rb V c₀ a ^ 2 + 4 * kCc rb V a * kCr rb V c₀ a ^ 2 +
        2 * kCbt rb V c₀ Cd ^ 2 := by positivity
    linarith
  exact ⟨hcb, hkt, hcr, hcc, hcbt, hc3, hfin⟩

/-- The deterministic core: conjuncts 1–3 from the good-event properties. -/
lemma main_det (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {Cd cd T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (δ σ c₀ a : ℝ) {N : ℕ} (hN : 2 ≤ N) (J : Finset (Fin N)) (Z : Fin N → Phase)
    (D p L : ℝ) (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hND : (N : ℝ) * D ^ 3 = 1) (hp1 : 1 ≤ p) (hp6 : p ^ 6 ≤ N)
    (hLN : Real.log N ≤ p) (hLN1 : Real.log ((N : ℝ) + 1) ≤ p)
    (hL1 : 1 ≤ L) (hL : L = Real.log (2 * N))
    (hε : coreRadius δ N ≤ c₀ * D / 4)
    (hcen : ∀ i : Fin N, ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z i‖ ≤
      kCr (rhoBound Cd cd) ballVol c₀ a * (D * p))
    (hbad : ∀ i : Fin ⌈p⌉₊ → Fin N, SepTuple i (p * D) Z → ∃ k,
      ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z (i k)‖ ≤
        kKt (rhoBound Cd cd) ballVol c₀ a * L ^ 2 * D)
    (hcnt : ∀ a' : Fin N, ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a').1‖ ≤ p * D)).card : ℝ) ≤
      2 + 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 + Real.log N +
        ((a + 2) * p + Real.log ((N : ℝ) + 1)))
    (hconj3 : ∀ i : Fin N, ∑ j ∈ J.filter (fun j => j ≠ i),
      charge N * ‖nearCut χ (coreRadius δ N) σ (c₀ * D / 4) ((Z i).1 - (Z j).1)‖ ≤
        kC3 (rhoBound Cd cd) ballVol c₀ a) :
    (∀ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * p * D) ∧
    (∑ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ^ 2 ≤
      kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * N * D ^ 2) ∧
    (∀ i : Fin N, ∑ j ∈ J.filter (fun j => j ≠ i),
      charge N * ‖nearCut χ (coreRadius δ N) σ (c₀ * D / 4) ((Z i).1 - (Z j).1)‖ ≤
        kCfin (rhoBound Cd cd) ballVol c₀ a Cd) := by
  classical
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : 0 < p := by linarith
  have hrb : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
  have hV : 0 ≤ ballVol := ballVol_nonneg
  have hCd : 0 ≤ Cd := hf.C_pos.le
  obtain ⟨hcb, hkt, hcr, hcc, hcbt, hc3, hfin⟩ :=
    consts_nonneg (rb := rhoBound Cd cd) (V := ballVol) (c₀ := c₀) (a := a) (Cd := Cd) hrb hV hCd hc₀ ha
  have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL1
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlogN10 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  -- thresholds
  set τ := kKt (rhoBound Cd cd) ballVol c₀ a * L ^ 2 * D with hτdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  set thrF := kCr (rhoBound Cd cd) ballVol c₀ a * (D * p) with hthrdef
  have hthr0 : 0 ≤ thrF := by rw [hthrdef]; positivity
  set Cn := 2 + 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 + Real.log N +
    ((a + 2) * p + Real.log ((N : ℝ) + 1)) with hCndef
  have hCn0 : 0 ≤ Cn := by
    rw [hCndef]
    have : 0 ≤ 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 := by positivity
    have : 0 ≤ (a + 2) * p := by positivity
    linarith
  -- count of bad centres
  have hBad := bad_card_inst (N := N) (q := ⌈p⌉₊) (p * D) τ Cn (by positivity) hCn0 Z
    (fun k => ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖) hbad hcnt
  have hq1 : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
  have hq2 : (⌈p⌉₊ : ℝ) ≤ 2 * p := by
    have := Nat.ceil_lt_add_one hp0.le
    linarith
  have hp2 : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ hp1
  have hP3 : p ≤ p ^ 3 := by
    have := mul_le_mul_of_nonneg_left hp2 hp0.le
    have e : p ^ 3 = p * p ^ 2 := by ring
    rw [e]; linarith
  have hP31 : (1 : ℝ) ≤ p ^ 3 := one_le_pow₀ hp1
  have hCn_le : Cn ≤ kCc (rhoBound Cd cd) ballVol a * p ^ 3 := by
    rw [hCndef]
    have e1 : kCc (rhoBound Cd cd) ballVol a * p ^ 3 =
        6 * p ^ 3 + a * p ^ 3 + 8 * Real.exp 2 * rhoBound Cd cd * ballVol * p ^ 3 := by
      unfold kCc; ring
    have e2 : a * p + 2 * p ≤ a * p ^ 3 + 2 * p ^ 3 := by nlinarith
    have e3 : Real.log N ≤ p ^ 3 := le_trans hLN hP3
    have e4 : Real.log ((N : ℝ) + 1) ≤ p ^ 3 := le_trans hLN1 hP3
    rw [e1]
    nlinarith
  have hBad2 : ((Finset.univ.filter (fun k => τ < ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖)).card : ℝ) ≤
      2 * kCc (rhoBound Cd cd) ballVol a * p ^ 4 := by
    have h1 : (⌈p⌉₊ : ℝ) * Cn ≤ (2 * p) * (kCc (rhoBound Cd cd) ballVol a * p ^ 3) :=
      mul_le_mul hq2 hCn_le hCn0 (by positivity)
    have e : (2 * p) * (kCc (rhoBound Cd cd) ballVol a * p ^ 3) = 2 * kCc (rhoBound Cd cd) ballVol a * p ^ 4 := by
      ring
    linarith
  -- sum of squares of the centred sums
  have hsq := sum_sq_split (N := N)
    (fun k => ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖) τ thrF
    (fun k => norm_nonneg _) hcen hτ0 hthr0
  have hBadthr : ((Finset.univ.filter (fun k => τ < ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖)).card : ℝ) * thrF ^ 2 ≤
      2 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 * N * D ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hBad2 (sq_nonneg thrF)
    have e : 2 * kCc (rhoBound Cd cd) ballVol a * p ^ 4 * thrF ^ 2 =
        2 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 * (p ^ 6) * D ^ 2 := by
      rw [hthrdef]; ring
    have hp6' : 2 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 * (p ^ 6) * D ^ 2 ≤
        2 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 * N * D ^ 2 := by
      have hk : 0 ≤ 2 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 * D ^ 2 := by
        positivity
      nlinarith
    linarith
  -- row bounds
  have hd0 : 0 < c₀ * D / 4 := by positivity
  have hrow : ∀ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤
      ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z i‖ +
        kCbt (rhoBound Cd cd) ballVol c₀ Cd * D := by
    intro i
    have h := row_norm_bound (δ := δ) (σ := σ) (d := c₀ * D) hχ hf ht hN hε hd0 Z J i
    have hb := bias_term_le (rhoBound Cd cd) ballVol Cd c₀ D N hN hND hD0 hD1 hc₀ hrb hV hCd
    have e : kCbt (rhoBound Cd cd) ballVol c₀ Cd * D = (rhoBound Cd cd * (3 * ballVol * c₀ / 2) + 2 * Cd) * D := by
      unfold kCbt; ring
    rw [e]
    have hcs : ∑ j ∈ J.filter (fun j => j ≠ i), cenVec χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) (Z i).1 (Z j) =
        cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z i := rfl
    rw [hcs] at h
    linarith
  -- conjunct 1
  have hC : ∀ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * p * D := by
    intro i
    have h1 := hrow i
    have h2 := hcen i
    have hkf : kCr (rhoBound Cd cd) ballVol c₀ a + kCbt (rhoBound Cd cd) ballVol c₀ Cd ≤
        kCfin (rhoBound Cd cd) ballVol c₀ a Cd := by
      unfold kCfin
      have : 0 ≤ 2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 + 4 * kCc (rhoBound Cd cd) ballVol a *
          kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 + 2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2 := by
        positivity
      linarith
    have hDp : 0 ≤ D * p := by positivity
    have hA : kCr (rhoBound Cd cd) ballVol c₀ a * (D * p) + kCbt (rhoBound Cd cd) ballVol c₀ Cd * D ≤
        (kCr (rhoBound Cd cd) ballVol c₀ a + kCbt (rhoBound Cd cd) ballVol c₀ Cd) * (D * p) := by
      have hDle : D ≤ D * p := le_mul_of_one_le_right hD0.le hp1
      have : kCbt (rhoBound Cd cd) ballVol c₀ Cd * D ≤ kCbt (rhoBound Cd cd) ballVol c₀ Cd * (D * p) :=
        mul_le_mul_of_nonneg_left hDle hcbt
      rw [add_mul]
      linarith
    have hB : (kCr (rhoBound Cd cd) ballVol c₀ a + kCbt (rhoBound Cd cd) ballVol c₀ Cd) * (D * p) ≤
        kCfin (rhoBound Cd cd) ballVol c₀ a Cd * (D * p) :=
      mul_le_mul_of_nonneg_right hkf hDp
    have hC' : kCfin (rhoBound Cd cd) ballVol c₀ a Cd * (D * p) ≤
        kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * (D * p) := by
      have := mul_le_mul_of_nonneg_left hL4 (mul_nonneg hfin hDp)
      have e : kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * (D * p) =
          L ^ 4 * (kCfin (rhoBound Cd cd) ballVol c₀ a Cd * (D * p)) := by ring
      rw [e]
      linarith
    have : ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * (D * p) := by
      linarith
    calc ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * (D * p) := this
      _ = kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * p * D := by ring
  refine ⟨hC, ?_, ?_⟩
  · -- conjunct 2
    have hpt : ∀ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ^ 2 ≤
        2 * ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z i‖ ^ 2 +
          2 * (kCbt (rhoBound Cd cd) ballVol c₀ Cd * D) ^ 2 := by
      intro i
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      have h2 := two_sq_bound (‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z i‖)
        (kCbt (rhoBound Cd cd) ballVol c₀ Cd * D)
      linarith
    have hsum2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
    have hsq' : ∑ k, ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖ ^ 2 ≤
        (N : ℝ) * τ ^ 2 + ((Finset.univ.filter (fun k => τ < ‖cenSum χ (coreRadius δ N) σ (c₀ * D / 4) f t (charge N) J Z k‖)).card : ℝ) * thrF ^ 2 :=
      hsq
    have eτ : τ ^ 2 = kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 * L ^ 4 * D ^ 2 := by
      rw [hτdef]; ring
    have hY : 0 ≤ (N : ℝ) * D ^ 2 := by positivity
    have hA : 0 ≤ 4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
        2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2 := by positivity
    have hE : 2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 +
        (4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
          2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2) ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd := by
      unfold kCfin
      have : 0 ≤ kCr (rhoBound Cd cd) ballVol c₀ a + kCbt (rhoBound Cd cd) ballVol c₀ Cd := by linarith
      have : 0 ≤ kC3 (rhoBound Cd cd) ballVol c₀ a := hc3
      linarith
    have s1 : (4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
        2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2) * ((N : ℝ) * D ^ 2) ≤
        L ^ 4 * ((4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
          2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2) * ((N : ℝ) * D ^ 2)) :=
      le_mul_of_one_le_left (mul_nonneg hA hY) hL4
    have s2 : (2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 +
        (4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
          2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2)) * ((N : ℝ) * D ^ 2) ≤
        kCfin (rhoBound Cd cd) ballVol c₀ a Cd * ((N : ℝ) * D ^ 2) :=
      mul_le_mul_of_nonneg_right hE hY
    have s3 : L ^ 4 * ((2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 +
        (4 * kCc (rhoBound Cd cd) ballVol a * kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 +
          2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2)) * ((N : ℝ) * D ^ 2)) ≤
        L ^ 4 * (kCfin (rhoBound Cd cd) ballVol c₀ a Cd * ((N : ℝ) * D ^ 2)) :=
      mul_le_mul_of_nonneg_left s2 (by positivity)
    have eC : (N : ℝ) * (kCbt (rhoBound Cd cd) ballVol c₀ Cd * D) ^ 2 =
        (N : ℝ) * D ^ 2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2 := by ring
    have hτpart : 2 * ((N : ℝ) * τ ^ 2) =
        2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 * L ^ 4 * ((N : ℝ) * D ^ 2) := by
      rw [eτ]; ring
    linarith [hsum2, hsq', hBadthr, hτpart, eC, s1, s2, s3]
  · intro i
    have := hconj3 i
    have hkf : kC3 (rhoBound Cd cd) ballVol c₀ a ≤ kCfin (rhoBound Cd cd) ballVol c₀ a Cd := by
      unfold kCfin
      have : 0 ≤ 2 * kKt (rhoBound Cd cd) ballVol c₀ a ^ 2 + 4 * kCc (rhoBound Cd cd) ballVol a *
          kCr (rhoBound Cd cd) ballVol c₀ a ^ 2 + 2 * kCbt (rhoBound Cd cd) ballVol c₀ Cd ^ 2 := by
        positivity
      linarith
    linarith

/-- E5 threshold condition `hq` of `bad_tuple_sum`, with `c = D³`, `ρs = pD`. -/
lemma sep_hq_bound (D p q M0 Kt L : ℝ) (hD : 0 < D) (hp1 : 1 ≤ p) (hq2 : q ≤ 2 * p)
    (hpD2 : p * D ^ 2 ≤ 1) (hM0 : 0 ≤ M0) (hK : 12 * (1 + M0) ≤ Kt * L ^ 2) (hq0 : 0 ≤ q) :
    q * (D ^ 3 * (((p * D) ^ 2)⁻¹ + M0)) ≤ Kt * L ^ 2 * D / 6 := by
  have hp0 : 0 < p := by linarith
  have e1 : D ^ 3 * ((p * D) ^ 2)⁻¹ = D / p ^ 2 := by
    field_simp
  have h1 : q * (D / p ^ 2) ≤ 2 * D := by
    have h0 : q * (D / p ^ 2) ≤ 2 * p * (D / p ^ 2) :=
      mul_le_mul_of_nonneg_right hq2 (by positivity)
    have e : 2 * p * (D / p ^ 2) = 2 * D / p := by
      field_simp
    have h3 : 2 * D / p ≤ 2 * D := by
      rw [div_le_iff₀ hp0]
      nlinarith
    linarith
  have hqD2 : q * D ^ 2 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hq2 (sq_nonneg D)
    linarith
  have h2 : q * (D ^ 3 * M0) ≤ 2 * D * M0 := by
    have e : q * (D ^ 3 * M0) = (q * D ^ 2) * (D * M0) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hqD2 (mul_nonneg hD.le hM0)
    linarith
  have hsplit : q * (D ^ 3 * (((p * D) ^ 2)⁻¹ + M0)) = q * (D / p ^ 2) + q * (D ^ 3 * M0) := by
    rw [← e1]; ring
  rw [hsplit]
  have h4 : 12 * (1 + M0) * D ≤ Kt * L ^ 2 * D := mul_le_mul_of_nonneg_right hK hD.le
  nlinarith

/-- Probabilistic assembly: the intersection of the four good events satisfies conjuncts 1–3. -/
lemma main_prob (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {Cd cd T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (δ σ c₀ a : ℝ) {N : ℕ} (hN : 2 ≤ N) (J : Finset (Fin N))
    (D p L : ℝ) (hc₀ : 0 < c₀) (hc2 : c₀ < 2 * p) (ha : 0 ≤ a) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hND : (N : ℝ) * D ^ 3 = 1) (hp3 : 3 ≤ p) (hp6 : p ^ 6 ≤ N)
    (hLN : Real.log N ≤ p) (hLN1 : Real.log ((N : ℝ) + 1) ≤ p) (hLN6 : Real.log (6 * (N : ℝ)) ≤ p)
    (hL1 : 1 ≤ L) (hL : L = Real.log (2 * N))
    (hε : coreRadius δ N ≤ c₀ * D / 4) (hr1 : c₀ * D / 4 ≤ 1) (hpD : p * D ≤ 1) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a * p))) ∧
      ∀ Z ∈ G,
        (∀ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ≤
          kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * p * D) ∧
        (∑ i : Fin N, ‖rowExpr χ δ σ (c₀ * D) f t Z J i‖ ^ 2 ≤
          kCfin (rhoBound Cd cd) ballVol c₀ a Cd * L ^ 4 * N * D ^ 2) ∧
        (∀ i : Fin N, ∑ j ∈ J.filter (fun j => j ≠ i),
          charge N * ‖nearCut χ (coreRadius δ N) σ (c₀ * D / 4) ((Z i).1 - (Z j).1)‖ ≤
            kCfin (rhoBound Cd cd) ballVol c₀ a Cd) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hrb : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
  have hV : 0 ≤ ballVol := ballVol_nonneg
  have hCd : 0 ≤ Cd := hf.C_pos.le
  have hcD : charge (n + 1) = D ^ 3 := inv_eq_of_mul_eq_one_right hND
  have hcpos : 0 < charge (n + 1) := by rw [hcD]; positivity
  have hd0 : 0 < c₀ * D / 4 := by positivity
  have hn2 : 2 ≤ n + 1 := hN
  have hn1 : 1 ≤ n + 1 := by omega
  -- E3: row event
  obtain ⟨G3, hG3m, hG3p, hG3⟩ :=
    row_good_event (σ := σ) hχ hf ht hε hd0 hcpos J (t' := (a + 2) * p) (by positivity)
  -- E4: neighbour event
  obtain ⟨G4, hG4m, hG4p, hG4⟩ :=
    conj3_event χ hχ hf ht hε hn2 J c₀ a D p L L hc₀ ha hp0 hD0 hD1 hND rfl hr1 hpD hLN hLN1
  -- E6: count event
  obtain ⟨G6, hG6m, hG6p, hG6⟩ :=
    cnt_event χ hf ht hn2 (p * D) D p a (by positivity) rfl hND ha hp0
  -- E5: separated-tuple event
  have hq0 : (0 : ℝ) ≤ (⌈p⌉₊ : ℝ) := by positivity
  have hq1 : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
  have hq2 : (⌈p⌉₊ : ℝ) ≤ 2 * p := by
    have := Nat.ceil_lt_add_one hp0.le
    linarith
  have hpD2 : p * D ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hD1 (le_of_lt (mul_pos hp0 hD0))
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = kKt (rhoBound Cd cd) ballVol c₀ a * L ^ 2 * D := ⟨_, rfl⟩
  obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = kCb (rhoBound Cd cd) ballVol c₀ * D := ⟨_, rfl⟩
  obtain ⟨ss, hss⟩ : ∃ ss : ℝ, ss = (⌈p⌉₊ : ℝ) * τ / 6 := ⟨_, rfl⟩
  obtain ⟨Vv, hVv⟩ : ∃ Vv : ℝ, Vv = sepV Cd cd (c₀ * D / 4) (p * D) (charge (n + 1)) ⌈p⌉₊ := ⟨_, rfl⟩
  have hcbM : 8 + 2 * (rhoBound Cd cd * (3 * ballVol) + 1) ≤ kCb (rhoBound Cd cd) ballVol c₀ := by
    unfold kCb
    have : 0 ≤ 16 / c₀ ^ 2 := by positivity
    linarith
  have hcb : 0 < kCb (rhoBound Cd cd) ballVol c₀ := by
    have : 0 ≤ rhoBound Cd cd * (3 * ballVol) := mul_nonneg hrb (by positivity)
    linarith
  have hbb_pos : 0 < bb := by rw [hbb]; exact mul_pos hcb hD0
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    have := (consts_nonneg (rb := rhoBound Cd cd) (V := ballVol) (c₀ := c₀) (a := a) (Cd := Cd)
      hrb hV hCd hc₀ ha).2.1
    have : 0 ≤ L ^ 2 := by positivity
    positivity
  have hss0 : 0 ≤ ss := by rw [hss]; positivity
  have hb_ge : sepB Cd cd (c₀ * D / 4) (p * D) (charge (n + 1)) ⌈p⌉₊ ≤ bb := by
    rw [hcD, hbb]
    exact sepB_le Cd cd c₀ D p ⌈p⌉₊ hc₀ hD0 hp1 hq2 (by linarith) hrb hV
  have hV_ge : sepV Cd cd (c₀ * D / 4) (p * D) (charge (n + 1)) ⌈p⌉₊ ≤ Vv := by
    rw [hVv]
  -- constant algebra for the variance and the exponent
  have hkt_ge : 12 * (1 + (rhoBound Cd cd * (3 * ballVol) + 1)) ≤
      kKt (rhoBound Cd cd) ballVol c₀ a := by
    have hcv : 0 ≤ kCv (rhoBound Cd cd) ballVol c₀ := by unfold kCv; positivity
    have hq : 0 ≤ kCv (rhoBound Cd cd) ballVol c₀ / kCb (rhoBound Cd cd) ballVol c₀ :=
      div_nonneg hcv hcb.le
    have h72 : 72 * kCb (rhoBound Cd cd) ballVol c₀ ≤ kKt (rhoBound Cd cd) ballVol c₀ a := by
      unfold kKt
      have : 0 ≤ kCb (rhoBound Cd cd) ballVol c₀ * a := mul_nonneg hcb.le ha
      linarith
    linarith
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hkt0 : 0 ≤ kKt (rhoBound Cd cd) ballVol c₀ a :=
    (consts_nonneg (rb := rhoBound Cd cd) (V := ballVol) (c₀ := c₀) (a := a) (Cd := Cd)
      hrb hV hCd hc₀ ha).2.1
  have hcv : 0 ≤ kCv (rhoBound Cd cd) ballVol c₀ := by unfold kCv; positivity
  have hVN : ((n + 1 : ℕ) : ℝ) * Vv ≤ ss * bb / 2 := by
    rw [hVv, hcD]
    have h1 := sepV_le Cd cd c₀ ((n + 1 : ℕ) : ℝ) D p ⌈p⌉₊ hc₀ hD0 hND hp1 hq2 hrb hV
    have hkey : ss * bb / 2 = ((⌈p⌉₊ : ℝ) * D ^ 2) *
        (L ^ 2 * (kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12)) := by
      rw [hss, hbb, hτ]; ring
    have hkc : kCv (rhoBound Cd cd) ballVol c₀ ≤
        kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12 := by
      have e : kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12 =
          kCb (rhoBound Cd cd) ballVol c₀ ^ 2 * (a + 6) + kCv (rhoBound Cd cd) ballVol c₀ := by
        unfold kKt
        field_simp
      have : 0 ≤ kCb (rhoBound Cd cd) ballVol c₀ ^ 2 * (a + 6) := by
        apply mul_nonneg (sq_nonneg _); linarith
      linarith
    have hX0 : 0 ≤ kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12 :=
      div_nonneg (mul_nonneg hkt0 hcb.le) (by norm_num)
    have hX : kCv (rhoBound Cd cd) ballVol c₀ ≤
        L ^ 2 * (kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12) :=
      le_trans hkc (le_mul_of_one_le_left hX0 hL2)
    have hqD : (0 : ℝ) ≤ (⌈p⌉₊ : ℝ) * D ^ 2 := by positivity
    calc ((n + 1 : ℕ) : ℝ) * sepV Cd cd (c₀ * D / 4) (p * D) (D ^ 3) ⌈p⌉₊
        ≤ (12 / c₀ + 48) * (rhoBound Cd cd * ballVol) * (⌈p⌉₊ : ℝ) * D ^ 2 := h1
      _ = kCv (rhoBound Cd cd) ballVol c₀ * ((⌈p⌉₊ : ℝ) * D ^ 2) := by unfold kCv; ring
      _ ≤ (L ^ 2 * (kKt (rhoBound Cd cd) ballVol c₀ a * kCb (rhoBound Cd cd) ballVol c₀ / 12)) *
            ((⌈p⌉₊ : ℝ) * D ^ 2) := mul_le_mul_of_nonneg_right hX hqD
      _ = ss * bb / 2 := by rw [hkey]; ring
  have hexp : (⌈p⌉₊ : ℝ) * (a + 6) * (Real.log (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
      ss / (2 * bb) := by
    rw [← hL]
    have hkk : a + 6 ≤ kKt (rhoBound Cd cd) ballVol c₀ a / (12 * kCb (rhoBound Cd cd) ballVol c₀) := by
      rw [le_div_iff₀ (by positivity)]
      unfold kKt
      have : 0 ≤ kCv (rhoBound Cd cd) ballVol c₀ / kCb (rhoBound Cd cd) ballVol c₀ :=
        div_nonneg hcv hcb.le
      linarith
    have e : ss / (2 * bb) = (⌈p⌉₊ : ℝ) * L ^ 2 *
        (kKt (rhoBound Cd cd) ballVol c₀ a / (12 * kCb (rhoBound Cd cd) ballVol c₀)) := by
      rw [hss, hbb, hτ]
      field_simp
      ring
    rw [e]
    have hqL : (0 : ℝ) ≤ (⌈p⌉₊ : ℝ) * L ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hkk hqL
    linarith
  have hK : 12 * (1 + (rhoBound Cd cd * (3 * ballVol) + 1)) ≤ kKt (rhoBound Cd cd) ballVol c₀ a * L ^ 2 := by
    have := le_mul_of_one_le_right hkt0 hL2
    linarith
  have hq : (⌈p⌉₊ : ℝ) * (|charge (n + 1)| * (((p * D) ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1))) ≤ τ / 6 := by
    rw [hcD, abs_of_pos (by positivity : (0 : ℝ) < D ^ 3), hτ]
    have hM0 : 0 ≤ rhoBound Cd cd * (3 * ballVol) + 1 := by
      have : 0 ≤ rhoBound Cd cd * (3 * ballVol) := mul_nonneg hrb (by positivity)
      linarith
    exact sep_hq_bound D p (⌈p⌉₊ : ℝ) (rhoBound Cd cd * (3 * ballVol) + 1)
      (kKt (rhoBound Cd cd) ballVol c₀ a) L hD0 hp1 hq2 hpD2 hM0 hK hq0
  -- E5 event
  obtain ⟨G5, hG5m, hG5p, hG5⟩ :=
    sep_event_inst hχ hf ht (σ := σ) (ε := coreRadius δ (n + 1)) (r := c₀ * D / 4) (ρs := p * D)
      hε hd0 (by nlinarith [mul_pos hD0 (show (0 : ℝ) < 2 * p - c₀ by linarith)]) (charge (n + 1))
      (N := n + 1) (q := ⌈p⌉₊) J a p τ ss bb Vv hn2 ha hp0.le hq1 hbb_pos hss hss0 hb_ge
      (le_of_eq hVv.symm) hVN hexp hq
  -- probability
  have hE0 : (0 : ℝ) ≤ Real.exp (-((a + 1) * p)) := (Real.exp_pos _).le
  refine ⟨G3 ∩ G4 ∩ G5 ∩ G6, ((hG3m.inter hG4m).inter hG5m).inter hG6m, ?_, ?_⟩
  · have hG3p' := hG3p.trans (row_event_prob (n + 1) hn1 p a hp0.le hLN6)
    have hsub : (G3 ∩ G4 ∩ G5 ∩ G6)ᶜ ⊆ G3ᶜ ∪ G4ᶜ ∪ G5ᶜ ∪ G6ᶜ := by
      intro Z hZ
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hZ ⊢
      tauto
    set μ := Measure.pi (fun _ : Fin (n + 1) => phaseLaw f t) with hμ
    have hmeas : μ (G3 ∩ G4 ∩ G5 ∩ G6)ᶜ ≤ μ G3ᶜ + μ G4ᶜ + μ G5ᶜ + μ G6ᶜ := by
      have u1 := measure_union_le (μ := μ) (G3ᶜ ∪ G4ᶜ ∪ G5ᶜ) G6ᶜ
      have u2 := measure_union_le (μ := μ) (G3ᶜ ∪ G4ᶜ) G5ᶜ
      have u3 := measure_union_le (μ := μ) G3ᶜ G4ᶜ
      have u0 := measure_mono (μ := μ) hsub
      have u4 : μ (G3ᶜ ∪ G4ᶜ ∪ G5ᶜ) ≤ μ G3ᶜ + μ G4ᶜ + μ G5ᶜ :=
        u2.trans (add_le_add u3 le_rfl)
      exact u0.trans (u1.trans (add_le_add u4 le_rfl))
    have hsum := add_le_add (add_le_add (add_le_add hG3p' hG4p) hG5p) hG6p
    have hexpE : Real.exp (-(a * p)) = Real.exp p * Real.exp (-((a + 1) * p)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : (4 : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    have hfin : ENNReal.ofReal (Real.exp (-((a + 1) * p))) + ENNReal.ofReal (Real.exp (-((a + 1) * p))) +
        ENNReal.ofReal (Real.exp (-((a + 1) * p))) + ENNReal.ofReal (Real.exp (-((a + 1) * p))) ≤
        ENNReal.ofReal (Real.exp (-(a * p))) := by
      rw [← ENNReal.ofReal_add hE0 hE0, ← ENNReal.ofReal_add (by positivity) hE0,
        ← ENNReal.ofReal_add (by positivity) hE0]
      apply ENNReal.ofReal_le_ofReal
      rw [hexpE]
      have := mul_le_mul_of_nonneg_right h4 hE0
      linarith
    exact hmeas.trans (hsum.trans hfin)
  · intro Z hZ
    obtain ⟨⟨⟨hZ3, hZ4⟩, hZ5⟩, hZ6⟩ := hZ
    have hthr : rowThr n Cd cd (c₀ * D / 4) (charge (n + 1)) ((a + 2) * p) ≤
        kCr (rhoBound Cd cd) ballVol c₀ a * (D * p) := by
      rw [hcD]
      exact rowThr_le Cd cd c₀ a D p n ((n + 1 : ℕ) : ℝ) hc₀ hD0 hD1 ha hp1
        (by push_cast; linarith) hND hrb hV
    have hcen : ∀ i : Fin (n + 1), ‖cenSum χ (coreRadius δ (n + 1)) σ (c₀ * D / 4) f t (charge (n + 1)) J Z i‖ ≤
        kCr (rhoBound Cd cd) ballVol c₀ a * (D * p) := by
      intro i
      have h := hG3 Z hZ3 i
      exact (le_of_lt h).trans hthr
    have hbad : ∀ i : Fin ⌈p⌉₊ → Fin (n + 1), SepTuple i (p * D) Z → ∃ k,
        ‖cenSum χ (coreRadius δ (n + 1)) σ (c₀ * D / 4) f t (charge (n + 1)) J Z (i k)‖ ≤
          kKt (rhoBound Cd cd) ballVol c₀ a * L ^ 2 * D := by
      intro i hi
      obtain ⟨k, hk⟩ := hG5 Z hZ5 i hi
      exact ⟨k, by rw [← hτ]; exact hk⟩
    exact main_det χ hχ hf ht δ σ c₀ a hN J Z D p L hc₀ ha hD0 hD1 hND hp1 hp6 hLN hLN1 hL1 hL hε
      hcen hbad (fun a' => hG6 Z hZ6 a') (fun i => hG4 Z hZ4 i)

lemma kCfin_pos {rb V c₀ a Cd : ℝ} (hrb : 0 ≤ rb) (hV : 0 ≤ V) (hCd : 0 ≤ Cd)
    (hc₀ : 0 < c₀) (ha : 0 ≤ a) : 0 < kCfin rb V c₀ a Cd := by
  obtain ⟨-, -, hcr, hcc, hcbt, hc3, -⟩ := consts_nonneg hrb hV hCd hc₀ ha
  unfold kCfin
  have s1 : 0 ≤ 2 * kKt rb V c₀ a ^ 2 := by positivity
  have s2 : 0 ≤ 4 * kCc rb V a * kCr rb V c₀ a ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hcc) (sq_nonneg _)
  have s3 : 0 ≤ 2 * kCbt rb V c₀ Cd ^ 2 := by positivity
  linarith

/-- Final exterior step test with explicit constants, stated with `rowExpr`;
`Step/Geometry.lean` bridges it to `exterior_step_test` by unfolding `exteriorStepRow`. -/
theorem exterior_step_final (δ σ T pad Cdata cdata a c₀ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Set.Icc 0 T, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        (∀ i, ‖rowExpr χ δ σ (c₀*spacingD N) f t Z J i‖ ≤
          C*logScale N^K*likelihoodScale δ N*spacingD N) ∧
        (∑ i, ‖rowExpr χ δ σ (c₀*spacingD N) f t Z J i‖^2) ≤
          C*logScale N^K*N*(spacingD N)^2 ∧
        ∀ i, (∑ j ∈ J.filter (fun j => j ≠ i),
          charge N*‖nearCut χ (coreRadius δ N) σ (c₀*spacingD N/4) ((Z i).1-(Z j).1)‖) ≤ C := by
  by_cases hex : ∃ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f
  · obtain ⟨f0, hf0⟩ := hex
    have hCdpos : 0 < Cdata := hf0.C_pos
    obtain ⟨N₀, hN₀⟩ := asym_params δ c₀ T hδ hδ' hc₀
    have he : (0 : ℝ) < 1 / 6 - δ / 8 := by linarith
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ev_rpow_ge (1 / 6 - δ / 8) 3 he)
    have hrb : 0 ≤ rhoBound Cdata cdata := rhoBound_nonneg hCdpos.le
    have hCpos : 0 < kCfin (rhoBound Cdata cdata) ballVol c₀ a Cdata :=
      kCfin_pos hrb ballVol_nonneg hCdpos.le hc₀ ha.le
    refine ⟨kCfin (rhoBound Cdata cdata) ballVol c₀ a Cdata, hCpos, 4, max N₀ N₁, ?_⟩
    intro f hf N hNN hN2 t ht J
    obtain ⟨h2, hr, hcp, h2p, hlog6, hrN, hsm, -, hLN, -⟩ := hN₀ N (le_of_max_le_left hNN)
    have hp3 : (3 : ℝ) ≤ likelihoodScale δ N := hN₁ N (le_of_max_le_right hNN)
    have hN0 : 0 < N := by omega
    have hN1 : 1 ≤ N := hN0
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hD0 : 0 < spacingD N := spacingD_pos hN0
    have hD1 : spacingD N ≤ 1 := spacingD_le_one N hN1
    have hND : (N : ℝ) * spacingD N ^ 3 = 1 := by
      rw [spacingD_cube hN0]
      exact mul_inv_cancel₀ (ne_of_gt (by linarith))
    have hpD : likelihoodScale δ N * spacingD N ≤ 1 := p_mul_spacingD_le_one δ hδ hδ' N hN1
    have hp6 : likelihoodScale δ N ^ 6 ≤ N := p_pow6_le δ hδ N hN1
    have hLN1 : Real.log ((N : ℝ) + 1) ≤ likelihoodScale δ N :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlog6
    have hLN6 : Real.log (6 * (N : ℝ)) ≤ likelihoodScale δ N :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlog6
    have hL1 : 1 ≤ logScale N := by
      unfold logScale
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2N : (2 : ℝ) ≤ N := by exact_mod_cast h2
      linarith
    have hc2 : c₀ < 2 * likelihoodScale δ N := by linarith
    have htw : t ∈ paddedWindow T pad := by
      rw [paddedWindow, Set.mem_Ioo]
      exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
    obtain ⟨G, hGm, hGp, hG⟩ := main_prob χ hχ hf htw δ σ c₀ a hN2 J (spacingD N)
      (likelihoodScale δ N) (logScale N) hc₀ hc2 ha.le hD0 hD1 hND hp3 hp6 hLN hLN1 hLN6 hL1
      rfl hr hsm.le hpD
    refine ⟨G, ?_, ?_⟩
    · unfold SampleGood
      refine ⟨hGm, ?_⟩
      have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => phaseLaw f t) := rfl
      rw [hprod]
      refine hGp.trans (le_of_eq ?_)
      rw [one_mul, neg_mul]
    · intro Z hZ
      exact hG Z hZ
  · exact ⟨1, one_pos, 0, 0, fun f hf => absurd ⟨f, hf⟩ hex⟩

end RepulsiveChaos
