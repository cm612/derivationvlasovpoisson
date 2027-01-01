module

public import VPFPChaos.Tracking.A3.MaximalStrong

/-!
# A3 support: Marcinkiewicz interpolation for sublinear operators on `ℝ³`

A reusable layer: any positive, monotone, subadditive operator `T` on `Pos → ℝ≥0∞`
which is bounded on constants, maps measurable functions to measurable functions, is
continuous along the standard truncations `min (f ·) n`, and satisfies the weak `(1,1)`
estimate with constant `A`, obeys the strong `L^p` bound
`∫ (T f)^p ≤ p * (2^p * A / (p - 1)) * ∫ f^p` for every `p > 1`.

The centred Hardy–Littlewood maximal function `trkA3_M` is an instance with `A = 125`,
which recovers the constant of `MaximalStrong.lean` through a different organisation of
the argument.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- A positive sublinear operator `T` on `Pos → ℝ≥0∞` with weak `(1,1)` constant `A`. -/
structure trkA3_SublinearOp (T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)) (A : ℝ) : Prop where
  pos : 0 < A
  mono : ∀ {f g : Pos → ℝ≥0∞}, f ≤ g → ∀ x, T f x ≤ T g x
  add_le : ∀ {f g : Pos → ℝ≥0∞}, Measurable f → Measurable g → ∀ x,
    T (fun y => f y + g y) x ≤ T f x + T g x
  le_const : ∀ {B : ℝ}, 0 ≤ B → ∀ {f : Pos → ℝ≥0∞},
    (∀ x, f x ≤ ENNReal.ofReal B) → ∀ x, T f x ≤ ENNReal.ofReal B
  measurable : ∀ {f : Pos → ℝ≥0∞}, Measurable f → Measurable (T f)
  weak : ∀ {f : Pos → ℝ≥0∞}, Measurable f → ∀ {lam : ℝ≥0∞}, 0 < lam → lam ≠ ⊤ →
    lam * volume {x : Pos | lam < T f x} ≤ ENNReal.ofReal A * ∫⁻ x : Pos, f x
  trunc : ∀ {f : Pos → ℝ≥0∞}, Measurable f → ∀ x,
    (⨆ n : ℕ, T (fun y => min (f y) (n : ℝ≥0∞)) x) = T f x

/-- Good-lambda inequality for an abstract positive sublinear operator. -/
lemma trkA3_subop_good_lambda {T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)} {A : ℝ}
    (hT : trkA3_SublinearOp T A) {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal (2 * t) < T f x} ≤
      ENNReal.ofReal (2 * A) *
        ∫⁻ x in {x : Pos | ENNReal.ofReal t < f x}, f x := by
  let s : ℝ≥0∞ := ENNReal.ofReal t
  have hs2 : ENNReal.ofReal (2 * t) = 2 * s := by
    rw [show 2 * t = (2 : ℝ) * t from rfl, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [s]
  let B : Set Pos := {x : Pos | s < f x}
  have hBmeas : MeasurableSet B := measurableSet_lt measurable_const hf
  let fhi : Pos → ℝ≥0∞ := B.indicator f
  let flo : Pos → ℝ≥0∞ := Bᶜ.indicator f
  have hfhimeas : Measurable fhi := hf.indicator hBmeas
  have hflomeas : Measurable flo := hf.indicator hBmeas.compl
  have hsum : ∀ x, f x = flo x + fhi x := by
    intro x
    by_cases hx : x ∈ B
    · have hxB : x ∉ Bᶜ := by simpa using hx
      have h1 : flo x = 0 := Set.indicator_of_notMem hxB f
      have h2 : fhi x = f x := Set.indicator_of_mem hx f
      rw [h1, h2]
      simp
    · have hxB : x ∈ Bᶜ := by simpa using hx
      have h1 : flo x = f x := Set.indicator_of_mem hxB f
      have h2 : fhi x = 0 := Set.indicator_of_notMem hx f
      rw [h1, h2]
      simp
  have hflo_le : ∀ x, flo x ≤ ENNReal.ofReal t := by
    intro x
    by_cases hx : x ∈ B
    · have hxB : x ∉ Bᶜ := by simpa using hx
      have h1 : flo x = 0 := Set.indicator_of_notMem hxB f
      rw [h1]
      exact bot_le
    · have hxB : x ∈ Bᶜ := by simpa using hx
      have h1 : flo x = f x := Set.indicator_of_mem hxB f
      rw [h1]
      exact le_of_not_gt (fun h => hx (show x ∈ B from h))
  have hTflo : ∀ x, T flo x ≤ ENNReal.ofReal t := fun x =>
    hT.le_const ht.le hflo_le x
  have hTsum : ∀ x, T f x ≤ T flo x + T fhi x := by
    intro x
    have hf_eq : f = fun y => flo y + fhi y := funext fun y => hsum y
    rw [hf_eq]
    exact hT.add_le hflomeas hfhimeas x
  have hsubset : {x : Pos | ENNReal.ofReal (2 * t) < T f x} ⊆
      {x : Pos | ENNReal.ofReal t < T fhi x} := by
    intro x hx
    by_contra hnot
    have hle : T fhi x ≤ ENNReal.ofReal t := le_of_not_gt hnot
    have hle2 : T f x ≤ ENNReal.ofReal (2 * t) := by
      calc T f x ≤ T flo x + T fhi x := hTsum x
        _ ≤ ENNReal.ofReal t + ENNReal.ofReal t := add_le_add (hTflo x) hle
        _ = ENNReal.ofReal (2 * t) := by
            rw [← ENNReal.ofReal_add ht.le ht.le]
            congr 1
            ring
    exact not_lt_of_ge hle2 hx
  have hweak := hT.weak hfhimeas (lam := ENNReal.ofReal t)
    (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  have hBint : ∫⁻ x : Pos, fhi x = ∫⁻ x in B, f x := by
    simp only [fhi]
    exact lintegral_indicator hBmeas f
  have h2A : ENNReal.ofReal (2 * A) = 2 * ENNReal.ofReal A := by
    rw [show 2 * A = (2 : ℝ) * A from rfl,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal (2 * t) < T f x}
      ≤ ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal t < T fhi x} := by
        exact mul_le_mul_of_nonneg_left (measure_mono hsubset) bot_le
    _ = 2 * (ENNReal.ofReal t * volume {x : Pos | ENNReal.ofReal t < T fhi x}) := by
        rw [hs2, mul_assoc]
    _ ≤ 2 * (ENNReal.ofReal A * ∫⁻ x : Pos, fhi x) := by
        exact mul_le_mul_of_nonneg_left hweak bot_le
    _ = 2 * (ENNReal.ofReal A * ∫⁻ x in B, f x) := by rw [hBint]
    _ = ENNReal.ofReal (2 * A) * ∫⁻ x in {x : Pos | ENNReal.ofReal t < f x}, f x := by
        rw [h2A, mul_assoc]

/-- Level-set bound from the good-lambda inequality for an abstract sublinear operator. -/
lemma trkA3_subop_level_le {T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)} {A : ℝ}
    (hT : trkA3_SublinearOp T A) {f : Pos → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    volume {x : Pos | ENNReal.ofReal t < T f x} ≤
      (ENNReal.ofReal t)⁻¹ *
        (ENNReal.ofReal (2 * A) *
          ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x) := by
  have ht2 : 0 < t / 2 := by positivity
  have hgl := trkA3_subop_good_lambda hT hf ht2
  have h2t : 2 * (t / 2) = t := by ring
  rw [h2t] at hgl
  have htne0 : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  have httop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := mul_le_mul_of_nonneg_left hgl
    (bot_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal t)⁻¹)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel htne0 httop, one_mul] at h

/-- Strong `L^p` bound for an abstract sublinear operator applied to a bounded function. -/
theorem trkA3_subop_Lp_of_bounded {T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)} {A : ℝ}
    (hT : trkA3_SublinearOp T A) {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, f x ≤ ENNReal.ofReal B)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (T f x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hTle : ∀ x, T f x ≤ ENNReal.ofReal B := fun x => hT.le_const hB hfb x
  have hTtop : ∀ x, T f x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTle x)
  let G : Pos → ℝ := fun x => (T f x).toReal
  have hGmeas : Measurable G := (hT.measurable hf).ennreal_toReal
  have hGnn : 0 ≤ᵐ[(volume : Measure Pos)] G :=
    Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg
  have hGeq : ∀ x, ENNReal.ofReal (G x) = T f x := fun x => ENNReal.ofReal_toReal (hTtop x)
  have hlay := lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := (volume : Measure Pos)) (f := G) hGnn hGmeas.aemeasurable hp0
  have hLHS : (∫⁻ x : Pos, ENNReal.ofReal (G x ^ p)) = ∫⁻ x : Pos, (T f x) ^ p := by
    refine lintegral_congr fun x => ?_
    have hGx : 0 ≤ G x := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_rpow_of_nonneg hGx hp0.le, hGeq x]
  let I : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x
  have hImeas : Measurable I := trkA3_tail_integral_measurable hf
  have hpowmeas2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2))) := by fun_prop
  have hRmeas : Measurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t)) :=
    hpowmeas2.mul (hImeas.const_mul _)
  have hterm_le : ∀ t ∈ Ioi (0 : ℝ),
      volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hseteq : volume {x : Pos | t < G x} =
        volume {x : Pos | ENNReal.ofReal t < T f x} := by
      congr 1
      ext x
      change t < G x ↔ ENNReal.ofReal t < T f x
      constructor
      · intro hx
        rw [← hGeq x]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr hx
      · intro hx
        rw [← hGeq x] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hx
    rw [hseteq]
    have hlev := trkA3_subop_level_le hT hf ht0
    have h1 : volume {x : Pos | ENNReal.ofReal t < T f x} *
          ENNReal.ofReal (t ^ (p - 1)) ≤
        ((ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal (2 * A) * I t)) *
          ENNReal.ofReal (t ^ (p - 1)) :=
      mul_le_mul_of_nonneg_right hlev bot_le
    calc volume {x : Pos | ENNReal.ofReal t < T f x} *
          ENNReal.ofReal (t ^ (p - 1))
        ≤ ((ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal (2 * A) * I t)) *
            ENNReal.ofReal (t ^ (p - 1)) := h1
      _ = ENNReal.ofReal (2 * A) * ((ENNReal.ofReal t)⁻¹ *
            ENNReal.ofReal (t ^ (p - 1))) * I t := by ring
      _ = ENNReal.ofReal (2 * A) * ENNReal.ofReal (t ^ (p - 2)) * I t := by
          rw [trkA3_inv_mul_ofReal_rpow_sub ht0]
      _ = ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t) := by ring
  have hInt1 : (∫⁻ t in Ioi (0 : ℝ),
        volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t) :=
    setLIntegral_mono hRmeas (fun t ht => hterm_le t ht)
  have hprodmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) * I t) :=
    hpowmeas2.mul hImeas
  have hInt2 : (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t))
      = ENNReal.ofReal (2 * A) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * I t := by
    have hfun : (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) *
          (ENNReal.ofReal (2 * A) * I t)) =
        fun t : ℝ => ENNReal.ofReal (2 * A) *
          (ENNReal.ofReal (t ^ (p - 2)) * I t) := by
      funext t
      ring
    rw [hfun]
    rw [lintegral_const_mul (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      (ENNReal.ofReal (2 * A)) hprodmeas]
  have hInt3 := trkA3_tail_fubini hf hB hfb hp
  have hInt_le : (∫⁻ t in Ioi (0 : ℝ),
        volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ENNReal.ofReal (2 * A * (2 ^ (p - 1) / (p - 1))) *
          ∫⁻ x : Pos, f x ^ p := by
    calc (∫⁻ t in Ioi (0 : ℝ),
          volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (p - 2)) * (ENNReal.ofReal (2 * A) * I t) := hInt1
      _ = ENNReal.ofReal (2 * A) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * I t := hInt2
      _ ≤ ENNReal.ofReal (2 * A) *
            (ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ x : Pos, f x ^ p) :=
          mul_le_mul_of_nonneg_left hInt3 bot_le
      _ = ENNReal.ofReal (2 * A * (2 ^ (p - 1) / (p - 1))) *
            ∫⁻ x : Pos, f x ^ p := by
          rw [← mul_assoc]
          congr 1
          exact (ENNReal.ofReal_mul (by linarith [hT.pos] : (0 : ℝ) ≤ 2 * A)).symm
  have hcoef : ENNReal.ofReal p *
        ENNReal.ofReal (2 * A * (2 ^ (p - 1) / (p - 1))) =
      ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) := by
    rw [← ENNReal.ofReal_mul hp0.le]
    congr 1
    have h2peq : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
      have h := Real.rpow_add_one (x := (2 : ℝ)) (by norm_num) (p - 1)
      rw [show p - 1 + 1 = p by ring] at h
      rw [h]
      ring
    field_simp [hp1pos.ne']
    rw [h2peq]
    ring
  calc (∫⁻ x : Pos, (T f x) ^ p)
      = ∫⁻ x : Pos, ENNReal.ofReal (G x ^ p) := hLHS.symm
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)) := hlay
    _ ≤ ENNReal.ofReal p *
          (ENNReal.ofReal (2 * A * (2 ^ (p - 1) / (p - 1))) *
            ∫⁻ x : Pos, f x ^ p) :=
        mul_le_mul_of_nonneg_left hInt_le bot_le
    _ = (ENNReal.ofReal p * ENNReal.ofReal (2 * A * (2 ^ (p - 1) / (p - 1)))) *
          ∫⁻ x : Pos, f x ^ p := by ring
    _ = ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
        rw [hcoef]

/-- Strong `L^p` bound for an abstract sublinear operator on any measurable function. -/
theorem trkA3_subop_Lp_integral {T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)} {A : ℝ}
    (hT : trkA3_SublinearOp T A) {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (T f x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hCpos : 0 < p * (2 ^ p * A / (p - 1)) := by
    have h2 : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    exact mul_pos hp0 (div_pos (mul_pos h2 hT.pos) hp1pos)
  by_cases hIfin : (∫⁻ x : Pos, f x ^ p) = ⊤
  · rw [hIfin]
    have hne : ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hCpos
    have htop : ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * (⊤ : ℝ≥0∞) = ⊤ := by
      rw [mul_comm, ENNReal.top_mul hne]
    rw [htop]
    exact le_top
  let fn : ℕ → Pos → ℝ≥0∞ := fun n x => min (f x) (n : ℝ≥0∞)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hfn_bdd : ∀ n x, fn n x ≤ ENNReal.ofReal (n : ℝ) := by
    intro n x
    simpa [fn] using (min_le_right (f x) (n : ℝ≥0∞))
  have hfn_le : ∀ n x, fn n x ≤ f x := fun n x => min_le_left _ _
  have hTsup : ∀ x, (⨆ n : ℕ, T (fn n) x) = T f x := fun x => hT.trunc hf x
  have hpow_sup : ∀ x, (⨆ n : ℕ, (T (fn n) x) ^ p) = (T f x) ^ p := by
    intro x
    rw [← ENNReal.iSup_rpow_of_pos hp0, hTsup x]
  have hterm_meas : ∀ n, Measurable (fun x : Pos => (T (fn n) x) ^ p) := fun n =>
    trkA3_ennreal_pow_measurable (hT.measurable (hfn_meas n)) hp0
  have hterm_mono : Monotone (fun n : ℕ => fun x : Pos => (T (fn n) x) ^ p) := by
    intro n m hnm x
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    exact hT.mono (fun y => min_le_min (le_refl _) (by exact_mod_cast hnm)) x
  have hInt_sup : (∫⁻ x : Pos, (T f x) ^ p) =
      ⨆ n : ℕ, ∫⁻ x : Pos, (T (fn n) x) ^ p := by
    calc (∫⁻ x : Pos, (T f x) ^ p)
        = ∫⁻ x : Pos, ⨆ n : ℕ, (T (fn n) x) ^ p := by
          congr 1
          funext x
          exact (hpow_sup x).symm
      _ = ⨆ n : ℕ, ∫⁻ x : Pos, (T (fn n) x) ^ p :=
          lintegral_iSup hterm_meas hterm_mono
  have hleC : ∀ n : ℕ, (∫⁻ x : Pos, (T (fn n) x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
    intro n
    have hbdd := trkA3_subop_Lp_of_bounded hT (hfn_meas n)
      (by positivity : (0 : ℝ) ≤ n) (hfn_bdd n) hp
    have hint_le : (∫⁻ x : Pos, (fn n x) ^ p) ≤ ∫⁻ x : Pos, f x ^ p := by
      refine lintegral_mono fun x => ?_
      exact ENNReal.rpow_le_rpow (hfn_le n x) hp0.le
    calc (∫⁻ x : Pos, (T (fn n) x) ^ p)
        ≤ ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, (fn n x) ^ p := hbdd
      _ ≤ ENNReal.ofReal (p * (2 ^ p * A / (p - 1))) * ∫⁻ x : Pos, f x ^ p :=
          mul_le_mul_of_nonneg_left hint_le bot_le
  exact hInt_sup.trans_le (iSup_le hleC)

/-- Strong `L^p` norm estimate for an abstract sublinear operator. -/
theorem trkA3_subop_Lp {T : (Pos → ℝ≥0∞) → (Pos → ℝ≥0∞)} {A : ℝ}
    (hT : trkA3_SublinearOp T A) {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (T f x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((p * (2 ^ p * A / (p - 1))) ^ (1 / p)) *
        (∫⁻ x : Pos, f x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hp1p : 0 ≤ 1 / p := by positivity
  have hCnonneg : 0 ≤ p * (2 ^ p * A / (p - 1)) := by
    have h2 : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    exact (mul_pos hp0 (div_pos (mul_pos h2 hT.pos) hp1pos)).le
  have hInt := trkA3_subop_Lp_integral hT hf hp
  have hpow := ENNReal.rpow_le_rpow hInt hp1p
  refine hpow.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1p,
    ENNReal.ofReal_rpow_of_nonneg hCnonneg hp1p]

/-- Truncation property of the centred maximal function on measurable functions. -/
lemma trkA3_M_trunc {f : Pos → ℝ≥0∞} (hf : Measurable f) (x : Pos) :
    (⨆ n : ℕ, trkA3_M (fun y => min (f y) (n : ℝ≥0∞)) x) = trkA3_M f x := by
  let fn : ℕ → Pos → ℝ≥0∞ := fun n y => min (f y) (n : ℝ≥0∞)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hfn_le : ∀ n y, fn n y ≤ f y := fun n y => min_le_left _ _
  have hfn_sup : ∀ y, (⨆ n : ℕ, fn n y) = f y := fun y => trkA3_iSup_min_nat (f y)
  have havg_sup : ∀ (q : ℚ) (hq : 0 < (q : ℝ)) (x : Pos),
      (⨆ n : ℕ, trkA3_avg (fn n) x (q : ℝ)) = trkA3_avg f x (q : ℝ) := by
    intro q hq x
    have hmono_fn : Monotone fn := fun n m hnm y =>
      min_le_min (le_refl _) (by exact_mod_cast hnm)
    have hsupint : (⨆ n : ℕ,
          ∫⁻ y in ball x (q : ℝ), fn n y ∂(volume : Measure Pos)) =
        ∫⁻ y in ball x (q : ℝ), f y ∂(volume : Measure Pos) := by
      rw [← lintegral_iSup (μ := (volume : Measure Pos).restrict (ball x (q : ℝ)))
        (fun n => hfn_meas n) hmono_fn]
      congr 1
      funext y
      exact hfn_sup y
    unfold trkA3_avg
    calc (⨆ n : ℕ, (volume (ball x (q : ℝ)))⁻¹ *
          ∫⁻ y in ball x (q : ℝ), fn n y ∂(volume : Measure Pos))
        = (volume (ball x (q : ℝ)))⁻¹ *
            ⨆ n : ℕ, ∫⁻ y in ball x (q : ℝ), fn n y ∂(volume : Measure Pos) :=
          (ENNReal.mul_iSup _ _).symm
      _ = (volume (ball x (q : ℝ)))⁻¹ *
            ∫⁻ y in ball x (q : ℝ), f y ∂(volume : Measure Pos) := by
          rw [hsupint]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => ?_
    exact trkA3_M_mono (fun y => hfn_le n y) x
  · unfold trkA3_M
    refine iSup_le fun q => iSup_le fun hq => ?_
    rw [← havg_sup q hq x]
    refine iSup_le fun n => ?_
    exact (le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ)) =>
      trkA3_avg (fn n) x (q : ℝ)) q hq).trans
      (le_iSup (fun n : ℕ => trkA3_M (fn n) x) n)

/-- The centred maximal function as an abstract sublinear operator with constant `125`. -/
theorem trkA3_M_isSublinearOp : trkA3_SublinearOp trkA3_M 125 where
  pos := by norm_num
  mono := fun hfg x => trkA3_M_mono hfg x
  add_le := fun hf hg x => trkA3_M_add_le hf hg x
  le_const := fun {B : ℝ} hB {f : Pos → ℝ≥0∞} hfb x => trkA3_M_le_const hB hfb x
  measurable := fun hf => trkA3_M_measurable hf
  weak := fun {f : Pos → ℝ≥0∞} hf {lam : ℝ≥0∞} hlam0 hlamtop => by
    have h := trkA3_M_weak hf hlam0 hlamtop
    have h125 : (125 : ℝ≥0∞) = ENNReal.ofReal (125 : ℝ) := by norm_num
    rwa [h125] at h
  trunc := fun hf x => trkA3_M_trunc hf x

/-- Consistency check: the abstract Marcinkiewicz bound at `A = 125` recovers the
constant of `trkA3_M_Lp`. -/
theorem trkA3_M_Lp_viaMarc {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (trkA3_M f x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((p * (2 ^ p * 125 / (p - 1))) ^ (1 / p)) *
        (∫⁻ x : Pos, f x ^ p) ^ (1 / p) :=
  trkA3_subop_Lp trkA3_M_isSublinearOp hf hp

/-- Use site in the frozen A3 interface: for a measurable vector field `F : ℝ³ → ℝ³`
the strong `L^p` bound for `trkA3_M ‖F‖` reads
`‖𝓜‖F‖‖_p ≤ [p 2^p 125 / (p - 1)]^{1/p} trkA3_lp p F`. -/
theorem trkA3_M_Lp_norm {F : Pos → Pos} (hF : Measurable F) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (trkA3_M (fun y => ENNReal.ofReal ‖F y‖) x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((p * (2 ^ p * 125 / (p - 1))) ^ (1 / p)) *
        VPFPChaos.Tracking.Interface.trkA3_lp p F := by
  have hmeas : Measurable (fun y : Pos => ENNReal.ofReal ‖F y‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp hF)
  have hp0 : 0 ≤ p := by linarith
  calc (∫⁻ x : Pos, (trkA3_M (fun y => ENNReal.ofReal ‖F y‖) x) ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal ((p * (2 ^ p * 125 / (p - 1))) ^ (1 / p)) *
          (∫⁻ x : Pos, (ENNReal.ofReal ‖F x‖) ^ p) ^ (1 / p) :=
        trkA3_M_Lp hmeas hp
    _ = ENNReal.ofReal ((p * (2 ^ p * 125 / (p - 1))) ^ (1 / p)) *
          VPFPChaos.Tracking.Interface.trkA3_lp p F := by
        congr 1
        unfold VPFPChaos.Tracking.Interface.trkA3_lp
        congr 1
        refine lintegral_congr fun x => ?_
        exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0

end VPFPChaos.Tracking.A3
