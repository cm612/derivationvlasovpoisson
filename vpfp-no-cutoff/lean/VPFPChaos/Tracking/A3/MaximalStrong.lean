module

public import VPFPChaos.Tracking.A3.MaximalLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A3 support: strong `L^p` bound for the centred maximal function

Second half of the strong-`L^p` development for `trkA3_M`: the Fubini reduction of the
tail integral, the bounded case by the Cavalieri formula, truncation and the final norm
bound.  The good-lambda inequality and the layer-cake core live in `MaximalLp.lean`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Algebra for the tail integrand: `t⁻¹ * t^(p-1) = t^(p-2)` in `[0,∞]`. -/
lemma trkA3_inv_mul_ofReal_rpow_sub {t p : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (t ^ (p - 1)) =
      ENNReal.ofReal (t ^ (p - 2)) := by
  rw [← ENNReal.ofReal_inv_of_pos ht,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  congr 1
  rw [mul_comm, ← div_eq_mul_inv]
  conv_lhs =>
    arg 2
    rw [show t = t ^ (1 : ℝ) by rw [Real.rpow_one]]
  rw [← Real.rpow_sub ht (p - 1) 1]
  congr 1
  ring

/-- Measurability of the tail integral `t ↦ ∫_{f > t/2} f`. -/
lemma trkA3_tail_integral_measurable {f : Pos → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun t : ℝ =>
      ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x) := by
  have hjoint : Measurable (Function.uncurry fun (t : ℝ) (x : Pos) =>
      ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f x)) := by
    have hcond : MeasurableSet {q : ℝ × Pos | ENNReal.ofReal (q.1 / 2) < f q.2} := by
      have h1 : Measurable (fun q : ℝ × Pos => ENNReal.ofReal (q.1 / 2)) := by fun_prop
      have h2 : Measurable (fun q : ℝ × Pos => f q.2) := hf.comp measurable_snd
      exact measurableSet_lt h1 h2
    have hfun : (Function.uncurry fun (t : ℝ) (x : Pos) =>
        ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f x)) =
        fun q : ℝ × Pos => if ENNReal.ofReal (q.1 / 2) < f q.2 then f q.2 else 0 := by
      funext q
      change ({x : Pos | ENNReal.ofReal (q.1 / 2) < f x}.indicator f q.2) =
        if ENNReal.ofReal (q.1 / 2) < f q.2 then f q.2 else 0
      by_cases hq : ENNReal.ofReal (q.1 / 2) < f q.2
      · rw [Set.indicator_of_mem (show q.2 ∈ {x : Pos | ENNReal.ofReal (q.1 / 2) < f x} from hq)]
        simp [hq]
      · rw [Set.indicator_of_notMem (show q.2 ∉ {x : Pos | ENNReal.ofReal (q.1 / 2) < f x} from hq)]
        simp [hq]
    rw [hfun]
    exact Measurable.ite hcond (hf.comp measurable_snd) measurable_const
  have hmeas := hjoint.lintegral_prod_right (ν := (volume : Measure Pos))
  have heq : (fun t : ℝ => ∫⁻ x : Pos,
      ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f x) ∂(volume : Measure Pos)) =
      fun t : ℝ => ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x := by
    funext t
    exact lintegral_indicator (measurableSet_lt measurable_const hf) f
  rwa [heq] at hmeas


/-- Strong `L^p` bound for the centred maximal function of a bounded measurable function. -/
theorem trkA3_M_Lp_of_bounded {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, f x ≤ ENNReal.ofReal B)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (trkA3_M f x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hMle : ∀ x, trkA3_M f x ≤ ENNReal.ofReal B := fun x =>
    trkA3_M_le_const hB hfb x
  have hMtop : ∀ x, trkA3_M f x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMle x)
  let G : Pos → ℝ := fun x => (trkA3_M f x).toReal
  have hGmeas : Measurable G := (trkA3_M_measurable hf).ennreal_toReal
  have hGnn : 0 ≤ᵐ[(volume : Measure Pos)] G :=
    Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg
  have hGeq : ∀ x, ENNReal.ofReal (G x) = trkA3_M f x := fun x =>
    ENNReal.ofReal_toReal (hMtop x)
  have hlay := lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := (volume : Measure Pos)) (f := G) hGnn hGmeas.aemeasurable hp0
  have hLHS : (∫⁻ x : Pos, ENNReal.ofReal (G x ^ p)) =
      ∫⁻ x : Pos, (trkA3_M f x) ^ p := by
    refine lintegral_congr fun x => ?_
    have hGx : 0 ≤ G x := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_rpow_of_nonneg hGx hp0.le, hGeq x]
  let I : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x
  have hImeas : Measurable I := trkA3_tail_integral_measurable hf
  have hpowmeas2 : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2))) := by fun_prop
  have hRmeas : Measurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (p - 2)) * (250 * I t)) :=
    hpowmeas2.mul (hImeas.const_mul 250)
  have hterm_le : ∀ t ∈ Ioi (0 : ℝ),
      volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal (t ^ (p - 2)) * (250 * I t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hseteq : volume {x : Pos | t < G x} =
        volume {x : Pos | ENNReal.ofReal t < trkA3_M f x} := by
      congr 1
      ext x
      change t < G x ↔ ENNReal.ofReal t < trkA3_M f x
      constructor
      · intro hx
        rw [← hGeq x]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mpr hx
      · intro hx
        rw [← hGeq x] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hx
    rw [hseteq]
    have hlev := trkA3_level_le hf ht0
    have h1 : volume {x : Pos | ENNReal.ofReal t < trkA3_M f x} *
          ENNReal.ofReal (t ^ (p - 1)) ≤
        ((ENNReal.ofReal t)⁻¹ * (250 * I t)) * ENNReal.ofReal (t ^ (p - 1)) :=
      mul_le_mul_of_nonneg_right hlev bot_le
    calc volume {x : Pos | ENNReal.ofReal t < trkA3_M f x} *
          ENNReal.ofReal (t ^ (p - 1))
        ≤ ((ENNReal.ofReal t)⁻¹ * (250 * I t)) * ENNReal.ofReal (t ^ (p - 1)) := h1
      _ = 250 * ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal (t ^ (p - 1))) * I t := by
          ring
      _ = 250 * ENNReal.ofReal (t ^ (p - 2)) * I t := by
          rw [trkA3_inv_mul_ofReal_rpow_sub ht0]
      _ = ENNReal.ofReal (t ^ (p - 2)) * (250 * I t) := by ring
  have hInt1 : (∫⁻ t in Ioi (0 : ℝ),
        volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * (250 * I t) :=
    setLIntegral_mono hRmeas (fun t ht => hterm_le t ht)
  have hprodmeas : Measurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (p - 2)) * I t) := hpowmeas2.mul hImeas
  have hInt2 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * (250 * I t))
      = 250 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * I t := by
    have hfun : (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) * (250 * I t)) =
        fun t : ℝ => 250 * (ENNReal.ofReal (t ^ (p - 2)) * I t) := by
      funext t
      ring
    rw [hfun]
    rw [lintegral_const_mul (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      250 hprodmeas]
  have hInt3 := trkA3_tail_fubini hf hB hfb hp
  have hInt_le : (∫⁻ t in Ioi (0 : ℝ),
        volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
      ≤ ENNReal.ofReal (250 * (2 ^ (p - 1) / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
    calc (∫⁻ t in Ioi (0 : ℝ),
          volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)))
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * (250 * I t) := hInt1
      _ = 250 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) * I t := hInt2
      _ ≤ 250 * (ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ x : Pos, f x ^ p) :=
          mul_le_mul_of_nonneg_left hInt3 bot_le
      _ = ENNReal.ofReal (250 * (2 ^ (p - 1) / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
          rw [← mul_assoc]
          congr 1
          rw [show (250 : ℝ≥0∞) = ENNReal.ofReal (250 : ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 250)]
  have hcoef : ENNReal.ofReal p * ENNReal.ofReal (250 * (2 ^ (p - 1) / (p - 1))) =
      ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) := by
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
  calc (∫⁻ x : Pos, (trkA3_M f x) ^ p)
      = ∫⁻ x : Pos, ENNReal.ofReal (G x ^ p) := hLHS.symm
    _ = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          volume {x : Pos | t < G x} * ENNReal.ofReal (t ^ (p - 1)) := hlay
    _ ≤ ENNReal.ofReal p *
          (ENNReal.ofReal (250 * (2 ^ (p - 1) / (p - 1))) * ∫⁻ x : Pos, f x ^ p) :=
        mul_le_mul_of_nonneg_left hInt_le bot_le
    _ = (ENNReal.ofReal p * ENNReal.ofReal (250 * (2 ^ (p - 1) / (p - 1)))) *
          ∫⁻ x : Pos, f x ^ p := by rw [mul_assoc]
    _ = ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
        rw [hcoef]


/-- The supremum of the natural casts in `[0,∞]` is `⊤`. -/
lemma trkA3_iSup_natCast_top : (⨆ n : ℕ, (n : ℝ≥0∞)) = ⊤ := by
  refine le_antisymm le_top ?_
  exact le_of_tendsto' ENNReal.tendsto_nat_nhds_top
    (fun n => le_iSup (fun k : ℕ => (k : ℝ≥0∞)) n)

/-- Truncation from below: `⨆ n, min a n = a` in `[0,∞]`. -/
lemma trkA3_iSup_min_nat (a : ℝ≥0∞) :
    (⨆ n : ℕ, min a (n : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
  by_cases ha : a = ⊤
  · rw [ha]
    have hfun : (fun n : ℕ => min (⊤ : ℝ≥0∞) (n : ℝ≥0∞)) =
        fun n : ℕ => (n : ℝ≥0∞) := by
      funext n
      simp
    rw [hfun, trkA3_iSup_natCast_top]
  · have ha_fin : a ≠ ⊤ := ha
    obtain ⟨n, hn⟩ := exists_nat_gt a.toReal
    have hle_n : a ≤ (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal ha_fin, ← ENNReal.ofReal_natCast n]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mpr hn.le
    have hmin : min a (n : ℝ≥0∞) = a := min_eq_left hle_n
    calc a = min a (n : ℝ≥0∞) := hmin.symm
      _ ≤ ⨆ k : ℕ, min a (k : ℝ≥0∞) := le_iSup (fun k : ℕ => min a (k : ℝ≥0∞)) n

/-- Measurability of `x ↦ g x ^ p` for `p > 0`. -/
lemma trkA3_ennreal_pow_measurable {g : Pos → ℝ≥0∞} (hg : Measurable g)
    {p : ℝ} (hp : 0 < p) : Measurable (fun x : Pos => g x ^ p) := by
  have hset : MeasurableSet {x : Pos | g x = ⊤} := hg (measurableSet_singleton ⊤)
  have hfin_meas : Measurable (fun x : Pos => ENNReal.ofReal (((g x).toReal) ^ p)) := by
    have h2 : Measurable (fun x : Pos => ((g x).toReal) ^ p) := by fun_prop
    exact ENNReal.measurable_ofReal.comp h2
  have hfun : (fun x : Pos => g x ^ p) =
      fun x : Pos => if g x = ⊤ then ⊤ else ENNReal.ofReal (((g x).toReal) ^ p) := by
    funext x
    by_cases hx : g x = ⊤
    · simp [hx, ENNReal.top_rpow_of_pos hp]
    · simp only [hx, if_false]
      have hg_r : g x = ENNReal.ofReal ((g x).toReal) := (ENNReal.ofReal_toReal hx).symm
      calc g x ^ p = (ENNReal.ofReal ((g x).toReal)) ^ p := by
            conv_lhs => rw [hg_r]
        _ = ENNReal.ofReal (((g x).toReal) ^ p) :=
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le
  rw [hfun]
  exact Measurable.ite hset measurable_const hfin_meas


/-- Strong `L^p` bound for the centred maximal function of any measurable function. -/
theorem trkA3_M_Lp_integral {f : Pos → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (trkA3_M f x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hCpos : 0 < p * (2 ^ p * 125 / (p - 1)) := by
    have h2 : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    positivity
  by_cases hIfin : (∫⁻ x : Pos, f x ^ p) = ⊤
  · rw [hIfin]
    have hne : ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hCpos
    have htop : ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * (⊤ : ℝ≥0∞) = ⊤ := by
      rw [mul_comm, ENNReal.top_mul hne]
    rw [htop]
    exact le_top
  let fn : ℕ → Pos → ℝ≥0∞ := fun n x => min (f x) (n : ℝ≥0∞)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => hf.min measurable_const
  have hfn_bdd : ∀ n x, fn n x ≤ ENNReal.ofReal (n : ℝ) := by
    intro n x
    simpa [fn] using (min_le_right (f x) (n : ℝ≥0∞))
  have hfn_le : ∀ n x, fn n x ≤ f x := fun n x => min_le_left _ _
  have hfn_sup : ∀ x, (⨆ n : ℕ, fn n x) = f x := fun x => trkA3_iSup_min_nat (f x)
  have havg_sup : ∀ (q : ℚ) (hq : 0 < (q : ℝ)) (x : Pos),
      (⨆ n : ℕ, trkA3_avg (fn n) x (q : ℝ)) = trkA3_avg f x (q : ℝ) := by
    intro q hq x
    have hmono_fn : Monotone fn := by
      intro n m hnm y
      exact min_le_min (le_refl _) (by exact_mod_cast hnm)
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
  have hM_sup : ∀ x, (⨆ n : ℕ, trkA3_M (fn n) x) = trkA3_M f x := by
    intro x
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
  have hpow_sup : ∀ x, (⨆ n : ℕ, (trkA3_M (fn n) x) ^ p) = (trkA3_M f x) ^ p := by
    intro x
    rw [← ENNReal.iSup_rpow_of_pos hp0, hM_sup x]
  have hterm_meas : ∀ n, Measurable (fun x : Pos => (trkA3_M (fn n) x) ^ p) := fun n =>
    trkA3_ennreal_pow_measurable (trkA3_M_measurable (hfn_meas n)) hp0
  have hterm_mono : Monotone (fun n : ℕ => fun x : Pos => (trkA3_M (fn n) x) ^ p) := by
    intro n m hnm x
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    exact trkA3_M_mono (fun y => min_le_min (le_refl _) (by exact_mod_cast hnm)) x
  have hInt_sup : (∫⁻ x : Pos, (trkA3_M f x) ^ p) =
      ⨆ n : ℕ, ∫⁻ x : Pos, (trkA3_M (fn n) x) ^ p := by
    calc (∫⁻ x : Pos, (trkA3_M f x) ^ p)
        = ∫⁻ x : Pos, ⨆ n : ℕ, (trkA3_M (fn n) x) ^ p := by
          congr 1
          funext x
          exact (hpow_sup x).symm
      _ = ⨆ n : ℕ, ∫⁻ x : Pos, (trkA3_M (fn n) x) ^ p :=
          lintegral_iSup hterm_meas hterm_mono
  have hleC : ∀ n : ℕ, (∫⁻ x : Pos, (trkA3_M (fn n) x) ^ p) ≤
      ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, f x ^ p := by
    intro n
    have hbdd := trkA3_M_Lp_of_bounded (hfn_meas n)
      (by positivity : (0 : ℝ) ≤ n) (hfn_bdd n) hp
    have hint_le : (∫⁻ x : Pos, (fn n x) ^ p) ≤ ∫⁻ x : Pos, f x ^ p := by
      refine lintegral_mono fun x => ?_
      exact ENNReal.rpow_le_rpow (hfn_le n x) hp0.le
    calc (∫⁻ x : Pos, (trkA3_M (fn n) x) ^ p)
        ≤ ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, (fn n x) ^ p := hbdd
      _ ≤ ENNReal.ofReal (p * (2 ^ p * 125 / (p - 1))) * ∫⁻ x : Pos, f x ^ p :=
          mul_le_mul_of_nonneg_left hint_le bot_le
  exact hInt_sup.trans_le (iSup_le hleC)


/-- Strong `L^p` norm estimate (`p > 1`) for the centred maximal function. -/
theorem trkA3_M_Lp {f : Pos → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x : Pos, (trkA3_M f x) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((p * (2 ^ p * 125 / (p - 1))) ^ (1 / p)) *
        (∫⁻ x : Pos, f x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  have hp1p : 0 ≤ 1 / p := by positivity
  have hCnonneg : 0 ≤ p * (2 ^ p * 125 / (p - 1)) := by
    have h2 : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    positivity
  have hInt := trkA3_M_Lp_integral hf hp
  have hpow := ENNReal.rpow_le_rpow hInt hp1p
  refine hpow.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1p,
    ENNReal.ofReal_rpow_of_nonneg hCnonneg hp1p]


end VPFPChaos.Tracking.A3
