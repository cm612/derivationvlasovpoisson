module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.MltSDeg
public import ChaosF.Section7.Proofs.MltSSym
public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section7.Proofs.MktThirdClass

/-! # The count part of the multiplier sums (Job MS, TeX L8353-8412)

`mlt_CountP` is the first field `count` of `MultSums` (RestartDefs.lean l.197).  The probabilistic core is `mlt_count_array`,
stated in the form of `OnArray`.

Proof: one class of triples `(i,j,k)` (`Fine_z(i,j)`, `Chg(i,k)`) for `tcl_class`; the pair `(i,k)` lies in the measurable
set `E` of `mlt_chg_fibre`, whose fibres are `≤ C L^k τ R² GG⁴`; the fine visit of `j` to `i` in a window of length `≤ 3ℓ`;
the degrees come from the coarse list (for `j`) and from `mlt_chg_degree` (for `k`, fewer than `4` partners outside `O`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The count part of `MultSums` (L8353-8380): the weighted number of changing triples `(i, j, k)` is at most `Λ₁ N ℓ ρ f G⁴`. -/
def mlt_CountP {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ Λ₁ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
      (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card ≤ Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4))

set_option maxHeartbeats 800000 in
/-- **The count of changing factors on one array** (L8353-8380, with the coarse, degree and tuple tests).  The constants are
those of `OnArray`: `Λ₁ = C L^m` and `Λ = Ct L^mt`. -/
theorem mlt_count_array (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ _ _ S => mlt_CountP F L back Z (ypos F L back Z) κ Λ Λ₁ S := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha _ fun Cl ml Ct mt C₀ m₀ hC₀ => ?_
  obtain ⟨Ct', hCt'⟩ : ∃ Ct' : ℝ, Ct' = max 1 (|Ct| * 2 ^ mt) := ⟨_, rfl⟩
  have hCt'1 : 1 ≤ Ct' := hCt' ▸ le_max_left _ _
  have hCt'0 : 0 < Ct' := by linarith
  obtain ⟨Cc, hCc, mc, N₁, hcl⟩ := tcl_class P hP Bs T pad Cf cf κ hκ0 1 (a + 3) (by linarith) 0 1 0
  obtain ⟨Cd, hCd, N₂, hdg⟩ := mlt_chg_degree P hP Bs T pad Cf cf Ct' (mt : ℝ) (a + 3) hCt'1 (Nat.cast_nonneg _)
    (by linarith)
  obtain ⟨C₂, hC₂, N₃, hchg⟩ := mlt_chg_fibre P hP Bs T pad Cf cf
  obtain ⟨Cp, hCp, N₄, hfp⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₅, hlev⟩ := tasm_level 0
  obtain ⟨N₆, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  obtain ⟨N₇, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₈, hscales⟩ := pth_work_scales Cf
  obtain ⟨M₁, hRB⟩ := tasm_pow_le 2 (-411919) (-219583) (by norm_num)
  obtain ⟨M₂, hB4⟩ := tasm_pow_le 4 (-90000) 0 (by norm_num)
  obtain ⟨M₄, hR20'⟩ := tasm_pow_le 20 (-501919) 0 (by norm_num)
  obtain ⟨M₃, hlogN⟩ := tasm_log_le Ct' hCt'0 mt 1 (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 144000 * Cc * Cp * C₂ * Ct' ^ 4 * (C₀ + 1) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨CC, hCC⟩ : ∃ CC : ℝ, CC = Cc + Cd + B := ⟨_, rfl⟩
  have hCC0 : 0 < CC := by rw [hCC]; positivity
  refine ⟨CC, 1, hCC0, one_pos, mc + 4 * mt + 4 + m₀, N₁ + N₂ + N₃ + N₄ + N₅ + N₆ + N₇ + N₈ + M₁ + M₂ + M₃ + M₄ + 3,
    fun F N L back hN hS hL => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, hLlog⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog1 := tcl_log_ge_one N h3
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
  obtain ⟨hh'0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hBf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hG0 : 0 < GG N := by rw [mlt_GG_eq N hN0]; exact Real.rpow_pos_of_pos hN0 _
  have hρ : κ * scRho N ≤ scRf N := hκρ N (by omega)
  have hR20 : 20 * scRf N ≤ 1 := by
    have h := hR20' N (by omega)
    have e : powScale 0 N = 1 := by simp [powScale]
    rwa [e] at h
  have hρ0 : 0 < scRho N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have := (hscales N (by omega) hS.two).1
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    linarith
  have hsp : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsp).1
  have hab : L.I.a ≤ L.I.b := hL.order
  have haθ : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  -- the changing factors
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ℝ, Λ' = Ct' * Real.log (N : ℝ) ^ (mt : ℝ) := ⟨_, rfl⟩
  have hΛ'e : Λ' = Ct' * Real.log (N : ℝ) ^ mt := by rw [hΛ', Real.rpow_natCast]
  have hΛ'1 : 1 ≤ Λ' := by
    rw [hΛ'e]; exact one_le_mul_of_one_le_of_one_le hCt'1 (one_le_pow₀ hlog1)
  have hΛ'N : Λ' ≤ N := by
    have h1 := hlogN N (by omega)
    rw [Real.rpow_one] at h1
    rw [hΛ'e]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogL mt) hCt'0.le).trans h1
  have hΛle : Ct * logScale N ^ mt ≤ Λ' := by
    have h1 : logScale N ^ mt ≤ 2 ^ mt * Real.log N ^ mt := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLlog mt
    have h2 : |Ct| * 2 ^ mt ≤ Ct' := hCt' ▸ le_max_right _ _
    rw [hΛ'e]
    refine (mul_le_mul_of_nonneg_right (le_abs_self Ct) (pow_nonneg hL0 _)).trans ?_
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hlog0 _)
  have hmono : ∀ w₀ w₁ : Phase, mlt_chgE F N (L.I.from' back) (Ct * logScale N ^ mt) w₀ w₁ →
      mlt_chgE F N (L.I.from' back) Λ' w₀ w₁ := by
    rintro w₀ w₁ ⟨t, ht, h1, h2⟩
    exact ⟨t, ht, h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛle hR.le) hG0.le),
      h2.trans (mul_le_mul_of_nonneg_right hΛle hG0.le)⟩
  obtain ⟨E, hEm, hEsub, hEfib⟩ := hchg F N (L.I.from' back) Λ' (by omega) hS hΛ'1 hΛ'N
  obtain ⟨Gd, hGd, hGdp⟩ := hdg F N (L.I.from' back) (by omega) hS
  -- the window of the fine visit
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = scRf N / scBf N := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact div_pos hR hBf
  have hde : d = powScale (-411919) N := by
    rw [hd]; unfold scRf scBf powScale
    rw [← Real.rpow_sub hN0]; congr 1; push_cast; ring
  have hsch : sch1 N ≤ scTau N := by
    unfold sch1 scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  have h2d : 2 * d ≤ sch1 N := by rw [hde]; exact hRB N (by omega)
  have hℓ : sch1 N ≤ L.ℓ := by
    rcases hL.level with ⟨-, -, hl, -⟩ | ⟨-, -, hl, -⟩
    · rw [hl]; exact hsch
    · rw [hl]
  have hℓ0 : 0 < L.ℓ := lt_of_lt_of_le (by linarith : (0 : ℝ) < sch1 N) hℓ
  obtain ⟨t₁, ht1⟩ : ∃ t₁ : ℝ, t₁ = max F.α (L.I.b - d) := ⟨_, rfl⟩
  obtain ⟨t₂, ht2⟩ : ∃ t₂ : ℝ, t₂ = min (F.α + scTau N) (L.T' + d) := ⟨_, rfl⟩
  have hbθ : L.I.b ≤ F.α + scTau N := by linarith [hL.suffix, hL.stop, hS.ok.length]
  have hαb : F.α ≤ L.I.b := hL.start.trans hab
  have ht1α : F.α ≤ t₁ := ht1 ▸ le_max_left _ _
  have ht1b : t₁ ≤ L.I.b := ht1 ▸ max_le hαb (by linarith)
  have hbt2 : L.I.b ≤ t₂ := ht2 ▸ le_min hbθ (by linarith [hL.suffix])
  have ht2τ : t₂ ≤ F.α + scTau N := ht2 ▸ min_le_left _ _
  have hlen_lo : d ≤ t₂ - t₁ := by
    rcases le_or_gt (L.I.b + d) (F.α + scTau N) with h | h
    · have : L.I.b + d ≤ t₂ := ht2 ▸ le_min h (by linarith [hL.suffix])
      linarith
    · have : t₁ = L.I.b - d := by
        rw [ht1]; exact max_eq_right (by linarith)
      linarith
  have hlen_hi : t₂ - t₁ ≤ 3 * L.ℓ := by
    have h1 : t₂ ≤ L.T' + d := ht2 ▸ min_le_right _ _
    have h2 : L.I.b - d ≤ t₁ := ht1 ▸ le_max_right _ _
    linarith [hL.suffix_len]
  have hrU : 20 * scRf N ≤ (t₂ - t₁) * (5 * logScale N ^ 2) := by
    have h4 : 4 * scBf N ≤ 1 := by
      have := hB4 N (by omega)
      have e : powScale 0 N = 1 := by simp [powScale]
      rwa [e] at this
    have h5 : 4 * scRf N ≤ d := by
      rw [hd, le_div_iff₀ hBf]
      have := mul_le_mul_of_nonneg_left h4 hR.le
      linarith
    have h6 := mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ 5 * logScale N ^ 2 by linarith) (hd0.le.trans hlen_lo)
    linarith
  -- the pair events and their fibres
  obtain ⟨p, hp⟩ : ∃ p : Phase → Phase → Prop, p = fun x y => ‖x.2‖ ≤ logScale N ^ 2 ∧
      ‖y.2‖ ≤ logScale N ^ 2 ∧
      ∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t (L.I.from' back) x).1 - (F.E.φ t (L.I.from' back) y).1‖ ≤ 20 * scRf N := ⟨_, rfl⟩
  have hI : Icc t₁ t₂ ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hs1 : Measurable (fun x : Phase × Phase => ‖x.1.2‖) := (measurable_snd.comp measurable_fst).norm
  have hs2 : Measurable (fun x : Phase × Phase => ‖x.2.2‖) := (measurable_snd.comp measurable_snd).norm
  have hpm : MeasurableSet {x : Phase × Phase | p x.1 x.2} := by
    rw [hp]
    exact (measurableSet_le hs1 measurable_const).inter ((measurableSet_le hs2 measurable_const).inter
      (mkt_visit_meas0 hS.env.flow hsp _ _ _ hI))
  have hpf : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back) {y | p x y} ≤
      ENNReal.ofReal (Cp * (3 * L.ℓ) * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2)) := by
    intro x
    by_cases hx : ‖x.2‖ ≤ logScale N ^ 2
    swap
    · have : {y | p x y} = ∅ := by rw [hp]; ext y; simp [hx]
      rw [this]; simp
    have h1 := hfp F N (L.I.from' back) t₁ t₂ (20 * scRf N) (5 * logScale N ^ 2) x (by omega) hS ht1α
      (ht1b.trans hbt2) ht2τ (by positivity) (by positivity) hrU
    refine (measure_mono fun y hy => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    swap
    · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) ?_).trans ?_
      · exact mul_nonneg (mul_nonneg hCp.le (hd0.le.trans hlen_lo)) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlen_hi hCp.le) (sq_nonneg _)) (by positivity)
    rw [hp] at hy
    obtain ⟨-, hy2, t, ht, hv⟩ := hy
    have htI : t ∈ Icc F.α (F.α + scTau N) := ⟨ht1α.trans ht.1, ht.2.trans ht2τ⟩
    have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
      nlinarith
    refine ⟨t, ht, hv, (tasm_rel_vel _ P Bs T pad Cf cf hS x y t _ htI hτpad hτ.le hCτ2 hv).trans ?_⟩
    have h2 := norm_sub_le x.2 y.2
    have h3' : Cf * scTau N * (20 * scRf N) ≤ 1 / 4 := by
      have h20 : 20 * scRf N ≤ 1 := hR20
      have := mul_le_mul hCτ h20 (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    linarith
  have hqf : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back) {z | (x, z) ∈ E} ≤
      ENNReal.ofReal (C₂ * Ct' ^ 4 * logScale N ^ (4 * mt + 2) * scTau N * scRf N ^ 2 * GG N ^ 4) := by
    intro x
    refine (hEfib x).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.log (N : ℝ) ^ 2 * Λ' ^ 4 ≤ Ct' ^ 4 * logScale N ^ (4 * mt + 2) := by
      have e : Real.log (N : ℝ) ^ 2 * Λ' ^ 4 = Ct' ^ 4 * Real.log N ^ (4 * mt + 2) := by
        rw [hΛ'e, mul_pow, ← pow_mul, pow_add, mul_comm mt 4]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogL _) (pow_nonneg hCt'0.le _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₂ * (scTau N * scRf N ^ 2 * GG N ^ 4) by positivity)
    have e1 : C₂ * Real.log (N : ℝ) ^ 2 * Λ' ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4 =
        C₂ * (scTau N * scRf N ^ 2 * GG N ^ 4) * (Real.log (N : ℝ) ^ 2 * Λ' ^ 4) := by ring
    have e2 : C₂ * Ct' ^ 4 * logScale N ^ (4 * mt + 2) * scTau N * scRf N ^ 2 * GG N ^ 4 =
        C₂ * (scTau N * scRf N ^ 2 * GG N ^ 4) * (Ct' ^ 4 * logScale N ^ (4 * mt + 2)) := by ring
    rw [e1, e2]
    exact h2
  -- the class
  obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ, D1 = Cp * (3 * L.ℓ) * (20 * scRf N) ^ 2 * (5 * logScale N ^ 2) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2 : ℝ,
      D2 = C₂ * Ct' ^ 4 * logScale N ^ (4 * mt + 2) * scTau N * scRf N ^ 2 * GG N ^ 4 := ⟨_, rfl⟩
  have hD10 : 0 ≤ D1 := by
    rw [hD1]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCp.le (by linarith)) (sq_nonneg _)) (by positivity)
  have hD20 : 0 ≤ D2 := by rw [hD2]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (N : ℝ) ^ 3 * (D1 * D2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (pow_nonneg hN0.le _) (mul_nonneg hD10 hD20)
  obtain ⟨Q, hQ⟩ : ∃ Q : Unit → (Fin (1 + 2) → Phase) → Prop, Q = fun _ w =>
      ‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧ (w 0, w 2) ∈ E := ⟨_, rfl⟩
  have hsm : ∀ i : Fin (1 + 2), MeasurableSet {w : Fin (1 + 2) → Phase | ‖(w i).2‖ ≤ logScale N ^ 2} :=
    fun i => measurableSet_le (measurable_snd.comp (measurable_pi_apply i)).norm measurable_const
  have hcond : ∀ e : Unit, MeasurableSet {w | Q e w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M ∧
      (N : ℝ≥0∞) ^ (1 + 2) * (Measure.pi fun _ : Fin (1 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | Q e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal M := by
    intro e
    refine ⟨?_, ?_, hM0, ?_⟩
    · have h2 : MeasurableSet {w : Fin (1 + 2) → Phase | (w 0, w 2) ∈ E} :=
        hEm.preimage (f := fun w : Fin (1 + 2) → Phase => (w 0, w 2))
          ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
      rw [hQ]
      exact (hsm 0).inter ((hsm 1).inter h2)
    · intro w ξ _ h
      rw [hQ] at h ⊢
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 := Function.update_of_ne (by decide) _ _
      have h2 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 := Function.update_of_ne (by decide) _ _
      have h1 : (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 1).2 = (w 1).2 := by simp
      simp only [h0, h1, h2]
      exact h
    · have hsub : {w : Fin (1 + 2) → Phase | Q e w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
          {w : Fin 3 → Phase | p (w 0) (w 1) ∧ (w 0, w 2) ∈ E} := by
        rintro w ⟨hw, -, t, ht, hta, htb, hx⟩
        rw [hQ] at hw
        obtain ⟨h1, h2, h4⟩ := hw
        refine ⟨?_, h4⟩
        rw [hp]
        rw [← hd] at hta htb
        refine ⟨h1, h2, t, ⟨?_, ?_⟩, hx⟩
        · rw [ht1]; exact max_le ht.1 hta
        · rw [ht2]; exact le_min (by linarith [ht.2, hS.ok.length]) htb
      have h3' := mkt_fubini_three (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) p (fun x z => (x, z) ∈ E)
        _ _ hpm hEm hpf hqf
      rw [← hD1, ← hD2] at h3'
      refine (mul_le_mul_right ((measure_mono hsub).trans h3') _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hN0.le, ← ENNReal.ofReal_mul hD10,
        ← ENNReal.ofReal_mul (pow_nonneg hN0.le _), hM]
  obtain ⟨Gc, hGc, hGcp⟩ := hcl F N L back (by omega) hS haθ hab hL.suffix hL.stop Unit (by simp) (by simp) Q Q
    (fun _ => M) hcond
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  have hGG : SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) (Gc ∩ Gd) := by
    have hpr : IsProbabilityMeasure (productLaw F.E.f (L.I.from' back) N) := by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
      infer_instance
    have e3 : a + 1 + 1 + 1 = a + 3 := by ring
    have h := tasm_sampleGood_inter (a + 1 + 1) hp1 _ _ _ (e3.symm ▸ hGc) (e3.symm ▸ hGd)
    have h' : SampleGood (a + 1 + 1) 1 (productLaw F.E.f (L.I.from' back) N) (Gc ∩ Gd) := h
    refine ⟨h'.1, h'.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      zero_le_one))⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hp0
  refine ⟨Gc ∩ Gd, hGG, fun Z hZ S₀ _ _ => ?_⟩
  obtain ⟨O1, hO1, hcount⟩ := hGcp Z hZ.1
  obtain ⟨Od, hOd, hdeg⟩ := hGdp Z hZ.2
  have hOcard : (((O1 ∪ Od).card : ℕ) : ℝ) ≤ CC * logScale N ^ (mc + 4 * mt + 4 + m₀) * likelihoodScale N := by
    have h1 : (((O1 ∪ Od).card : ℕ) : ℝ) ≤ O1.card + Od.card := by exact_mod_cast Finset.card_union_le _ _
    obtain ⟨Lm, hLm⟩ : ∃ Lm : ℝ, Lm = logScale N ^ (mc + 4 * mt + 4 + m₀) := ⟨_, rfl⟩
    have hLm1 : 1 ≤ Lm := hLm ▸ one_le_pow₀ hL1
    have b1 : (O1.card : ℝ) ≤ Cc * Lm * likelihoodScale N := by
      refine hO1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCc.le) hp0)
      rw [hLm]
      exact (pow_le_pow_left₀ hlog0 hlogL mc).trans (pow_le_pow_right₀ hL1 (by omega))
    have b2 : (Od.card : ℝ) ≤ Cd * Lm * likelihoodScale N :=
      hOd.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCd.le hLm1) hp0)
    have h0 : 0 ≤ B * Lm * likelihoodScale N := mul_nonneg (mul_nonneg hB0.le (zero_le_one.trans hLm1)) hp0
    have e1 : CC * Lm * likelihoodScale N = Cc * Lm * likelihoodScale N + Cd * Lm * likelihoodScale N +
        B * Lm * likelihoodScale N := by rw [hCC]; ring
    rw [← hLm, e1]
    linarith
  refine ⟨O1 ∪ Od, hOcard, fun S S' _ hSO hSS hCo Λ₁ hΛ z hz => ?_⟩
  have hSO1 : ∀ r ∈ S, r ∉ O1 := fun r hr h => hSO r hr (Finset.mem_union_left _ h)
  have hSOd : ∀ r ∈ S, r ∉ Od := fun r hr h => hSO r hr (Finset.mem_union_right _ h)
  have hsw : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hCo.speed _ (hSS hi)
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  refine (tasm_sum_shell F L back Z κ hκ0.le (ypos F L back Z) z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ((((S.erase i).erase j).filter (Chg F L back Z (Ct * logScale N ^ mt) i)).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _)).trans ?_
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = tasm_tri S (Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T'))
      (fun i _ k => Chg F L back Z (Ct * logScale N ^ mt) i k) := ⟨_, rfl⟩
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j then
      ((((S.erase i).erase j).filter (Chg F L back Z (Ct * logScale N ^ mt) i)).card : ℝ) else 0) = (𝒯.card : ℝ) := by
    rw [h𝒯, ← tasm_card_triples]
    push_cast
    congr!
  refine (mul_le_mul_of_nonneg_left (le_of_eq (?_ : _ = (𝒯.card : ℝ))) hq0).trans ?_
  · rw [← hsum]
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, q = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  have hmem : ∀ τ ∈ 𝒯, Function.Injective τ ∧ (∀ i, τ i ∈ S) ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
      mlt_chgE F N (L.I.from' back) Λ' (Z (τ 0)) (Z (τ 2)) := by
    intro τ hτ
    rw [h𝒯] at hτ
    obtain ⟨h1, h2, h4, h5⟩ := tasm_mem_tri.1 hτ
    exact ⟨h1, h2, h4, hmono _ _ ((mlt_chg_iff F L back Z _ _ _).1 h5)⟩
  have hD3 : ∀ v : Fin N, (𝒯.filter fun τ => ∃ i, τ i = v).card ≤ 3 * (q * 4) := by
    obtain ⟨Ac, hAc⟩ : ∃ Ac : Fin N → Finset (Fin N), Ac = fun r =>
        if r ∈ S' then F.ccomp (L.I.from' back) Z 20 r else ∅ := ⟨_, rfl⟩
    obtain ⟨Bn, hBn⟩ : ∃ Bn : Fin N → Finset (Fin N), Bn = fun r => Finset.univ.filter fun k =>
        k ∉ Od ∧ k ≠ r ∧ mlt_chgE F N (L.I.from' back) Λ' (Z r) (Z k) := ⟨_, rfl⟩
    have hAcc : ∀ r, (Ac r).card ≤ q := by
      intro r
      rw [hAc, hqd]
      simp only
      split_ifs with h
      · have := (hCo.comp r h).trans (Nat.le_ceil _)
        exact_mod_cast this
      · simp
    have hBc : ∀ r ∈ S, (Bn r).card ≤ 4 := by
      intro r hr
      have h := hdeg r (hSOd r hr)
      rw [hBn]
      rw [hΛ']
      exact h.le
    refine tasm_deg3 Ac Bn q 4 𝒯 (fun τ hτ => ?_) (fun τ _ => ⟨hAcc _, hAcc _⟩)
      (fun τ hτ => ⟨hBc _ ((hmem τ hτ).2.1 0), hBc _ ((hmem τ hτ).2.1 2)⟩)
    obtain ⟨hinj, hm, hfine, hch⟩ := hmem τ hτ
    have hfa := tasm_fine_adj F L back Z P Bs T pad Cf cf κ z' _ hS hL hκ0.le hρ hz'ρ _ _ hfine
    have h02 : τ 2 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAc]; simp only [hSS (hm 0), if_true]; exact hfa.1
    · rw [hAc]; simp only [hSS (hm 1), if_true]; exact hfa.2
    · rw [hBn]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSOd _ (hm 2), h02, hch⟩
    · rw [hBn]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSOd _ (hm 0), h02.symm, mlt_chgE_comm hch⟩
  have hc := hcount () z' hz' 𝒯 (fun τ hτ i => hSO1 _ ((hmem τ hτ).2.1 i))
    (fun τ hτ => by
      obtain ⟨hinj, hm, hfine, hch⟩ := hmem τ hτ
      refine ⟨hinj, hfine, ?_⟩
      rw [hQ]
      exact ⟨hsw _ (hm 0), hsw _ (hm 1), hEsub _ _ hch⟩)
    _ hD3
  refine (mul_le_mul_of_nonneg_left hc hq0).trans ?_
  -- arithmetic
  have hqr : (q : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C₀ * logScale N ^ m₀ from mul_nonneg hC₀.le (pow_nonneg hL0 _))).le
    have h2 : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
    rw [hqd]; linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 2 * L.ℓ * scTau N * scRf N ^ 2 * GG N ^ 4 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hN0.le _) hℓ0.le) hτ.le) (sq_nonneg _))
      (pow_nonneg hG0.le _)
  have e1 : 2 * (charge N / z') * (Cc * ((z' / scRf N) ^ 2 * M) * ((3 * (q * 4) : ℕ) : ℝ)) =
      (144000 * Cc * Cp * C₂ * Ct' ^ 4) * (logScale N ^ (4 * mt + 4) * q) * (Y * z') := by
    rw [hq, hM, hD1, hD2, hY]
    push_cast
    rw [show logScale N ^ (4 * mt + 4) = logScale N ^ (4 * mt + 2) * logScale N ^ 2 by rw [← pow_add]]
    field_simp
    ring
  have e2 : (N : ℝ) * L.ℓ * scRho N * (ff N * GG N ^ 4) = Y * scRho N := by
    rw [hY]; unfold ff; ring
  rw [e1, e2]
  have h1 : (144000 * Cc * Cp * C₂ * Ct' ^ 4) * (logScale N ^ (4 * mt + 4) * q) ≤ Λ₁ := by
    refine le_trans ?_ hΛ
    have h2 : logScale N ^ (4 * mt + 4) * q ≤ (C₀ + 1) * logScale N ^ (mc + 4 * mt + 4 + m₀) := by
      refine (mul_le_mul_of_nonneg_left hqr (pow_nonneg hL0 _)).trans ?_
      have h3' : logScale N ^ (4 * mt + 4) * logScale N ^ m₀ ≤ logScale N ^ (mc + 4 * mt + 4 + m₀) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
      have := mul_le_mul_of_nonneg_left h3' (show 0 ≤ C₀ + 1 by linarith)
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have e3 : (144000 * Cc * Cp * C₂ * Ct' ^ 4) * ((C₀ + 1) * logScale N ^ (mc + 4 * mt + 4 + m₀)) =
        B * logScale N ^ (mc + 4 * mt + 4 + m₀) := by rw [hB]; ring
    rw [e3]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)
    rw [hCC]; exact le_add_of_nonneg_left (by positivity)
  have h0 : 0 ≤ (144000 * Cc * Cp * C₂ * Ct' ^ 4) * (logScale N ^ (4 * mt + 4) * q) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg _))
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hz'ρ hY0) (mul_nonneg hY0 hz'0.le) (h0.trans h1)

end ChaosF.Proofs
