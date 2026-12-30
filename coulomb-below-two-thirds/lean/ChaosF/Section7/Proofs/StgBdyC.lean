module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgBdyB
public import ChaosF.Section7.Proofs.StgBdyTime

/-! # Point B0 (a): the fixed-time mass with `4 σ u ≤ K R`, and the times with the position bound (Job STG, bdybrief C)

`stg_fix_mass_K`: `stg_fix_mass` for any `4 σ u ≤ K R` (the distance is then `≤ (20 + K) R`).
`stg_bdy_time2`: `stg_bdy_time` with the extra conclusion `‖rel t₁‖.1 ≤ 2y`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- **Fixed-time mass with a general radius** (point B0 (a)): `stg_fix_mass` under `4 σ u ≤ K R`. -/
theorem stg_fix_mass_K (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s b σ u : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → F.α ≤ b → b ≤ F.θ → 0 ≤ σ → scBf N / 4 ≤ u →
      4 * σ * u ≤ K * scRf N →
      (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f s)
        (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ 2 * scRf N ^ 3 * u ^ 3) := by
  obtain ⟨Cq, hCq, Nf, hf⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨Nw, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨Ns, hs⟩ := stg_scale_facts Cf
  have h20 : 0 < 20 + K := by linarith
  obtain ⟨Nb, hb⟩ := tasm_pow_le (20 + K) (-501919) (-190194) (by norm_num)
  refine ⟨Cq * (20 + K) ^ 3 * 64, mul_pos (mul_pos hCq (pow_pos h20 3)) (by norm_num), Nf + Nw + Ns + Nb + 2, ?_⟩
  intro F N s b σ u hN h hαb hbθ hσ hu hσR
  have hN1 : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hτ_len : F.θ - F.α ≤ scTau N := h.ok.length
  have hτpad := (hpad F N s (by omega) h).1
  have hcap : 2 * Cf * scTau N ≤ scBf N / 32 := (hs N (sch1 N) (by omega) le_rfl).1
  have hbK : (20 + K) * scRf N ≤ scBf N * scTau N := by
    have h2 : scBf N * scTau N = powScale (-190194) N := by
      rw [show scBf N = powScale (-90000) N from rfl, show scTau N = powScale (-100194) N from rfl,
        stg_pow_mul _ _ N hN1]
      norm_num
    rw [h2]
    exact hb N (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (20 + K) * scRf N := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 4 * u := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = r / U := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact mul_pos h20 hR
  have hU0 : 0 < U := by rw [hU]; linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact div_pos hr0 hU0
  have hℓU : ℓ * U = r := by rw [hℓ]; exact div_mul_cancel₀ r hU0.ne'
  have hℓτ : ℓ ≤ scTau N := by
    have : r ≤ U * scTau N := by
      rw [hU, hr]
      linarith [mul_le_mul_of_nonneg_right hu hτ.le, hbK]
    rw [hℓ]
    exact (div_le_iff₀ hU0).2 (by linarith [this])
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = max F.α (b - ℓ) := ⟨_, rfl⟩
  have ht1α : F.α ≤ t1 := by rw [ht1]; exact le_max_left _ _
  have hbt1 : t1 ≤ b := by rw [ht1]; exact max_le hαb (by linarith)
  have hbt2 : b ≤ t1 + ℓ := by
    rw [ht1]
    rcases max_cases F.α (b - ℓ) with ⟨hm, hle⟩ | ⟨hm, hlt⟩ <;> rw [hm] <;> linarith
  have ht2τ : t1 + ℓ ≤ F.α + scTau N := by
    rw [ht1]
    rcases max_cases F.α (b - ℓ) with ⟨hm, hle⟩ | ⟨hm, hlt⟩ <;> rw [hm]
    · linarith
    · linarith
  have hw : ∀ j ∈ Icc F.α (F.α + scTau N), j ∈ paddedWindow F.E.T pad := fun j hj =>
    ⟨by linarith [h.ok.start, hj.1], by linarith [h.ok.order, h.ok.stop, hj.2]⟩
  have hsP : s ∈ paddedWindow F.E.T pad := hw s ⟨h.mem.1, by linarith [h.mem.2]⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts h.env.data.toDensData s hsP).1
  have hmeas : MeasurableSet (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)) :=
    stg_fix_coarse_meas s P Bs T pad Cf cf h hτpad b σ u ⟨hαb, hbθ⟩ (fun _ => True)
      (by simp)
  have hsub : ∀ x y : Phase,
      (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        stg_fix_coarse N F s b σ u (n := 0) (fun _ => True) →
      y ∈ {w : Phase | ∃ t ∈ Icc t1 (t1 + ℓ), ‖(F.E.φ t s x).1 - (F.E.φ t s w).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s w).2‖ ≤ U} := by
    intro x y hxy
    have hxy' : (True ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ∧
        ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ≤ 3 * u ∧
        ‖(F.E.φ b s x - F.E.φ b s y).1‖ ≤ 20 * scRf N + 4 * σ * u) := hxy
    obtain ⟨-, -, hv1, hp⟩ := hxy'
    have hN2 : 2 ≤ N := h.two
    let Z : Config N := fun k => if (k : ℕ) = 0 then x else y
    have hZi : Z ⟨0, by omega⟩ = x := by simp [Z]
    have hZj : Z ⟨1, by omega⟩ = y := by simp [Z]
    have hrel : ∀ t, F.rel s Z ⟨0, by omega⟩ ⟨1, by omega⟩ t = F.E.φ t s x - F.E.φ t s y := by
      intro t
      simp only [Pred.rel, Pred.path, hZi, hZj]
    have hcapZ := cap_rel_vel_bound s Z P Bs T pad Cf cf h ⟨0, by omega⟩ ⟨1, by omega⟩ b ⟨hαb, hbθ⟩
    simp only [hrel, Prod.snd_sub] at hcapZ
    rw [Prod.snd_sub] at hv1
    rw [Prod.fst_sub] at hp
    have hvb : ‖(F.E.φ b s x).2 - (F.E.φ b s y).2‖ ≤ U := by
      have h1 := norm_add_le ((F.E.φ b s x).2 - (F.E.φ b s y).2 -
        ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2)) ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2)
      rw [sub_add_cancel] at h1
      rw [hU]
      linarith
    have hpos : ‖(F.E.φ b s x).1 - (F.E.φ b s y).1‖ ≤ r := by
      rw [hr]
      linarith
    exact ⟨b, ⟨hbt1, hbt2⟩, hpos, hvb⟩
  have hfib : ∀ x : Phase, (RepulsiveChaos.markLaw F.E.f s)
      {y | (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)} ≤
      ENNReal.ofReal (Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3))) := by
    intro x
    refine (measure_mono fun y hy => hsub x y hy).trans ?_
    exact hf F N s t1 (t1 + ℓ) r U x (by omega) h ht1α (le_add_of_nonneg_right hℓ0.le) ht2τ hr0 hU0
      (le_of_eq (by rw [show t1 + ℓ - t1 = ℓ by ring, hℓU]))
  have hreal : Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)) ≤
      Cq * (20 + K) ^ 3 * 64 * scRf N ^ 3 * u ^ 3 := by
    have e1 : Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)) = Cq * r ^ 3 * min 1 (U ^ 3) := by
      rw [show t1 + ℓ - t1 = ℓ by ring]
      rw [show Cq * ℓ * r ^ 2 * (U * min 1 (U ^ 3)) = Cq * r ^ 2 * (ℓ * U) * min 1 (U ^ 3) by ring, hℓU]
      ring
    have hm : min 1 (U ^ 3) ≤ U ^ 3 := min_le_right _ _
    have hC0 : 0 ≤ Cq * r ^ 3 := by positivity
    calc _ = Cq * r ^ 3 * min 1 (U ^ 3) := e1
      _ ≤ Cq * r ^ 3 * U ^ 3 := mul_le_mul_of_nonneg_left hm hC0
      _ = Cq * (20 + K) ^ 3 * 64 * scRf N ^ 3 * u ^ 3 := by rw [hr, hU]; ring
  have hNN : (N : ℝ≥0∞) ^ (0 + 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [zero_add, ENNReal.ofReal_pow hn0.le, ENNReal.ofReal_natCast]
  have hX := stg_fubini_two (RepulsiveChaos.markLaw F.E.f s) (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True))
    (ENNReal.ofReal (Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)))) hmeas hfib
  calc (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f s)
        (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True))
      ≤ ENNReal.ofReal ((N : ℝ) ^ 2) * ENNReal.ofReal (Cq * (20 + K) ^ 3 * 64 * scRf N ^ 3 * u ^ 3) := by
        rw [hNN]
        exact mul_le_mul_of_nonneg_left (hX.trans (ENNReal.ofReal_le_ofReal hreal)) zero_le
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (Cq * (20 + K) ^ 3 * 64 * scRf N ^ 3 * u ^ 3)) :=
        (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Cq * (20 + K) ^ 3 * 64 * (N : ℝ) ^ 2 * scRf N ^ 3 * u ^ 3) :=
        ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Times of a boundary pair with the position bound** (point B1, with `‖rel t₁‖.1 ≤ 2y`). -/
theorem stg_bdy_time2 {F : Pred} {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ y z u : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hy : 0 < y) (hyR : scRdir N ≤ y)
    (ha1 : L.I.a ∈ Icc F.α F.θ) (hab : L.I.a ≤ L.I.b) (hsa : L.I.a ≤ L.I.from' back)
    (hsb : L.I.from' back ≤ L.I.b) (hbT : L.I.b ≤ L.T') (hTθ : L.T' ≤ F.θ) (hlen : L.I.b - L.I.a ≤ L.I.h)
    (hCf : 2 * Cf * scTau N ≤ scBf N / 32) (hRτ : 2 * (scRf N / scTau N) ≤ scBf N / 16)
    (hRh : scRf N * L.I.h / scTau N ≤ scRdir N)
    (hu : scBf N / 4 ≤ u) (i j : Fin N)
    (hw1 : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖) (hw2 : ‖(F.rel (L.I.from' back) Z i j F.α).2‖ ≤ 2 * u)
    (hpr : L.I.pr F.E back (Z i) (Z j) ≤ y) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc L.I.b L.T')
    (hf : ‖(F.dz (L.I.from' back) Z i j t₂).1‖ ≤ κ * z) :
    ∃ t₁ ∈ Icc L.I.a L.I.b, t₂ - t₁ ≤ (11 * y + 3 * κ * z) / u ∧
      ‖(F.rel (L.I.from' back) Z i j t₁).1‖ ≤ 2 * y := by
  have hN2 : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hS.two
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN2
  have hτ : 0 < scTau N := by unfold scTau powScale; exact Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := by unfold scRf powScale; exact Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := by unfold scBf powScale; exact Real.rpow_pos_of_pos hn0 _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hκz : 0 ≤ κ * z := mul_nonneg hκ hz
  have hρ : 0 ≤ 2 * (scRf N / scTau N) := by positivity
  have ht1ab : L.I.a ≤ L.I.b := hab
  -- the pair reaches within `2y` at some time `t₁` of the step
  have hne : ((fun v => max (F.E.ε N) ‖(F.rel (L.I.from' back) Z i j v).1‖) '' Icc L.I.a L.I.b).Nonempty :=
    ⟨_, L.I.a, ⟨le_rfl, hab⟩, rfl⟩
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hvlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_of_le_of_lt hpr (by linarith : y < 2 * y))
  have hrel1 : ‖(F.rel (L.I.from' back) Z i j t₁).1‖ < 2 * y := lt_of_le_of_lt (le_max_right _ _) hvlt
  have ht1' : t₁ ∈ Icc F.α F.θ := ⟨le_trans ha1.1 ht₁.1, le_trans ht₁.2 (le_trans hbT hTθ)⟩
  have ht2' : t₂ ∈ Icc F.α F.θ := ⟨le_trans ha1.1 (le_trans hab ht₂.1), le_trans ht₂.2 hTθ⟩
  have ht2s : t₂ ∈ Icc (L.I.from' back) F.θ := ⟨le_trans hsb ht₂.1, le_trans ht₂.2 hTθ⟩
  have hD0 : 0 ≤ t₂ - t₁ := sub_nonneg.2 (le_trans ht₁.2 ht₂.1)
  -- velocity: stays within `Q = 2 Cf τ` of the initial relative velocity
  have hV := cap_rel_vel_bound (L.I.from' back) Z P Bs T pad Cf cf hS i j
  have hg : ∀ v ∈ Icc F.α F.θ, HasDerivWithinAt
      (fun v => (F.rel (L.I.from' back) Z i j v).1 - (v - t₁) • (F.rel (L.I.from' back) Z i j t₁).2)
      ((F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2) (Icc F.α F.θ) v := by
    intro v hv
    have hL : HasDerivAt (fun x : ℝ => (x - t₁) • (F.rel (L.I.from' back) Z i j t₁).2)
        (F.rel (L.I.from' back) Z i j t₁).2 v := by
      simpa using ((hasDerivAt_id' v).sub_const t₁).smul_const (F.rel (L.I.from' back) Z i j t₁).2
    exact ((stg_rel_fst_deriv _ Z P Bs T pad Cf cf hS i j v hv).sub hL).hasDerivWithinAt
  have hgb : ∀ v ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2‖
      ≤ 2 * (2 * Cf * scTau N) := by
    intro v hv
    have e : (F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j t₁).2 =
        ((F.rel (L.I.from' back) Z i j v).2 - (F.rel (L.I.from' back) Z i j F.α).2) -
        ((F.rel (L.I.from' back) Z i j t₁).2 - (F.rel (L.I.from' back) Z i j F.α).2) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hV v hv, hV t₁ ht1'])
  have hmvg := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hgb (convex_Icc _ _) ht1' ht2'
  simp only [sub_self, zero_smul, sub_zero] at hmvg
  rw [Real.norm_of_nonneg hD0] at hmvg
  -- lower bound for the position difference
  have hsplit : ‖(t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2‖ ≤
      ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ +
        2 * (2 * Cf * scTau N) * (t₂ - t₁) := by
    have e2 : (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 =
        ((F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1) -
        ((F.rel (L.I.from' back) Z i j t₂).1 - (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 -
          (F.rel (L.I.from' back) Z i j t₁).1) := by abel
    rw [e2]
    linarith [norm_sub_le ((F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1)
      ((F.rel (L.I.from' back) Z i j t₂).1 - (t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2 -
          (F.rel (L.I.from' back) Z i j t₁).1)]
  have hVw : ‖(F.rel (L.I.from' back) Z i j F.α).2‖ - 2 * Cf * scTau N ≤ ‖(F.rel (L.I.from' back) Z i j t₁).2‖ := by
    have := norm_sub_norm_le (F.rel (L.I.from' back) Z i j F.α).2 (F.rel (L.I.from' back) Z i j t₁).2
    rw [norm_sub_rev] at this
    linarith [hV t₁ ht1']
  have hlow : (t₂ - t₁) * (‖(F.rel (L.I.from' back) Z i j F.α).2‖ - 2 * Cf * scTau N) ≤
      ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ + 2 * (2 * Cf * scTau N) * (t₂ - t₁) := by
    have h1 := mul_le_mul_of_nonneg_left hVw hD0
    have h2 : ‖(t₂ - t₁) • (F.rel (L.I.from' back) Z i j t₁).2‖ = (t₂ - t₁) * ‖(F.rel (L.I.from' back) Z i j t₁).2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hD0]
    linarith
  -- upper bound for the position difference
  have hz2 := stg_bdy_pos (L.I.from' back) Z P Bs T pad Cf cf hS i j t₂ ht2s
  have hup1 : ‖(F.rel (L.I.from' back) Z i j t₂).1‖ ≤ κ * z + 2 * (scRf N / scTau N) * (t₂ - L.I.from' back) := by
    have htri := norm_sub_le (F.dz (L.I.from' back) Z i j t₂).1
      ((F.dz (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₂).1)
    rw [sub_sub_cancel] at htri
    linarith
  have hts : t₂ - L.I.from' back ≤ (t₂ - t₁) + L.I.h := by linarith [ht₁.2, ht₁.1]
  have hup : ‖(F.rel (L.I.from' back) Z i j t₂).1 - (F.rel (L.I.from' back) Z i j t₁).1‖ ≤
      κ * z + 2 * (scRf N / scTau N) * (t₂ - t₁) + 4 * y := by
    have htri := norm_sub_le (F.rel (L.I.from' back) Z i j t₂).1 (F.rel (L.I.from' back) Z i j t₁).1
    have hm := mul_le_mul_of_nonneg_left hts hρ
    have hRh2 : 2 * (scRf N / scTau N) * L.I.h ≤ 2 * y := by
      have : 2 * (scRf N / scTau N) * L.I.h = 2 * (scRf N * L.I.h / scTau N) := by ring
      rw [this]; linarith
    nlinarith
  -- conclusion
  have hw : u ≤ ‖(F.rel (L.I.from' back) Z i j F.α).2‖ := hw1
  have hcomb : (t₂ - t₁) * (u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N)) ≤ κ * z + 4 * y := by
    nlinarith
  have hfin : (t₂ - t₁) * (3 * u / 8) ≤ κ * z + 4 * y := by
    have h3 : u - 3 * (2 * Cf * scTau N) - 2 * (scRf N / scTau N) ≥ 3 * u / 8 := by
      linarith
    nlinarith
  refine ⟨t₁, ht₁, ?_, hrel1.le⟩
  rw [le_div_iff₀ hu0]
  nlinarith


end ChaosF.Proofs
