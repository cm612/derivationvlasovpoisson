module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MktThirdMass
public import ChaosF.Section7.Proofs.MktMass
public import ChaosF.Section7.Proofs.MktVel
public import ChaosF.Section7.Proofs.TwoVisitFlow
public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # Job MKt, clause `third`: the fibre of the fine partner with a launch restriction -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- **Fibre of the fine partner with a launch restriction**: the visit happens at a time `≲ D / |Δv|` from the launch. -/
theorem mkt_fibre_launch (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s D h' : ℝ) (x : Phase), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      scRf N ≤ h' → h' ≤ powScale (-204288) N → 0 ≤ D → D ≤ 41 * logScale N ^ 2 * h' →
      RepulsiveChaos.markLaw F.E.f s {y | mkt_third_p F N s D x y} ≤
        ENNReal.ofReal (C * logScale N ^ 9 * h' * scRf N ^ 2) := by
  obtain ⟨C, hC, N₁, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₂, hvel⟩ := mkt_vel_launch Cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hlog⟩ := tasm_log_le 10000 (by norm_num) 2 (1 / 100) (by norm_num)
  refine ⟨C * 2000000000 * 14, by positivity, N₁ + N₂ + N₃ + N₄ + N₅ + 4,
    fun F N s D h' x hN hS hRh hh' hD0 hD => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, hLlog⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hτpad := (hpad F N s (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have := (hscales N (by omega) hS.two).1
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    linarith
  have hh'0 : 0 < h' := hR.trans_le hRh
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : s ∈ Icc F.α (F.α + scTau N) := hwin hS.mem
  have hsθ := hS.mem
  have hαθ : F.α ≤ F.θ := hsθ.1.trans hsθ.2
  have hppos := hS.env.data.pad_pos
  have hsp : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hS.ok.start, hs.1], by linarith [hS.ok.stop, hsθ.2]⟩
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts hS.env.data.toDensData s hsp).1
  -- speeds
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = scBf N / 8 := ⟨_, rfl⟩
  have hlo0 : 0 < lo := by rw [hlo]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 * (20 * scRf N + D) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; linarith
  have hEb : E ≤ 183 * (logScale N ^ 2 * h') := by
    have h1 := mul_le_mul_of_nonneg_left hL2 hh'0.le
    rw [hE]
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKlog : (K : ℝ) ≤ 14 * logScale N := by
    have : (K : ℝ) ≤ 14 * Real.log N := by
      rw [hK]
      refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
      norm_num
    linarith
  -- window lengths
  obtain ⟨len, hlen⟩ : ∃ len : ℕ → ℝ, len = fun k => 2 * (E / (lo * 2 ^ k)) := ⟨_, rfl⟩
  have hlenτ : ∀ k, len k ≤ scTau N := by
    intro k
    have hk : lo ≤ lo * 2 ^ k := le_mul_of_one_le_right hlo0.le (one_le_pow₀ (by norm_num))
    have h1 : len k ≤ 2 * (E / lo) := by
      rw [hlen]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hE0.le hlo0 hk) (by norm_num)
    refine h1.trans ?_
    have h2 : 2 * (E / lo) = 16 * E / scBf N := by rw [hlo]; field_simp; ring
    rw [h2, div_le_iff₀ hB]
    have h3' : 10000 * logScale N ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := hlog N (by omega)
    have h4 : (N : ℝ) ^ ((1 : ℝ) / 100) * powScale (-204288) N ≤ scTau N * scBf N := by
      unfold scTau scBf powScale
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
    have h5 : 10000 * logScale N ^ 2 * h' ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * powScale (-204288) N :=
      mul_le_mul h3' hh' hh'0.le (Real.rpow_nonneg hN0.le _)
    have h6 : 16 * E ≤ 10000 * logScale N ^ 2 * h' := by
      have : 0 ≤ logScale N ^ 2 * h' := mul_nonneg (by positivity) hh'0.le
      linarith
    exact h6.trans (h5.trans h4)
  have hlen0 : ∀ k, 0 < len k := fun k => by
    rw [hlen]
    exact mul_pos (by norm_num) (div_pos hE0 (mul_pos hlo0 (pow_pos (by norm_num) _)))
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun k => min (max F.α (s - len k / 2)) (F.α + scTau N - len k) := ⟨_, rfl⟩
  have haα : ∀ k, F.α ≤ a k := fun k => by
    rw [ha]; exact le_min (le_max_left _ _) (by linarith [hlenτ k])
  have haτ : ∀ k, a k + len k ≤ F.α + scTau N := fun k => by
    have : a k ≤ F.α + scTau N - len k := by rw [ha]; exact min_le_right _ _
    linarith
  have hcover : ∀ k, ∀ t ∈ Icc F.α F.θ, |t - s| ≤ len k / 2 → t ∈ Icc (a k) (a k + len k) := by
    intro k t ht hts
    obtain ⟨h1, h2⟩ := abs_le.1 hts
    refine ⟨?_, ?_⟩
    · rw [ha]
      exact (min_le_left _ _).trans (max_le ht.1 (by linarith))
    · have h3' : t - len k ≤ a k := by
        rw [ha]
        refine le_min (le_trans ?_ (le_max_right _ _)) (by linarith [(hwin ht).2])
        have := hlen0 k
        linarith
      linarith
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set Phase, V = fun k => {y | ‖x.2‖ ≤ logScale N ^ 2 ∧ ‖y.2‖ ≤ logScale N ^ 2 ∧
      lo * 2 ^ k ≤ 3 * logScale N ^ 2 ∧
      ∃ t ∈ Icc (a k) (a k + len k), ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s y).2‖ ≤ 4 * (lo * 2 ^ k)} := ⟨_, rfl⟩
  have hsub : {y | mkt_third_p F N s D x y} ⊆ ⋃ k ∈ Finset.range K, V k := by
    intro y hy
    obtain ⟨hx2, hy2, hxy, hfast, t, ht, hvis⟩ := hy
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖x.2 - y.2‖ := ⟨_, rfl⟩
    have hself : ∀ z : Phase, F.E.φ s s z = z := fun z => hS.env.flow.self s hsp z
    have hd1 : ∀ t ∈ Icc F.α F.θ, ‖((F.E.φ t s x).2 - (F.E.φ t s y).2) - (x.2 - y.2)‖ ≤ scBf N / 8 := by
      intro t ht
      have h1 := hvel F N P Bs T pad cf s x y t (by omega) hS ht
      have h2 := hvel F N P Bs T pad cf s x y s (by omega) hS hsθ
      simp only [hself, Prod.snd_sub] at h1 h2
      have h4 := norm_sub_le_norm_sub_add_norm_sub ((F.E.φ t s x).2 - (F.E.φ t s y).2)
        ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2) (x.2 - y.2)
      rw [norm_sub_rev ((F.E.φ F.α s x).2 - _) (x.2 - y.2)] at h4
      linarith
    have hdlo : 3 / 16 * scBf N ≤ d := by
      have h2 := hvel F N P Bs T pad cf s x y s (by omega) hS hsθ
      simp only [hself, Prod.snd_sub] at h2
      simp only [Prod.snd_sub] at hfast
      have h4 := norm_le_norm_add_norm_sub' ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2) (x.2 - y.2)
      rw [norm_sub_rev ((F.E.φ F.α s x).2 - _) (x.2 - y.2)] at h4
      rw [hd]
      linarith
    have hdlo' : lo ≤ d := by rw [hlo]; linarith
    have hd2 : d ≤ 2 * logScale N ^ 2 := by
      rw [hd]; exact (norm_sub_le _ _).trans (by linarith)
    have hdN : d ≤ lo * (N : ℝ) ^ (6 : ℝ) := by
      refine hd2.trans ?_
      have h1 : (N : ℝ)⁻¹ ≤ scBf N := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
      have h2 : logScale N ≤ 2 * N := Real.log_le_self (by positivity)
      have h3' : (64 : ℝ) ≤ (N : ℝ) ^ 4 :=
        (show (64 : ℝ) ≤ 3 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h3) 4)
      have h4 := pow_le_pow_left₀ hL0 h2 2
      have h5 : (N : ℝ)⁻¹ / 8 ≤ lo := by rw [hlo]; linarith
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (pow_nonneg hN0.le _))
      have e1 : (N : ℝ)⁻¹ / 8 * (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) / 8 := by field_simp
      rw [e1]
      have h6 := mul_le_mul_of_nonneg_right h3' hN0.le
      have h7 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 * N := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hN1 (by norm_num)
      have h8 : 64 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 * N := by
        have := mul_le_mul_of_nonneg_right h3' (sq_nonneg (N : ℝ))
        have h9 : (N : ℝ) ^ 4 * (N : ℝ) ^ 2 = (N : ℝ) ^ 4 * N * N := by ring
        have h10 : (N : ℝ) ^ 4 * N * 1 ≤ (N : ℝ) ^ 4 * N * N :=
          mul_le_mul_of_nonneg_left hN1 (by positivity)
        have h11 : (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := by ring
        have h12 : (64 : ℝ) * N ^ 2 ≤ N ^ 3 * N ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (show (64 : ℝ) ≤ 4 ^ 3 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 4 ≤ N by omega)) 3)
        refine h12.trans (le_of_eq (by ring))
      nlinarith
    obtain ⟨k, hk, he1, he2⟩ := tasm_dyadic N h3 6 lo d hlo0 hdlo' hdN
    rw [← hK] at hk
    refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
    rw [hV]
    have hwk : 0 < lo * 2 ^ k := mul_pos hlo0 (pow_pos (by norm_num) _)
    have he2' : d ≤ 2 * (lo * 2 ^ k) := he2.trans (le_of_eq (by rw [pow_succ]; ring))
    refine ⟨hx2, hy2, by linarith, t, hcover k t ht ?_, ?_, ?_⟩
    · -- the visit is close to the launch
      have htI := hwin ht
      have hmv : ‖((F.E.φ t s x).1 - (F.E.φ t s y).1) - (x.1 - y.1) - (t - s) • (x.2 - y.2)‖ ≤
          scBf N / 8 * |t - s| := by
        have hI : uIcc s t ⊆ Icc F.α F.θ := uIcc_subset_Icc hsθ ht
        have hwinp (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
          ⟨by linarith [hS.ok.start, hu.1], by linarith [hS.ok.stop, hu.2]⟩
        have hd' (z : Phase) (u : ℝ) (hu : u ∈ uIcc s t) :
            HasDerivAt (fun u => (F.E.φ u s z).1) (F.E.φ u s z).2 u :=
          (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
            (hS.env.flow.deriv s hsp u (hwinp u (hI hu)) z)
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => (F.E.φ u s x).1 - (F.E.φ u s y).1 - (u - s) • (x.2 - y.2)) (s := uIcc s t)
          (f' := fun u => (F.E.φ u s x).2 - (F.E.φ u s y).2 - (x.2 - y.2)) (C := scBf N / 8)
          (fun u hu => by
            have h1 := ((hasDerivAt_id u).sub_const s).smul_const (x.2 - y.2)
            rw [one_smul] at h1
            exact (((hd' x u hu).sub (hd' y u hu)).sub h1).hasDerivWithinAt)
          (fun u hu => hd1 u (hI hu)) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
        simp only [hself, sub_self, zero_smul, sub_zero, Real.norm_eq_abs] at hm
        refine le_trans (le_of_eq ?_) hm
        congr 1
        abel
      have h1 : d * |t - s| ≤ ‖(t - s) • (x.2 - y.2)‖ := by
        rw [norm_smul, Real.norm_eq_abs, hd, mul_comm]
      have h2 : ‖(F.E.φ t s x).1 - (F.E.φ t s y).1‖ ≤ 20 * scRf N := by
        simpa only [Prod.fst_sub] using hvis
      have h3' : ‖(t - s) • (x.2 - y.2)‖ ≤ 20 * scRf N + D + scBf N / 8 * |t - s| := by
        have e1 : (t - s) • (x.2 - y.2) = ((F.E.φ t s x).1 - (F.E.φ t s y).1) - (x.1 - y.1) -
            (((F.E.φ t s x).1 - (F.E.φ t s y).1) - (x.1 - y.1) - (t - s) • (x.2 - y.2)) := by abel
        rw [e1]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h2 hxy)) hmv)
      have h4 : d / 3 * |t - s| ≤ 20 * scRf N + D := by
        have h5 := mul_le_mul_of_nonneg_right (show scBf N / 8 ≤ 2 / 3 * d by linarith) (abs_nonneg (t - s))
        linarith
      have h6 : lo * 2 ^ k * |t - s| ≤ E := by
        have := mul_le_mul_of_nonneg_right he1 (abs_nonneg (t - s))
        rw [hE]; linarith
      rw [hlen]
      change |t - s| ≤ 2 * (E / (lo * 2 ^ k)) / 2
      rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), le_div_iff₀ hwk, mul_comm]
      exact h6
    · simpa only [Prod.fst_sub] using hvis
    · have h1 := hd1 t ht
      have h2 := norm_le_norm_add_norm_sub' ((F.E.φ t s x).2 - (F.E.φ t s y).2) (x.2 - y.2)
      have h3' : scBf N / 8 ≤ lo * 2 ^ k := by
        rw [← hlo]; exact le_mul_of_one_le_right hlo0.le (one_le_pow₀ (by norm_num))
      rw [← hd] at h2
      linarith
  have hbound : ∀ k, RepulsiveChaos.markLaw F.E.f s (V k) ≤
      ENNReal.ofReal (C * 2000000000 * (logScale N ^ 8 * h' * scRf N ^ 2)) := by
    intro k
    by_cases hk : lo * 2 ^ k ≤ 3 * logScale N ^ 2
    swap
    · have : V k = ∅ := by
        rw [hV]; ext y; simp [hk]
      rw [this]; simp
    have hwk : 0 < lo * 2 ^ k := mul_pos hlo0 (pow_pos (by norm_num) _)
    have hU : 0 < 4 * (lo * 2 ^ k) := by linarith
    have hr : 20 * scRf N ≤ (a k + len k - a k) * (4 * (lo * 2 ^ k)) := by
      rw [add_sub_cancel_left, hlen]
      change 20 * scRf N ≤ 2 * (E / (lo * 2 ^ k)) * (4 * (lo * 2 ^ k))
      have e1 : 2 * (E / (lo * 2 ^ k)) * (4 * (lo * 2 ^ k)) = 8 * E := by field_simp; ring
      rw [e1, hE]
      linarith
    have h1 := hfib F N s (a k) (a k + len k) (20 * scRf N) (4 * (lo * 2 ^ k)) x (by omega) hS (haα k)
      (by linarith [hlen0 k]) (haτ k) (by positivity) hU hr
    refine (measure_mono (fun y hy => ?_)).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hV] at hy
      exact hy.2.2.2
    rw [add_sub_cancel_left]
    have hmin : (4 * (lo * 2 ^ k)) * min 1 ((4 * (lo * 2 ^ k)) ^ 3) ≤ (4 * (lo * 2 ^ k)) ^ 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((4 * (lo * 2 ^ k)) ^ 3)) hU.le
      exact this.trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left hmin
      (show 0 ≤ C * len k * (20 * scRf N) ^ 2 from mul_nonneg (mul_nonneg hC.le (hlen0 k).le) (sq_nonneg _))
    refine h2.trans ?_
    have e1 : C * len k * (20 * scRf N) ^ 2 * (4 * (lo * 2 ^ k)) ^ 4 =
        C * 204800 * (E * (lo * 2 ^ k) ^ 3 * scRf N ^ 2) := by
      rw [hlen]
      change C * (2 * (E / (lo * 2 ^ k))) * (20 * scRf N) ^ 2 * (4 * (lo * 2 ^ k)) ^ 4 = _
      field_simp
      ring
    rw [e1]
    have h3' : (lo * 2 ^ k) ^ 3 ≤ 27 * logScale N ^ 6 :=
      (pow_le_pow_left₀ hwk.le hk 3).trans (le_of_eq (by ring))
    have h4 : E * (lo * 2 ^ k) ^ 3 ≤ 183 * (logScale N ^ 2 * h') * (27 * logScale N ^ 6) :=
      mul_le_mul hEb h3' (pow_nonneg hwk.le _) (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hh'0.le))
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (scRf N))
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C * 204800 by positivity)
    refine h6.trans ?_
    have h7 : 0 ≤ C * (logScale N ^ 8 * h' * scRf N ^ 2) :=
      mul_nonneg hC.le (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hh'0.le) (sq_nonneg _))
    have e2 : C * 204800 * (183 * (logScale N ^ 2 * h') * (27 * logScale N ^ 6) * scRf N ^ 2) =
        1011916800 * (C * (logScale N ^ 8 * h' * scRf N ^ 2)) := by ring
    rw [e2]
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hbound k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h0 : 0 ≤ C * 2000000000 * (logScale N ^ 8 * h' * scRf N ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hh'0.le) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hKlog h0).trans (le_of_eq (by ring))

end ChaosF.Proofs
