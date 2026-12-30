module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgParFarA

/-! # Class lemma for the fine pairs with a predictor distance in `[R, y]`: at most `C N² y z² u³ D` of them. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- **Far pairs**: after removal of `C log^m N · p` labels, the fine pairs of a class `(u, y)` with `R ≤ pr ≤ y`
and launch relative speed in `[u/2, 4u]` number at most `C N² max(y,R) z² u³ D`. -/
theorem stg_far (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (a : ℝ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → (∃ Λl : ℝ, L.Ok F Λl) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (u y : ι → ℝ), (∀ e, scBf N / 4 ≤ u e) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, z ≤ scRho N → ∀ 𝒮 : Finset (Fin (0 + 2) → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                u e / 2 ≤ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ∧ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ≤ 4 * u e ∧
                scRf N ≤ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ y e) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 * D := by
  obtain ⟨Ct, hCt, m, N₁, hcl⟩ := tcl_class P hP Bs T pad Cf cf κ hκ 0 a ha q₀ C₁ m₁
  obtain ⟨Cm, hCm, N₂, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₃, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨N₄, hpr⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₅, hsmall⟩ := tasm_pow_le 32 (-501919) (-190194) (by norm_num)
  refine ⟨Ct * (64000000 * Cm + 1), by positivity, m, N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L back hN hS hL ι _ hι hιlog u y hu
  obtain ⟨Λl, hL⟩ := hL
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hτpad, hsm, hlog, hκρ⟩ := hsc F N _ (by omega) hS
  obtain ⟨hexp, -⟩ := hpr N (by omega) hS.two
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hCf := hS.env.data.C_pos
  have hτbf : 32 * scRf N ≤ scTau N * scBf N := by
    have h1 := hsmall N (by omega)
    have e : powScale (-190194) N = scTau N * scBf N := by
      unfold scTau scBf powScale
      rw [← Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    rw [e] at h1
    exact h1
  have hab := hL.order
  have ha1 : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  have hαb : F.α ≤ L.I.b := hL.start.trans hab
  have hθ : F.θ ≤ F.α + scTau N := by linarith [hS.ok.length]
  have hu0 : ∀ e, 0 < u e := fun e => lt_of_lt_of_le (by linarith) (hu e)
  have hCu : ∀ e, 2 * (Cf * scTau N) ≤ u e := fun e => by
    have := hu e
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ι → ℝ, Y = fun e => max (y e) (scRf N) := ⟨_, rfl⟩
  have hYR : ∀ e, scRf N ≤ Y e := fun e => by rw [hY]; exact le_max_right _ _
  have hYy : ∀ e, y e ≤ Y e := fun e => by rw [hY]; exact le_max_left _ _
  have hY0 : ∀ e, 0 < Y e := fun e => hR.trans_le (hYR e)
  obtain ⟨l, hl⟩ : ∃ l : ι → ℝ, l = fun e => min (scTau N) (100 * Y e / u e) := ⟨_, rfl⟩
  have hl0 : ∀ e, 0 < l e := fun e => by
    rw [hl]
    exact lt_min hτ (div_pos (by linarith [hY0 e]) (hu0 e))
  have hlτ : ∀ e, l e ≤ scTau N := fun e => by rw [hl]; exact min_le_left _ _
  have hlY : ∀ e, l e ≤ 100 * Y e / u e := fun e => by rw [hl]; exact min_le_right _ _
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ι → ℝ, t₀ = fun e => min L.I.b (F.α + scTau N - l e) := ⟨_, rfl⟩
  have ht₀α : ∀ e, F.α ≤ t₀ e := fun e => by
    rw [ht₀]
    exact le_min hαb (by linarith [hlτ e])
  have ht₀b : ∀ e, t₀ e ≤ L.I.b := fun e => by rw [ht₀]; exact min_le_left _ _
  have ht₀τ : ∀ e, t₀ e + l e ≤ F.α + scTau N := fun e => by
    rw [ht₀]
    linarith [min_le_right L.I.b (F.α + scTau N - l e)]
  have hs : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₀ e) (t₀ e + l e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    have h1 := ht₀α e
    have h2 := ht₀τ e
    have h3 : scTau N ≤ pad := hτpad.trans (by linarith)
    have h4 := hS.ok.order
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.stop, ht.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 2 * (64000000 * Cm * Y e * scRf N ^ 2 * u e ^ 3) :=
    ⟨_, rfl⟩
  have hM0 : ∀ e, 0 ≤ M e := fun e => by
    have := hY0 e
    have := hu0 e
    rw [hMdef]
    positivity
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ι → ℝ, t₂ = fun e => min F.θ (L.I.b + 100 * Y e / u e) := ⟨_, rfl⟩
  have hbθ : L.I.b ≤ F.θ := hL.suffix.trans hL.stop
  have ht₂θ : ∀ e, t₂ e ≤ F.θ := fun e => by rw [ht₂]; exact min_le_left _ _
  have hsub2 : ∀ e, Icc L.I.b (t₂ e) ⊆ Icc (t₀ e) (t₀ e + l e) := fun e t ht => by
    refine ⟨(ht₀b e).trans ht.1, ?_⟩
    have h1 : t ≤ L.I.b + 100 * Y e / u e := by
      have := ht.2
      rw [ht₂] at this
      exact this.trans (min_le_right _ _)
    have h2 : t ≤ F.α + scTau N := (ht.2.trans (ht₂θ e)).trans hθ
    rcases min_choice L.I.b (F.α + scTau N - l e) with h | h
    · have e0 : t₀ e = L.I.b := by rw [ht₀]; exact h
      rw [e0, hl]
      dsimp only
      rcases min_choice (scTau N) (100 * Y e / u e) with h' | h' <;> rw [h']
      · linarith
      · exact h1
    · have e0 : t₀ e = F.α + scTau N - l e := by rw [ht₀]; exact h
      rw [e0]
      linarith
  have hI2 : ∀ e, Icc L.I.b (t₂ e) ⊆ paddedWindow F.E.T pad := fun e => (hsub2 e).trans (hI e)
  have hcond : ∀ e : ι, MeasurableSet {w | stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (20 * scRf N) (4 * u e) N w →
        stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    refine ⟨stg_farQ_meas hS.env.flow hs _ _ _ _ (hI2 e), ?_, hM0 e, ?_⟩
    · rintro w ξ hξ ⟨hv, t, ht, hx⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h1 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 1 = ((w 1).1 + scRf N • ξ, (w 1).2) :=
        Function.update_self _ _ _
      unfold stg_farQ
      rw [h0, h1]
      refine ⟨hv, t, ht, ?_⟩
      have htθ : t ∈ Icc F.α F.θ := ⟨hαb.trans ht.1, ht.2.trans (ht₂θ e)⟩
      have := stg_shift3 (L.I.from' back) P Bs T pad Cf cf hS hexp (w 0) (w 1) ξ hξ t htθ
      linarith
    · have hfibre : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f (L.I.from' back)
          {z : Phase | ‖x.2 - z.2‖ ≤ 4 * u e ∧ ∃ t ∈ Icc L.I.b (t₂ e),
            ‖(F.E.φ t (L.I.from' back) x).1 - (F.E.φ t (L.I.from' back) z).1‖ ≤ 32 * scRf N} ≤
          ENNReal.ofReal (64000000 * Cm * Y e * scRf N ^ 2 * u e ^ 3) := by
        intro x
        have hU : 0 < 5 * u e := by linarith [hu0 e]
        have hrl : 32 * scRf N ≤ (t₀ e + l e - t₀ e) * (5 * u e) := by
          rw [add_sub_cancel_left, hl]
          dsimp only
          rcases min_choice (scTau N) (100 * Y e / u e) with h | h <;> rw [h]
          · have h1 := mul_le_mul_of_nonneg_left (show scBf N ≤ 5 * u e by linarith [hu e]) hτ.le
            exact hτbf.trans h1
          · have e1 : 100 * Y e / u e * (5 * u e) = 500 * Y e := by
              have := (hu0 e).ne'
              field_simp
              ring
            rw [e1]
            linarith [hYR e, hY0 e]
        have hm := hfib F N (L.I.from' back) (t₀ e) (t₀ e + l e) (32 * scRf N) (5 * u e) x (by omega) hS
          (ht₀α e) (by linarith [hl0 e]) (ht₀τ e) (by linarith) hU hrl
        refine (measure_mono ?_).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
        · rintro z ⟨hv, t, ht', hx⟩
          have ht := hsub2 e ht'
          refine ⟨t, ht, hx, ?_⟩
          have htw : t ∈ Icc F.α (F.α + scTau N) := ⟨(ht₀α e).trans ht.1, ht.2.trans (ht₀τ e)⟩
          have h1 := stg_pair_motion F (L.I.from' back) P Bs T pad Cf cf hS hτpad x z t htw
          have h2 := norm_le_norm_add_norm_sub' ((F.E.φ t (L.I.from' back) x).2 -
            (F.E.φ t (L.I.from' back) z).2) (x.2 - z.2)
          linarith [hCu e]
        · rw [add_sub_cancel_left]
          have hmin : 5 * u e * min 1 ((5 * u e) ^ 3) ≤ 625 * u e ^ 4 := by
            have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((5 * u e) ^ 3)) hU.le
            exact this.trans (le_of_eq (by ring))
          have h1 : Cm * l e * (32 * scRf N) ^ 2 * (5 * u e * min 1 ((5 * u e) ^ 3)) ≤
              Cm * (100 * Y e / u e) * (32 * scRf N) ^ 2 * (625 * u e ^ 4) := by
            have h0 : 0 ≤ 5 * u e * min 1 ((5 * u e) ^ 3) :=
              mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3))
            have := hY0 e
            have := hu0 e
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlY e) hCm.le)
              (sq_nonneg _)) hmin h0 (by positivity)
          refine h1.trans (le_of_eq ?_)
          have := (hu0 e).ne'
          field_simp
          ring
      have hQm : MeasurableSet {w : Fin (0 + 2) → Phase | stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e)
          (32 * scRf N) (4 * u e) N w} := stg_farQ_meas hS.env.flow hs _ _ _ _ (hI2 e)
      have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
        (dns_markLaw_facts hS.env.data.toDensData _ hs).1
      have hm := stg_fin_two (RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        (fun x z => ‖x.2 - z.2‖ ≤ 4 * u e ∧ ∃ t ∈ Icc L.I.b (t₂ e),
          ‖(F.E.φ t (L.I.from' back) x).1 - (F.E.φ t (L.I.from' back) z).1‖ ≤ 32 * scRf N) _ hQm hfibre
      have hsub : {w : Fin (0 + 2) → Phase | stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
          {w | stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w} := fun _ hw => hw.1
      refine (mul_le_mul_right ((measure_mono hsub).trans hm) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), hMdef]
  obtain ⟨G, hG, hGp⟩ := hcl F N L back (by omega) hS ha1 hab hL.suffix hL.stop ι hι hιlog
    (fun e w => stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (20 * scRf N) (4 * u e) N w)
    (fun e w => stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w) M hcond
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcount⟩ := hGp Z hZ
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hCC : Ct ≤ Ct * (64000000 * Cm + 1) := le_mul_of_one_le_right hCt.le (by linarith)
  refine ⟨O, hO.trans ?_, fun e z hz hzρ 𝒮 hlab hmem D hD => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (pow_nonneg hlog0 _)) hp0
  · have hmemQ : ∀ τ ∈ 𝒮, Function.Injective τ ∧
        Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
        stg_farQ (N := N) F (L.I.from' back) L.I.b (t₂ e) (20 * scRf N) (4 * u e) N (fun r => Z (τ r)) := by
      intro τ hτ
      obtain ⟨hinj, hf, hv1, hv2, hRr, hry⟩ := hmem τ hτ
      refine ⟨hinj, hf, hv2, ?_⟩
      obtain ⟨t, ht, htb, hx⟩ := stg_far_time F L back Z P Bs T pad Cf cf κ z Λl (Y e) (u e) hS hL hτpad
        hκ.le hκρ hzρ hsm _ _ (hu e) hv1 (hYR e) (hry.trans (hYy e)) hf
      refine ⟨t, ⟨ht.1, ?_⟩, hx⟩
      rw [ht₂]
      exact le_min ht.2 htb
    have hc := hcount e z hz 𝒮 hlab hmemQ D hD
    have hle : Ct * ((z / scRf N) ^ 2 * M e) ≤
        Ct * (64000000 * Cm + 1) * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 := by
      have e1 : Ct * ((z / scRf N) ^ 2 * M e) = (Ct * (64000000 * Cm)) * ((N : ℝ) ^ 2 * Y e * z ^ 2 * u e ^ 3) := by
        rw [hMdef]
        dsimp only
        field_simp
      have e2 : Ct * (64000000 * Cm + 1) * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 =
          (Ct * (64000000 * Cm + 1)) * ((N : ℝ) ^ 2 * Y e * z ^ 2 * u e ^ 3) := by
        rw [hY]
        ring
      rw [e1, e2]
      have := hY0 e
      have := hu0 e
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) (by positivity)
    exact hc.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

end ChaosF.Proofs
