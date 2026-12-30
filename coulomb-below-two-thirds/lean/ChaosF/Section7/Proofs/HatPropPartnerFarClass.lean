module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatStrongFar
public import ChaosF.Section7.Proofs.ArrDirectFactor

public import ChaosF.Section7.Proofs.HatStrongNear
public import ChaosF.Section7.Proofs.ArrHatFinal

/-! # Far direct pairs with translated fine visits -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- **Far pairs**: after removal of `C log^m N · p` labels, the fine pairs of a class `(u, y)` with `R ≤ pr ≤ y`
and launch relative speed in `[u/2, 4u]` number at most `C N² max(y,R) z² u³ D`. -/
theorem w2_hat_part_far_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 1 ≤ κ) (a : ℝ) (ha : 0 < a)
    (n q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ Λl : ℝ, OutRestart P F L Λl) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ → (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M₀ : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f L.I.a) X M₀ →
      ∀ (u y v : ι → ℝ), (∀ e, scBf N / 4 ≤ u e) → (∀ e, 0 < v e) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, z ≤ scRho N → ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
              (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                u e / 2 ≤ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ∧ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ≤ 4 * u e ∧
                scRf N ≤ L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ∧ L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ y e ∧ v e ≤ X (fun i => Z (τ i))) →
              ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                (𝒮.card : ℝ) ≤ C * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 * (M₀/v e) * D := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Ct,hCt,m,N₁,hcl⟩ := arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ n (a+1)
    (by linarith) q₀ C₁ m₁
  obtain ⟨Cj,hCj,mj,Nj,hj⟩ := w2_hat_strong_near P hP Bs T pad Cf cf κ χ hχ hκ (a+1) (by linarith)
  obtain ⟨Cm, hCm, N₂, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₃, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨N₄, hpr⟩ := arr_probe_scales Cf κ hκ0 Bs
  obtain ⟨N₅, hsmall⟩ := tasm_pow_le 32 (-501919) (-190194) (by norm_num)
  refine ⟨Ct * (64000000 * Cm + 1) + Cj, by positivity, max m mj, N₁ + N₂ + N₃ + N₄ + N₅ + Nj + 3, ?_⟩
  intro F N L hN hS hLex ι _ hι hιlog X M₀ hX u y v hu hv
  obtain ⟨Λl, hout⟩ := hLex
  have hL := hout.1
  let back := false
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
  have hs : L.I.a ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₀ e) (t₀ e + l e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    have h1 := ht₀α e
    have h2 := ht₀τ e
    have h3 : scTau N ≤ pad := hτpad.trans (by linarith)
    have h4 := hS.ok.order
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.stop, ht.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 2 * (64000000 * Cm * Y e * scRf N ^ 2 * u e ^ 3) * (M₀/v e) :=
    ⟨_, rfl⟩
  have hM0 : ∀ e, 0 ≤ M e := fun e => by
    have := hY0 e
    have := hu0 e
    rw [hMdef]
    have := hX.1
    have := (hv e).le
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
  have hcond : ∀ e : ι, MeasurableSet {w | stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (32 * scRf N) (4 * u e) N ![w 0,w 1] ∧ v e ≤ X w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (20 * scRf N) (4 * u e) N ![w 0,w 1] ∧ v e ≤ X w →
        stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (32 * scRf N) (4 * u e) N
          ![(Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)) 0,
             (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)) 1] ∧
          v e ≤ X (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
        {w | (stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (32 * scRf N) (4 * u e) N ![w 0,w 1] ∧ v e ≤ X w) ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    have hvec : Measurable (fun w : Fin (n+2) → Phase => ![w 0,w 1]) := by
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i
      · exact measurable_pi_apply _
      · exact measurable_pi_apply _
    refine ⟨((stg_farQ_meas (N:=N) hS.env.flow hs _ _ _ _ (hI2 e)).preimage hvec).inter
      (hX.2 _ (hv e)).1, ?_, hM0 e, ?_⟩
    · rintro w ξ hξ ⟨⟨hv', t, ht, hx⟩, hXv⟩
      refine ⟨?_, (hX.2 _ (hv e)).2.1 w ξ hXv⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (zero_ne_one : (0:Fin (n+2)) ≠ 1) _ _
      have h1 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 1 = ((w 1).1 + scRf N • ξ, (w 1).2) :=
        Function.update_self _ _ _
      unfold stg_farQ
      rw [h0, h1]
      refine ⟨hv', t, ht, ?_⟩
      have htθ : t ∈ Icc F.α F.θ := ⟨hαb.trans ht.1, ht.2.trans (ht₂θ e)⟩
      have := stg_shift3 L.I.a P Bs T pad Cf cf hS hexp (w 0) (w 1) ξ hξ t htθ
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hx ⊢
      linarith
    · have hfibre : ∀ x : Phase, RepulsiveChaos.markLaw F.E.f L.I.a
          {z : Phase | ‖x.2 - z.2‖ ≤ 4 * u e ∧ ∃ t ∈ Icc L.I.b (t₂ e),
            ‖(F.E.φ t L.I.a x).1 - (F.E.φ t L.I.a z).1‖ ≤ 32 * scRf N} ≤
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
        have hm := hfib F N L.I.a (t₀ e) (t₀ e + l e) (32 * scRf N) (5 * u e) x (by omega) hS
          (ht₀α e) (by linarith [hl0 e]) (ht₀τ e) (by linarith) hU hrl
        refine (measure_mono ?_).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
        · rintro z ⟨hv, t, ht', hx⟩
          have ht := hsub2 e ht'
          refine ⟨t, ht, hx, ?_⟩
          have htw : t ∈ Icc F.α (F.α + scTau N) := ⟨(ht₀α e).trans ht.1, ht.2.trans (ht₀τ e)⟩
          have h1 := stg_pair_motion F L.I.a P Bs T pad Cf cf hS hτpad x z t htw
          have h2 := norm_le_norm_add_norm_sub' ((F.E.φ t L.I.a x).2 -
            (F.E.φ t L.I.a z).2) (x.2 - z.2)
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
      have hQm : MeasurableSet {w : Fin 2 → Phase | stg_farQ (N := N) F L.I.a L.I.b (t₂ e)
          (32 * scRf N) (4 * u e) N w} := stg_farQ_meas hS.env.flow hs _ _ _ _ (hI2 e)
      have : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f L.I.a) :=
        (dns_markLaw_facts hS.env.data.toDensData _ hs).1
      have hm := stg_fin_two (RepulsiveChaos.markLaw F.E.f L.I.a)
        (fun x z => ‖x.2 - z.2‖ ≤ 4 * u e ∧ ∃ t ∈ Icc L.I.b (t₂ e),
          ‖(F.E.φ t L.I.a x).1 - (F.E.φ t L.I.a z).1‖ ≤ 32 * scRf N) _ hQm hfibre
      have hmass₂ : (N : ℝ≥0∞)^2 *
          (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f L.I.a)
            {w | stg_farQ (N:=N) F L.I.a L.I.b (t₂ e) (32 * scRf N) (4 * u e) N w} ≤
          ENNReal.ofReal ((N:ℝ)^2*(64000000*Cm*Y e*scRf N^2*u e^3)) := by
        refine (mul_le_mul_right hm _).trans_eq ?_
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
      have hm' := (hX.2 _ (hv e)).2.2 _ hQm
      refine le_trans (le_trans ?_ hm') ?_
      · gcongr <;> aesop
      refine (mul_le_mul_right hmass₂ _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (div_nonneg hX.1 (hv e).le),hMdef]
      congr 1
      ring
  have H := hcl F N L (by omega) hS ⟨_,hout⟩ ι hι hιlog
    (fun e w => stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (20 * scRf N) (4 * u e) N ![w 0,w 1] ∧ v e ≤ X w)
    (fun e w => stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (32 * scRf N) (4 * u e) N ![w 0,w 1] ∧ v e ≤ X w) M hcond
  have Hn := hj F N L (by omega) hS ⟨_,hout⟩
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp H Hn) ?_
  intro Zh ξ HH
  let Z := shift Zh ξ
  let Y₀ := arr_hat_y F L χ Zh Z
  obtain ⟨O,hO,hcount⟩ := HH.1
  obtain ⟨Oj,hOj,hnear⟩ := HH.2
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hlog := (tasm_logScale N (by omega)).1
  have hlogL := (tasm_logScale N (by omega)).2.1
  have hp0 := zero_le_one.trans hp
  have hCC : Ct ≤ Ct * (64000000 * Cm + 1) := le_mul_of_one_le_right hCt.le (by linarith)
  dsimp only
  refine ⟨O ∪ Oj,?_, fun e z hz hzρ 𝒮 hlab hmem D hD => ?_⟩
  · have hcard : ((O ∪ Oj).card : ℝ) ≤ (O.card : ℝ)+Oj.card := by exact_mod_cast Finset.card_union_le O Oj
    refine (hcard.trans (add_le_add hO hOj)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hp0
    rw [add_mul]
    exact add_le_add (mul_le_mul hCC ((pow_le_pow_left₀ hlog0 hlogL m).trans
      (pow_le_pow_right₀ hlog (le_max_left _ _))) (pow_nonneg hlog0 _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) hCj.le)
  · have hmemQ : ∀ τ ∈ 𝒮, Function.Injective τ ∧
        Fine F L back Z Y₀ κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
        stg_farQ (N := N) F L.I.a L.I.b (t₂ e) (20 * scRf N) (4 * u e) N ![Z (τ 0),Z (τ 1)] ∧ v e ≤ X (fun r => Z (τ r)) := by
      intro τ hτ
      obtain ⟨hinj, hf, hv1, hv2, hRr, hry, hXv⟩ := hmem τ hτ
      refine ⟨hinj, hf, ?_, hXv⟩
      refine ⟨hv2, ?_⟩
      obtain ⟨t, ht, htb, hx⟩ := w2_hat_strong_far_time F L back Z P Bs T pad Cf cf κ z Λl (Y e) (u e) hS hL hτpad
        (zero_le_one.trans hκ) hκρ hzρ hsm _ _ (hu e) hv1 (hYR e) (hry.trans (hYy e))
        (hnear z hzρ _ (fun h => hlab τ hτ 0 (Finset.mem_union_right _ h)) _
          (fun h => hlab τ hτ 1 (Finset.mem_union_right _ h)) hf)
      refine ⟨t, ⟨ht.1, ?_⟩, hx⟩
      rw [ht₂]
      exact le_min ht.2 htb
    have hc := hcount e z hz 𝒮 (fun τ hτ i hm => hlab τ hτ i (Finset.mem_union_left _ hm)) hmemQ D hD
    have hle : Ct * ((z / scRf N) ^ 2 * M e) ≤
        Ct * (64000000 * Cm + 1) * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 * (M₀/v e) := by
      have e1 : Ct * ((z / scRf N) ^ 2 * M e) = (Ct * (64000000 * Cm)) * ((N : ℝ) ^ 2 * Y e * z ^ 2 * u e ^ 3 * (M₀/v e)) := by
        rw [hMdef]
        dsimp only
        field_simp
        <;> ring
      have e2 : Ct * (64000000 * Cm + 1) * (N : ℝ) ^ 2 * max (y e) (scRf N) * z ^ 2 * u e ^ 3 * (M₀/v e) =
          (Ct * (64000000 * Cm + 1)) * ((N : ℝ) ^ 2 * Y e * z ^ 2 * u e ^ 3 * (M₀/v e)) := by
        rw [hY]
        ring
      rw [e1, e2]
      have := hY0 e
      have := hu0 e
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) (by
        have := hX.1
        have := (hv e).le
        positivity)
    refine hc.trans ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans ?_)
    have hCJ : Ct * (64000000 * Cm + 1) ≤ Ct * (64000000 * Cm + 1) + Cj := le_add_of_nonneg_right hCj.le
    have huE : 0 ≤ u e := (hu0 e).le
    have hf₀ : 0 ≤ M₀/v e := div_nonneg hX.1 (hv e).le
    gcongr

end ChaosF.Proofs
