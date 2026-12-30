module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrDirectFar

/-! # Joint geometry of a past shell and a translated visit -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem out_o_hat_direct_time {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf Λ y u : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hτpad : scTau N ≤ pad / 2)
    (hsm : 32 * Cf * scTau N ≤ scBf N) (i j : Fin N) (hu : scBf N / 4 ≤ u)
    (hv : u / 2 ≤ ‖(Z i).2 - (Z j).2‖) (hy : scRf N ≤ y) (hpr : L.I.pr F.E back (Z i) (Z j) ≤ y)
    (hf : ∃ t ∈ Icc L.I.b F.θ, ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20 * scRf N) :
    ∃ t ∈ Icc L.I.b F.θ, t ≤ L.I.b + 100 * y / u ∧
      ‖(F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1‖ ≤ 20 * scRf N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hy0 : 0 < y := hR.trans_le hy
  have hab := hL.order
  obtain ⟨t, ht, hx2⟩ := hf
  have hx2' : ‖(F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1‖ ≤ 20 * scRf N := hx2
  refine ⟨t, ⟨ht.1, ht.2⟩, ?_, hx2'⟩
  -- the visit during the step
  obtain ⟨v, ⟨t₀, ht₀, rfl⟩, hv0⟩ := Real.lt_sInf_add_pos
    (s := (fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z i)).1 - (L.I.path F.E back u (Z j)).1‖) ''
      Icc L.I.a L.I.b) ((nonempty_Icc.2 hab).image _) hy0
  have hx1 : ‖(F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1‖ ≤ 2 * y := by
    have h1 : max (F.E.ε N) ‖(L.I.path F.E back t₀ (Z i)).1 - (L.I.path F.E back t₀ (Z j)).1‖ <
        L.I.pr F.E back (Z i) (Z j) + y := hv0
    have h2 := (le_max_right _ _).trans_lt h1
    unfold Step.path at h2
    linarith
  -- straightness
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ hu => ⟨hu.1, by linarith [hu.2, hS.ok.length]⟩
  have ht₀' : t₀ ∈ Icc F.α F.θ := ⟨hL.start.trans ht₀.1, ht₀.2.trans (hL.suffix.trans hL.stop)⟩
  have htα : t ∈ Icc F.α F.θ := ⟨(hL.start.trans hab).trans ht.1, ht.2⟩
  have htt : t₀ ≤ t := ht₀.2.trans ht.1
  obtain ⟨Δv, hΔv⟩ : ∃ d : Pos, d = (Z i).2 - (Z j).2 := ⟨_, rfl⟩
  have hsw : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hd : ∀ w : ℝ, w ∈ Icc F.α F.θ → HasDerivAt (fun q => (F.E.φ q (L.I.from' back) (Z i)).1 -
      (F.E.φ q (L.I.from' back) (Z j)).1 - q • Δv)
      ((F.E.φ w (L.I.from' back) (Z i)).2 - (F.E.φ w (L.I.from' back) (Z j)).2 - Δv) w := by
    intro w hw
    have hp := hS.env.data.pad_pos
    have hww : w ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [hS.ok.start, hw.1], by linarith [hS.ok.stop, hw.2]⟩
    have h1 := fun q : Phase => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w
      (hS.env.flow.deriv (L.I.from' back) hsw w hww q)
    have h2 : HasDerivAt (fun q : ℝ => q • Δv) Δv w := by
      simpa using (hasDerivAt_id w).smul_const Δv
    exact ((h1 (Z i)).sub (h1 (Z j))).sub h2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun q => (F.E.φ q (L.I.from' back) (Z i)).1 - (F.E.φ q (L.I.from' back) (Z j)).1 - q • Δv)
    (s := Icc F.α F.θ) (C := 2 * (Cf * scTau N)) (fun w hw => (hd w hw).hasDerivWithinAt)
    (fun w hw => by
      rw [hΔv]
      exact stg_pair_motion F _ P Bs T pad Cf cf hS hτpad (Z i) (Z j) w (hwin hw))
    (convex_Icc _ _) ht₀' htα
  have hlow : (t - t₀) * ‖Δv‖ ≤ 20 * scRf N + 2 * y + 2 * (Cf * scTau N) * (t - t₀) := by
    have e : (t - t₀) • Δv = ((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1) -
        ((F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1) -
        (((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1 - t • Δv) -
         ((F.E.φ t₀ (L.I.from' back) (Z i)).1 - (F.E.φ t₀ (L.I.from' back) (Z j)).1 - t₀ • Δv)) := by
      rw [sub_smul]; abel
    have hn : ‖(t - t₀) • Δv‖ = (t - t₀) * ‖Δv‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 htt)]
    rw [← hn, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx2' hx1)) ?_)
    refine hmv.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 htt)]
  have h4 : 2 * (Cf * scTau N) ≤ u / 2 := by linarith
  have h5 : (t - t₀) * (u / 2) ≤ (t - t₀) * ‖Δv‖ :=
    mul_le_mul_of_nonneg_left (hΔv ▸ hv) (sub_nonneg.2 htt)
  have h6 : 2 * (Cf * scTau N) * (t - t₀) ≤ u / 4 * (t - t₀) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 htt)
    linarith
  have h7 : (t - t₀) * u ≤ 100 * y := by
    nlinarith
  have h8 : t - t₀ ≤ 100 * y / u := (le_div_iff₀ hu0).2 h7
  linarith [ht₀.2]

set_option maxHeartbeats 600000 in
theorem out_o_hat_direct_cover (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ y u : ℝ, scRf N ≤ y → scBf N/4 ≤ u →
        ∃ V : Set (Fin 2 → Phase), MeasurableSet V ∧
          (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) V ≤
            ENNReal.ofReal (C * (N : ℝ)^2 * y * scRf N^2 * u^3) ∧
          ∀ (Z : Config N) (i j : Fin N), spd F L b Z i j ∈ Icc u (2*u) →
            L.I.pr F.E b (Z i) (Z j) ≤ y →
            (∃ t ∈ Icc L.I.b F.θ, ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20 * scRf N) →
            ∀ ξ : Pos, ‖ξ‖ ≤ 3 → ![Z i, ((Z j).1 + scRf N • ξ, (Z j).2)] ∈ V := by
  obtain ⟨Cm, hCm, N₂, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₃, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨N₄, hprobe⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₅, hscale⟩ := tasm_pow_le 32 (-501919) (-190194) (by norm_num)
  refine ⟨64000000 * Cm, by positivity, N₂ + N₃ + N₄ + N₅, ?_⟩
  intro F N L b hN hS hL y u hy hu
  obtain ⟨Λ, hL⟩ := hL
  let s := L.I.from' b
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two; omega)
  obtain ⟨hτpad, hsm, _, _⟩ := hsc F N s (by omega) hS
  have hexp := (hprobe N (by omega) hS.two).1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hy₀ := hR.trans_le hy
  have hu₀ : 0 < u := (div_pos hbf (by norm_num)).trans_le hu
  have hCu : 2 * (Cf * scTau N) ≤ u / 2 := by linarith only [hsm, hu, hu₀]
  have hτbf : 32 * scRf N ≤ scTau N * scBf N := by
    have e : powScale (-190194) N = scTau N * scBf N := by
      unfold scTau scBf powScale
      rw [← Real.rpow_add hn]
      congr 1
      push_cast
      ring
    exact (hscale N (by omega)).trans_eq e
  let ℓ := min (scTau N) (100 * y / u)
  have hℓ₀ : 0 < ℓ := lt_min hτ (div_pos (by positivity) hu₀)
  have hℓτ : ℓ ≤ scTau N := min_le_left _ _
  have hℓy : ℓ ≤ 100 * y / u := min_le_right _ _
  let t₀ := min L.I.b (F.α + scTau N - ℓ)
  let t₂ := min F.θ (L.I.b + 100 * y / u)
  have hαb : F.α ≤ L.I.b := hL.start.trans hL.order
  have hθ : F.θ ≤ F.α + scTau N := by linarith [hS.ok.length]
  have ht₀α : F.α ≤ t₀ := le_min hαb (by linarith)
  have ht₀τ : t₀ + ℓ ≤ F.α + scTau N := by
    have h := min_le_right L.I.b (F.α + scTau N - ℓ)
    change t₀ ≤ _ at h
    linarith
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hsub : Icc L.I.b t₂ ⊆ Icc t₀ (t₀ + ℓ) := by
    intro t ht
    refine ⟨(min_le_left _ _).trans ht.1, ?_⟩
    have ht₁ := ht.2.trans (min_le_left F.θ (L.I.b + 100*y/u))
    have ht₂ := ht.2.trans (min_le_right F.θ (L.I.b + 100*y/u))
    change t ≤ t₀ + ℓ
    unfold t₀
    rw [← min_add_add_right]
    exact le_min (by unfold ℓ; rw [add_min]; exact le_min (by linarith [hS.ok.length]) ht₂)
      (by linarith)
  have hwin : Icc L.I.b t₂ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    have htθ := ht.2.trans (min_le_left F.θ (L.I.b + 100*y/u))
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hαb, ht.1], by linarith [hS.ok.stop]⟩
  let μ := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hS.env.data.toDensData s hs).1
  let V : Set (Fin 2 → Phase) := {w | stg_farQ (N := N) F s L.I.b t₂ (32 * scRf N) (4*u) N w}
  have hVm : MeasurableSet V := stg_farQ_meas hS.env.flow hs _ _ _ _ hwin
  have hmass : (Measure.pi fun _ : Fin 2 => μ) V ≤ ENNReal.ofReal (64000000 * Cm * y * scRf N^2 * u^3) := by
    apply stg_fin_two μ (fun x z => ‖x.2 - z.2‖ ≤ 4*u ∧ ∃ t ∈ Icc L.I.b t₂,
      ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ 32 * scRf N) _ hVm
    intro x
    have hU : 0 < 5 * u := by positivity
    have hrl : 32 * scRf N ≤ (t₀ + ℓ - t₀) * (5 * u) := by
      rw [add_sub_cancel_left]
      unfold ℓ
      rcases min_choice (scTau N) (100*y/u) with h | h <;> rw [h]
      · exact hτbf.trans (mul_le_mul_of_nonneg_left (by linarith) hτ.le)
      · rw [show 100*y/u * (5*u) = 500*y by field_simp <;> ring]
        linarith
    have hm := hfib F N s t₀ (t₀ + ℓ) (32 * scRf N) (5*u) x (by omega) hS ht₀α
      (by linarith) ht₀τ (by positivity) hU hrl
    refine (measure_mono ?_).trans (hm.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro w ⟨hv, t, ht, hx⟩
      have ht' := hsub ht
      have htw : t ∈ Icc F.α (F.α + scTau N) := ⟨ht₀α.trans ht'.1, ht'.2.trans ht₀τ⟩
      refine ⟨t, ht', hx, ?_⟩
      have h₁ := stg_pair_motion F s P Bs T pad Cf cf hS hτpad x w t htw
      have h₂ := norm_le_norm_add_norm_sub' ((F.E.φ t s x).2 - (F.E.φ t s w).2) (x.2 - w.2)
      linarith
    · rw [add_sub_cancel_left]
      have hmin : 5*u * min 1 ((5*u)^3) ≤ 625*u^4 := by
        refine (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) ((5*u)^3)) hU.le).trans_eq ?_
        ring
      have hn₀ : 0 ≤ 5*u * min 1 ((5*u)^3) :=
        mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le _))
      calc
        _ ≤ Cm * (100*y/u) * (32*scRf N)^2 * (625*u^4) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓy hCm.le)
            (sq_nonneg _)) hmin hn₀ (by positivity)
        _ = _ := by field_simp [hu₀.ne'] <;> ring
  refine ⟨V, hVm, ?_, ?_⟩
  · refine (mul_le_mul_right hmass _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
    congr 1
    ring
  · intro Z i j hspd hpr hFine ξ hξ
    have hα : F.α ∈ Icc F.α (F.α + scTau N) := ⟨le_rfl, by linarith⟩
    have hdrift := stg_pair_motion F s P Bs T pad Cf cf hS hτpad (Z i) (Z j) F.α hα
    let d := (Z i).2 - (Z j).2
    let v := (F.E.φ F.α s (Z i)).2 - (F.E.φ F.α s (Z j)).2
    change ‖v - d‖ ≤ _ at hdrift
    change u ≤ ‖v‖ ∧ ‖v‖ ≤ 2*u at hspd
    have hd₁ : u/2 ≤ ‖d‖ := by
      linarith [norm_le_norm_add_norm_sub' v d, hspd.1]
    have hd₂ : ‖d‖ ≤ 4*u := by
      have hh := norm_le_norm_add_norm_sub' d v
      rw [norm_sub_rev d v] at hh
      linarith [hspd.2]
    obtain ⟨t, ht, ht₂, hx⟩ := out_o_hat_direct_time F L b Z P Bs T pad Cf cf Λ y u hS hL
      hτpad hsm i j hu hd₁ hy hpr hFine
    have htθ : t ∈ Icc F.α F.θ := ⟨hαb.trans ht.1, ht.2⟩
    have hshift := stg_shift3 s P Bs T pad Cf cf hS hexp (Z i) (Z j) ξ hξ t htθ
    change stg_farQ (N := N) F s L.I.b t₂ (32 * scRf N) (4*u) N
      ![Z i, ((Z j).1 + scRf N • ξ, (Z j).2)]
    exact ⟨hd₂, t, ⟨ht.1, le_min ht.2 ht₂⟩, hshift.trans (by linarith only [hx])⟩

end ChaosF.Proofs
