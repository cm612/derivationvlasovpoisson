module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgParFarA

/-! # A two-mark cover for fine visits on a direct-edge shell -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 600000 in
theorem arr_direct_far (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ y u z : ℝ, scRf N ≤ y → scBf N/4 ≤ u → z ∈ Icc (F.E.ε N) (scRho N) →
        ∃ V : Set (Fin 2 → Phase), MeasurableSet V ∧
          (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) V ≤
            ENNReal.ofReal (C * (N : ℝ)^2 * y * scRf N^2 * u^3) ∧
          ∀ (Z : Config N) (i j : Fin N), spd F L b Z i j ∈ Icc u (2*u) →
            L.I.pr F.E b (Z i) (Z j) ≤ y →
            Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
            ∀ ξ : Pos, ‖ξ‖ ≤ 3 → ![Z i, ((Z j).1 + scRf N • ξ, (Z j).2)] ∈ V := by
  obtain ⟨Cm, hCm, N₂, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₃, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨N₄, hprobe⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₅, hscale⟩ := tasm_pow_le 32 (-501919) (-190194) (by norm_num)
  refine ⟨64000000 * Cm, by positivity, N₂ + N₃ + N₄ + N₅, ?_⟩
  intro F N L b hN hS hL y u z hy hu hz
  obtain ⟨Λ, hL⟩ := hL
  let s := L.I.from' b
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two; omega)
  obtain ⟨hτpad, hsm, _, hκρ⟩ := hsc F N s (by omega) hS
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
    obtain ⟨t, ht, ht₂, hx⟩ := stg_far_time F L b Z P Bs T pad Cf cf κ z Λ y u hS hL
      hτpad hκ.le hκρ hz.2 hsm i j hu hd₁ hy hpr hFine
    have htθ : t ∈ Icc F.α F.θ := ⟨hαb.trans ht.1, ht.2⟩
    have hshift := stg_shift3 s P Bs T pad Cf cf hS hexp (Z i) (Z j) ξ hξ t htθ
    change stg_farQ (N := N) F s L.I.b t₂ (32 * scRf N) (4*u) N
      ![Z i, ((Z j).1 + scRf N • ξ, (Z j).2)]
    exact ⟨hd₂, t, ⟨ht.1, le_min ht.2 ht₂⟩, hshift.trans (by linarith only [hx])⟩

end ChaosF.Proofs
