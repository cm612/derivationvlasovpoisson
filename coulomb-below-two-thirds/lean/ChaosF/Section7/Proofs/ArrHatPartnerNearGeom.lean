module

public import ChaosF.Section7.Proofs.ArrHatPartnerGuard
public import ChaosF.Section7.Proofs.StgParFarA
public import ChaosF.Section7.Proofs.StgBdyF

/-! # Geometry and the fixed-time precursor for short translated visits -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory
open scoped ENNReal

theorem arr_hat_partner_narrow {N : ℕ} {F : Pred} (L : Restart N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hS : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (χ : ℝ → ℝ) (Zh : Config N) (i j : Fin N) (b' : ℝ) (hb' : b' ≤ L.T')
    (h : arr_hat_Guard F L Bs χ Zh i j) : arr_hat_Guard F {L with T' := b'} Bs χ Zh i j := by
  refine ⟨h.fast, ?_, fun hg η hη t ht => h.jets hg η hη t ⟨ht.1, ht.2.trans hb'⟩⟩
  intro hg
  have hR : 0 < scRf N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by have := hS.two; omega)) _
  have hc (x k : Fin N) :
      F.Bw L.I.a Zh (Icc L.I.b b') x k ≤ F.Bw L.I.a Zh (Icc L.I.b L.T') x k := by
    let f (t : ℝ) := ((scRf N + ‖(F.rel L.I.a Zh x k t).1‖) ^ 3)⁻¹
    have hm : ContinuousOn f (Icc L.I.b L.T') := by
      have hrel : ContinuousOn (fun t => (F.rel L.I.a Zh x k t).1) (Icc L.I.b L.T') :=
        fun t ht => (stg_rel_fst_deriv _ _ P Bs T pad Cf cf hS x k t
          ⟨hL.start.trans (hL.order.trans ht.1), ht.2.trans hL.stop⟩).continuousAt.continuousWithinAt
      exact ((continuousOn_const.add hrel.norm).pow 3).inv₀
        (fun t _ => (pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) _).ne')
    unfold Pred.Bw
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hm.integrableOn_Icc
      (ae_of_all _ fun t => by positivity)
      (ae_of_all _ fun _ ht => ⟨ht.1, ht.2.trans hb'⟩)) (by unfold charge scTau powScale; positivity)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => add_le_add (hc i k) (hc j k))
    (by positivity : 0 ≤ 4320 * max 0 (Bs 1))).trans (h.row hg)

/-- Fixed time data prior to resampling a single endpoint. -/
def arr_hat_partner_precursor {N : ℕ} (F : Pred) (L : Restart N) (r u : ℝ) (w : Fin 2 → Phase) : Prop :=
  scBf N / 2 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
  ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ≤ 2 * u ∧
  ‖(F.E.φ L.I.b L.I.a (w 0) - F.E.φ L.I.b L.I.a (w 1)).1‖ ≤ r

/-- The precursor is contained after resampling in the larger fixed time class. -/
theorem arr_hat_partner_precursor_shift {N : ℕ} {F : Pred} (L : Restart N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hS : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hτpad : scTau N ≤ pad/2) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hcf : 2 * Cf * scTau N ≤ scBf N / 32) (r u σ : ℝ) (hu : scBf N/4 ≤ u)
    (hr : r + 12 * scRf N ≤ 20 * scRf N + 4 * σ * u)
    (w : Fin 2 → Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) (hw : arr_hat_partner_precursor F L r u w) :
    Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) ∈
      stg_fix_coarse N F L.I.a L.I.b σ u (n := 0) (fun _ => True) := by
  set v : Phase := ((w 1).1 + scRf N • ξ, (w 1).2)
  have h0 : Function.update w 1 v 0 = w 0 := Function.update_of_ne (by decide) _ _
  have h1 : Function.update w 1 v 1 = v := Function.update_self _ _ _
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by have := hS.two; omega)
  have hα : F.α ∈ Icc F.α (F.α + scTau N) := ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg hN0.le _)⟩
  have hm1 := stg_pair_motion F L.I.a P Bs T pad Cf cf hS hτpad (w 0) (w 1) F.α hα
  have hm2 := stg_pair_motion F L.I.a P Bs T pad Cf cf hS hτpad (w 0) v F.α hα
  let d (x : Phase) := (F.E.φ F.α L.I.a (w 0)).2 - (F.E.φ F.α L.I.a x).2
  change scBf N / 2 ≤ ‖d (w 1)‖ at hw1
  change ‖d (w 1)‖ ≤ 2 * u at hw2
  have hd : ‖d v - d (w 1)‖ ≤ 2 * (2 * (Cf * scTau N)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((w 0).2 - (w 1).2) _).trans ?_
    change ‖d v - ((w 0).2 - (w 1).2)‖ + ‖((w 0).2 - (w 1).2) - d (w 1)‖ ≤ _
    rw [norm_sub_rev _ (d (w 1))]
    exact (add_le_add hm2 hm1).trans_eq (by ring)
  have hl := norm_sub_norm_le (d (w 1)) (d v)
  have hh := norm_sub_norm_le (d v) (d (w 1))
  rw [norm_sub_rev (d (w 1)) (d v)] at hl
  have hb : L.I.b ∈ Icc F.α F.θ := ⟨hL.start.trans hL.order, hL.suffix.trans hL.stop⟩
  have hpos := stg_shift3 L.I.a P Bs T pad Cf cf hS hexp (w 0) (w 1) ξ hξ L.I.b hb
  unfold stg_fix_coarse
  simp only [mem_setOf_eq, h0, h1, Prod.fst_sub, Prod.snd_sub]
  exact ⟨trivial, by change scBf N/4 ≤ ‖d v‖; linarith, by change ‖d v‖ ≤ 3*u; linarith, (hpos.trans (add_le_add hw3 le_rfl)).trans hr⟩

/-- Locate both encounters, using the linear growth of the actual translation from `b`. -/
theorem arr_hat_partner_localize {N : ℕ} {F : Pred} (L : Restart N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf Λ κ r z u : ℝ) (hS : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hr : 0 < r) (hru : scRdir N ≤ r) (hu : scBf N/4 ≤ u)
    (hcf : 2 * Cf * scTau N ≤ scBf N / 32) (hRτ : 2 * (scRf N / scTau N) ≤ scBf N / 16)
    (hRh : scRf N * L.I.h / scTau N ≤ scRdir N)
    (χ : ℝ → ℝ) (Zh : Config N) (ξ : Fin N → Pos) (i j : Fin N)
    (h₁ : u ≤ spd F L false (shift Zh ξ) i j) (h₂ : spd F L false (shift Zh ξ) i j ≤ 2 * u)
    (hpr : L.I.pr F.E false (shift Zh ξ i) (shift Zh ξ j) ≤ r)
    (hg : ∀ t ∈ Icc L.I.b L.T',
      ‖if F.mult L.I.a (shift Zh ξ) i j = 0 then 0 else Qhat F L χ Zh (shift Zh ξ) i j t‖ ≤
        scBf N / 32 * (t - L.I.b))
    (hf : Fine F L false (shift Zh ξ) (arr_hat_y F L χ Zh (shift Zh ξ)) κ z (Icc L.I.b L.T') i j) :
    ∃ t₁ ∈ Icc L.I.a L.I.b, ∃ t₂ ∈ Icc L.I.b L.T',
      t₂ - t₁ ≤ (16*r + 4*κ*z)/u ∧
      ‖(F.rel L.I.a (shift Zh ξ) i j t₁).1‖ ≤ 2*r ∧ ‖arr_hat_y F L χ Zh (shift Zh ξ) i j t₂‖ ≤ κ*z := by
  obtain ⟨_, _, t₂, ht₂, hf₂⟩ := hf
  have ha : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hL.order.trans hL.suffix).trans hL.stop⟩
  obtain ⟨t₁, ht₁, hlag, hrad⟩ := arr_hat_partner_time L false (shift Zh ξ) P Bs T pad Cf cf κ r z u hS
    hκ hz hr hru ha hL.order le_rfl hL.order hL.suffix hL.stop hL.len hcf hRτ hRh hu i j h₁ h₂ hpr
    t₂ ht₂ _ (hg t₂ ht₂) hf₂
  exact ⟨t₁, ht₁, t₂, ht₂, hlag, hrad, hf₂⟩

end ChaosF.Proofs
