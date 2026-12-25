module

public import ChaosF.Section7.Proofs.PthExcessDwell
public import ChaosF.Section7.Proofs.PthRefNear

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

private lemma pth_excess_direct_kernel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ}
    (hε : 0 < ε) (X Y : Pos) (hxy : ‖X - Y‖ ≤ 1 / 2 * max ε ‖Y‖) :
    ‖coreForce ζ ε X - coreForce ζ ε Y‖ ≤ 10 / (max ε ‖Y‖) ^ 2 := by
  let R := max ε ‖Y‖
  let Q := max ε ‖X‖
  have hR : 0 < R := hε.trans_le (le_max_left _ _)
  have hQ : 0 < Q := hε.trans_le (le_max_left _ _)
  have hhalf : R / 2 ≤ Q := by
    rcases le_total ‖Y‖ ε with h | h
    · have heQ : ε ≤ Q := le_max_left _ _
      rw [show R = ε from max_eq_left h]
      linarith
    · have htri := norm_le_insert' Y X
      have hxQ : ‖X‖ ≤ Q := le_max_right _ _
      rw [max_eq_right h] at hxy
      rw [show R = ‖Y‖ from max_eq_right h]
      rw [norm_sub_rev Y X] at htri
      linarith
  change _ ≤ 10 / R ^ 2
  have hbound : 2 / Q ^ 2 ≤ 8 / R ^ 2 := by
    calc
      _ ≤ 2 / (R / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos (half_pos hR) 2)
          (pow_le_pow_left₀ (half_pos hR).le hhalf 2)
      _ = _ := by ring
  calc
    _ ≤ ‖coreForce ζ ε X‖ + ‖coreForce ζ ε Y‖ := norm_sub_le _ _
    _ ≤ 8 / R ^ 2 + 2 / R ^ 2 :=
      add_le_add ((cap_core_bound hζ hε X).trans hbound) (cap_core_bound hζ hε Y)
    _ = _ := by ring

/-- The time-weighted direct force terms are bounded by the marker dwell estimate. -/
theorem pth_excess_direct {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hZ : F.E.Solution Z) (hχ : RadialCutoff χ) (b : Bool) (i k : Fin N) (t v : ℝ) (hv : 0 < v) :
    let x u := (L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u k).1
    let y u := (Z u i).1 - (Z u k).1
    let ρ u := max (scRf N) ‖x u‖
    (∀ u ∈ Icc L.I.a L.I.b, scRf N ≤ ‖x u‖) →
    (∀ u ∈ Icc L.I.a L.I.b, ‖y u - x u‖ ≤ 1 / 2 * max (F.E.ε N) ‖x u‖) →
    (∀ u ∈ Icc L.I.a L.I.b, ρ u ≤ (N : ℝ)) →
    (∀ u ∈ Icc L.I.a L.I.b, |t - u| ≤ 48 * ρ u / v) →
    (∫ u in L.I.a..L.I.b, |t - u| * (charge N * ‖F.E.K N (y u) - F.E.K N (x u)‖)) +
      (∫ u in L.I.a..L.I.b, |t - u| * (charge N * ‖radialForce χ (F.E.K N) (scD N / 4) (x u)‖)) ≤
        2000000 * logScale N * (charge N / v ^ 2) := by
  intro x y ρ hmin hrel hmax hgap
  let J := Icc L.I.a L.I.b
  let K := F.E.K N
  let Kr := radialForce χ K (scD N / 4)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hρ₀ (u : ℝ) : 0 < ρ u := hR.trans_le (le_max_left _ _)
  have hx : ContinuousOn x J :=
    (ratio_path_cont L.I F.E hE ht b _).fst.sub (ratio_path_cont L.I F.E hE ht b _).fst
  have hρ : ContinuousOn ρ J := continuousOn_const.sup' hx.norm
  have hf : ContinuousOn (fun u => |t - u| * (charge N * ‖K (y u) - K (x u)‖)) J := by
    obtain ⟨hyc, hxc⟩ := pointwise_pair_cont hE hN L.I ht Z hZ b i k
    exact (continuousOn_const.sub continuousOn_id).abs.mul (continuousOn_const.mul (hyc.sub hxc).norm)
  have hg : ContinuousOn (fun u => |t - u| * (charge N * ‖Kr (x u)‖)) J := by
    have hKr : Continuous Kr :=
      (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
    exact (continuousOn_const.sub continuousOn_id).abs.mul
      (continuousOn_const.mul (hKr.comp_continuousOn hx).norm)
  have hMaj : ContinuousOn (fun u => |t - u| * (12 * charge N / ρ u ^ 2)) J :=
    (continuousOn_const.sub continuousOn_id).abs.mul
      (continuousOn_const.div (hρ.pow 2) (fun u _ => (pow_pos (hρ₀ u) 2).ne'))
  have hk (u : ℝ) (hu : u ∈ J) :
      ‖K (y u) - K (x u)‖ ≤ 10 / ρ u ^ 2 ∧ ‖Kr (x u)‖ ≤ 2 / ρ u ^ 2 := by
    have hr : ρ u ≤ max (F.E.ε N) ‖x u‖ := max_le
      ((hmin u hu).trans (le_max_right _ _)) (le_max_right _ _)
    have hr' := pow_le_pow_left₀ (hρ₀ u).le hr 2
    refine ⟨(pth_excess_direct_kernel hE.cut hε (y u) (x u) (hrel u hu)).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (hρ₀ u) 2) hr'), ?_⟩
    have hχr := hχ.range (‖x u‖ / (scD N / 4))
    unfold Kr radialForce
    rw [norm_smul, Real.norm_of_nonneg hχr.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχr.2).trans ?_
    exact (cap_core_bound hE.cut hε (x u)).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (hρ₀ u) 2) hr')
  change (∫ u in L.I.a..L.I.b, |t - u| * (charge N * ‖K (y u) - K (x u)‖)) +
    (∫ u in L.I.a..L.I.b, |t - u| * (charge N * ‖Kr (x u)‖)) ≤ _
  rw [← intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc ht.order)
    (hg.intervalIntegrable_of_Icc ht.order)]
  calc
    _ ≤ ∫ u in L.I.a..L.I.b, |t - u| * (12 * charge N / ρ u ^ 2) := by
      apply intervalIntegral.integral_mono_on ht.order
        ((hf.add hg).intervalIntegrable_of_Icc ht.order) (hMaj.intervalIntegrable_of_Icc ht.order)
      intro u hu
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk u hu).1 hq) (abs_nonneg (t - u))
      have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hk u hu).2 hq) (abs_nonneg (t - u))
      exact (add_le_add h₁ h₂).trans_eq (by ring)
    _ = ∫ u in Icc L.I.a L.I.b, |t - u| * (12 * charge N / ρ u ^ 2) := by
      rw [intervalIntegral.integral_of_le ht.order, integral_Icc_eq_integral_Ioc]
    _ ≤ _ := pth_excess_dwell hN L.I.a L.I.b t v ht.order hv ρ hρ
      (fun _ _ => le_max_left _ _) hmax hgap

end ChaosF.Proofs
