module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedReplace
public import ChaosF.Section7.Proofs.ArrWeightedRowAll
public import ChaosF.Section4.FrameDefs

/-! Replacement envelope for weighted maxima of centered impulses. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

private lemma arr_weighted_out_envelope {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (x : Pos) :
    ‖outForce χ ζ ε d x‖ ≤ 64 * (1 / (d + ‖x‖)^2) := by
  by_cases hn : ‖x‖ ≤ d / 4
  · rw [xt_out_zero hχ hd hn, norm_zero]
    positivity
  · have hn' : 0 < ‖x‖ := by linarith
    refine (xt_out_le hχ hζ hε hd x).1.trans ?_
    have hp : 0 < (d + ‖x‖)^2 := by positivity
    have hle : (d + ‖x‖)^2 ≤ 64 * ‖x‖^2 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ d + ‖x‖)
        (show d + ‖x‖ ≤ 8 * ‖x‖ by linarith) 2
      nlinarith only [h]
    rw [← one_div, mul_one_div, div_le_div_iff₀ (by positivity) hp]
    simpa using hle

theorem arr_weighted_update (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (E : Env)
    (he : E.Good pad Cf cf) (hT : E.T = T) (N : ℕ) (hN : 2 ≤ N)
    (s a b d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hs : s ∈ Icc a b) (hd : 0 < d)
    (n : ℕ) (x : Fin n → ℝ → Pos) (w : Fin n → ℝ) (hx : ∀ i, Continuous (x i))
    (hw : ∀ i, 0 ≤ w i) (J : Finset (Fin N)) :
    let μ := RepulsiveChaos.markLaw E.f s
    let g := fun i (u : ℝ) (z : Phase) => charge N • outForce χ E.ζ (E.ε N) d (x i u - (E.φ u s z).1)
    let F := fun Z => ∑ i, w i * sSup ((fun t => ‖arr_weighted_Z μ J (g i) a t Z‖) '' Icc a b)
    let G := fun z : Phase => ∫ u in a..b, ∑ i, w i * (1 / (d + ‖x i u - (E.φ u s z).1‖)^2)
    ∀ X Y k, (∀ i, i ≠ k → X i = Y i) →
      F X - F Y ≤ 64 * charge N * G (X k) + 64 * charge N * G (Y k) := by
  intro μ g F G X Y k hXY
  have hW : Icc a b ⊆ paddedWindow E.T pad := by
    intro u hu
    change -pad < u ∧ u < E.T + pad
    constructor <;> linarith [he.data.pad_pos, hu.1, hu.2]
  have hsW := hW hs
  have : IsProbabilityMeasure μ := (dns_markLaw_facts he.data.toDensData s hsW).1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  let B (i : Fin n) (z : Phase) (u : ℝ) := 1 / (d + ‖x i u - (E.φ u s z).1‖)^2
  let C := 64 * charge N
  have hBi (i : Fin n) (z : Phase) : IntervalIntegrable (B i z) volume a b := by
    have hφ : ContinuousOn (fun u : ℝ => E.φ u s z) (Icc a b) :=
      (im_cont_var he.flow hsW hW).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu => ⟨hu, mem_univ _⟩)
    have hdist := ((hx i).continuousOn.sub hφ.fst).norm
    exact (continuousOn_const.div ((continuousOn_const.add hdist).pow 2)
      (fun u _ => by positivity : ∀ u ∈ Icc a b, (d + ‖x i u - (E.φ u s z).1‖)^2 ≠ 0)
      ).intervalIntegrable_of_Icc hab
  have hsum (z : Phase) : (∑ i, w i * (C * ∫ u in a..b, B i z u)) = C * G z := by
    dsimp only [G]
    change _ = C * ∫ u in a..b, ∑ i, w i * B i z u
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hBi i z).const_mul (w i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have hrow (i : Fin n) :
      sSup ((fun t => ‖arr_weighted_Z μ J (g i) a t X‖) '' Icc a b) -
      sSup ((fun t => ‖arr_weighted_Z μ J (g i) a t Y‖) '' Icc a b) ≤
        C * (∫ u in a..b, B i (X k) u) + C * (∫ u in a..b, B i (Y k) u) := by
    obtain ⟨g', hg', hcap, hagree⟩ :=
      arr_weighted_source_clamped he.flow hχ he.cut hε hd hq hsW
        (hW ⟨le_rfl, hab⟩) (hW ⟨hab, le_rfl⟩) hab (x i) (hx i)
    have hZ (Z : Config N) (t : ℝ) (ht : t ∈ Icc a b) :
        ‖arr_weighted_Z μ J (g i) a t Z‖ = ‖arr_weighted_Z μ J g' a t Z‖ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hEq (z : Phase) : g' u z = g i u z := hagree u ⟨hu.1, hu.2.trans ht.2⟩ z
      simp_rw [hEq]
    have hS (Z : Config N) : ((fun t => ‖arr_weighted_Z μ J (g i) a t Z‖) '' Icc a b) =
        ((fun t => ‖arr_weighted_Z μ J g' a t Z‖) '' Icc a b) :=
      Set.image_congr (hZ Z)
    have hBnd (z : Phase) : (∫ u in a..b, ‖g' u z‖) ≤ C * ∫ u in a..b, B i z u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab
        (arr_weighted_ui_integrable g' hg' hab (fun u _ => hcap u) z).norm
        ((hBi i z).const_mul C) fun u hu => ?_
      rw [hagree u hu, norm_smul, Real.norm_of_nonneg hq]
      have h := mul_le_mul_of_nonneg_left
        (arr_weighted_out_envelope hχ he.cut hε hd (x i u - (E.φ u s z).1)) hq
      exact h.trans_eq (by dsimp [C, B]; ring)
    rw [hS X, hS Y]
    exact (arr_weighted_replace μ J g' hg' hab (by positivity) (fun u _ => hcap u) X Y k hXY).trans
      (add_le_add (hBnd _) (hBnd _))
  dsimp only [F]
  rw [← Finset.sum_sub_distrib, ← hsum (X k), ← hsum (Y k), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hrow i) (hw i)

end ChaosF.Proofs
