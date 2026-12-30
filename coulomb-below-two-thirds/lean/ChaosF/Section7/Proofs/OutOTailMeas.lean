module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOTailSecond

/-! # Measurability and replacement bounds for the time-weighted tail -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset S7

noncomputable def out_o_tail_g {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (d : ℝ) (w : ℝ → ℝ) (x : Phase) (u : ℝ) (z : Phase) : Pos :=
  w u • (charge N • outForce χ E.ζ (E.ε N) d
    ((E.φ u (I.from' b) x).1 - (E.φ u (I.from' b) z).1))

noncomputable def out_o_tail_Z {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (d : ℝ) (w : ℝ → ℝ) (J : Finset (Fin N)) (Z : Config N) (x : Phase) : Pos :=
  arr_weighted_Z (RepulsiveChaos.markLaw E.f (I.from' b)) J
    (out_o_tail_g E I b χ d w x) I.a I.b Z

private lemma out_o_tail_source_bounds {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (J : Finset (Fin N)) (g : ℝ → (Phase × Phase) → Pos)
    (hg : Measurable (Function.uncurry g)) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hcap : ∀ u p, ‖g u p‖ ≤ M) :
    let F (Z : Config N) (x : Phase) := arr_weighted_Z μ J (fun u z => g u (x,z)) a b Z
    Measurable (Function.uncurry F) ∧
      (∀ Z x, ‖F Z x‖ ≤ (2*N*M)*(b-a)) ∧
      ∀ Z Z' k, (∀ i, i ≠ k → Z i = Z' i) → ∀ x, ‖F Z x-F Z' x‖ ≤ 2*M*(b-a) := by
  classical
  intro F
  let A := arr_weighted_ui g a b
  have hA : Measurable A := arr_weighted_ui_meas g hg hab
  let m (x : Phase) := ∫ z, A (x,z) ∂μ
  have hA' : Measurable (Function.uncurry fun x z => A (x,z)) := hA
  have hm : Measurable m := (hA'.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have hsum (Z : Config N) (x : Phase) : F Z x = ∑ i ∈ J, (A (x,Z i)-m x) := by
    have hgm : Measurable (Function.uncurry fun u z => g u (x,z)) :=
      hg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact arr_weighted_Z_as_sum μ J (fun u z => g u (x,z)) hgm hab
      (fun u _ z => hcap u (x,z)) Z
  have hAb (x z : Phase) : ‖A (x,z)‖ ≤ (b-a)*M := arr_weighted_ui_bound g hab (fun t _ p => hcap t p) _
  have hmb (x : Phase) : ‖m x‖ ≤ (b-a)*M := by
    simpa only [m, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall (hAb x)))
  have hB : 0 ≤ 2*((b-a)*M) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (fun p : Config N × Phase => F p.1 p.2)
    simp_rw [hsum]
    exact Finset.measurable_sum _ fun i _ =>
      (hA.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).sub
        (hm.comp measurable_snd)
  · intro Z x
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ J, ‖A (x,Z i)-m x‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ J, 2*((b-a)*M) := sum_le_sum fun i _ =>
        ((norm_sub_le _ _).trans (add_le_add (hAb x (Z i)) (hmb x))).trans_eq (by ring)
      _ = (J.card : ℝ)*(2*((b-a)*M)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ)*(2*((b-a)*M)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin N)) hB
      _ = _ := by ring
  · intro Z Z' k hZ x
    rw [hsum, hsum, ← sum_sub_distrib]
    simp_rw [sub_sub_sub_cancel_right]
    by_cases hk : k ∈ J
    · rw [sum_eq_single_of_mem k hk (fun i _ hi => by rw [hZ i hi, sub_self])]
      exact ((norm_sub_le _ _).trans (add_le_add (hAb x (Z k)) (hAb x (Z' k)))).trans_eq (by ring)
    · have hsum₀ : ∑ i ∈ J, (A (x,Z i)-A (x,Z' i)) = 0 :=
        sum_eq_zero fun i hi => by rw [hZ i (fun e => hk (e ▸ hi)), sub_self]
      rw [hsum₀, norm_zero]
      nlinarith only [hB]

theorem out_o_tail_meas (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ)
    {N : ℕ} (hn : 2 ≤ N) (E : Env) (I : Step N) (hE : E.Good pad Cf cf) (_hT : E.T = T)
    (ht : I.InTime E.T) (_hh : 0 < I.h) (_hh₁ : I.h ≤ 1) (d : ℝ)
    (hqd : charge N ≤ d) (_hd₁ : d ≤ 1) (b : Bool) (J : Finset (Fin N)) (w : ℝ → ℝ)
    (hw : Continuous w) (hw₁ : ∀ u ∈ Icc I.a I.b, |w u| ≤ 1) :
    Measurable (Function.uncurry (out_o_tail_Z E I b χ d w J)) ∧
      (∀ Z x, ‖out_o_tail_Z E I b χ d w J Z x‖ ≤ 32*I.h/d^2) ∧
      ∀ Z Z' k, (∀ i, i ≠ k → Z i = Z' i) → ∀ x,
        ‖out_o_tail_Z E I b χ d w J Z x - out_o_tail_Z E I b χ d w J Z' x‖ ≤ 32*charge N*I.h/d^2 := by
  let s := I.from' b
  let μ := RepulsiveChaos.markLaw E.f s
  have hs := miss_padded hE ht (miss_from_mem ht b)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s hs).1
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hd : 0 < d := hq.trans_le hqd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  let M := charge N*(16/d^2)
  have hM : 0 ≤ M := by unfold M; positivity
  let c (u : ℝ) := max I.a (min u I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock hE.flow hs c hc (fun u => miss_padded hE ht (hcm u))
  let g (u : ℝ) (p : Phase × Phase) := out_o_tail_g E I b χ d w p.1 (c u) p.2
  have hg : Measurable (Function.uncurry g) := by
    have h₁ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.1) :=
      hflow.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    have h₂ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.2) :=
      hflow.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    have hV := ((xt_out_meas hχ hE.cut hε d).comp (h₁.fst.sub h₂.fst).measurable).const_smul (charge N)
    have hw' : Measurable (fun p : ℝ × (Phase × Phase) => w (c p.1)) :=
      (hw.comp hc).measurable.comp measurable_fst
    exact hw'.smul hV
  have hcap (u : ℝ) (p : Phase × Phase) : ‖g u p‖ ≤ M := by
    unfold g out_o_tail_g
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hq.le]
    refine (mul_le_of_le_one_left (mul_nonneg hq.le (norm_nonneg _)) (hw₁ _ (hcm u))).trans ?_
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hE.cut hε hd _).2 hq.le
  let F (Z : Config N) (x : Phase) := arr_weighted_Z μ J (fun u z => g u (x,z)) I.a I.b Z
  have he : F = out_o_tail_Z E I b χ d w J := by
    funext Z x
    unfold F out_o_tail_Z arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.order] at hu
    simp only [g, hce u hu]
    rfl
  obtain ⟨hm, hB, hU⟩ := out_o_tail_source_bounds μ J g hg ht.order hM hcap
  change Measurable (Function.uncurry F) at hm
  change ∀ Z x, ‖F Z x‖ ≤ _ at hB
  change ∀ Z Z' k, (∀ i, i ≠ k → Z i = Z' i) → ∀ x, ‖F Z x - F Z' x‖ ≤ _ at hU
  rw [he] at hm hB hU
  refine ⟨hm, ?_, ?_⟩
  · intro Z x
    have hNq : (N : ℝ)*charge N = 1 := mul_inv_cancel₀ hn₀.ne'
    calc
      _ ≤ (2*N*M)*(I.b-I.a) := hB Z x
      _ ≤ (2*N*M)*I.h := mul_le_mul_of_nonneg_left ht.length (by positivity)
      _ = 32*I.h/d^2 := by
        calc
          _ = ((N : ℝ)*charge N)*(32*I.h/d^2) := by unfold M; ring
          _ = _ := by rw [hNq, one_mul]
  · intro Z Z' k hZ x
    calc
      _ ≤ 2*M*(I.b-I.a) := hU Z Z' k hZ x
      _ ≤ 2*M*I.h := mul_le_mul_of_nonneg_left ht.length (by positivity)
      _ = _ := by unfold M; ring

end ChaosF.Proofs
