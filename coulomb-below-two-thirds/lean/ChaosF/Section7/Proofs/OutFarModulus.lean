module

public import ChaosF.Section7.Proofs.OutFarLip
public import ChaosF.Section2.Proofs.ExtInst

/-! # Time interpolation of a centred row

Compare the averages at two times by transporting a single mark. The speed
cutoff controls the displacement on a good set. On the exceptional set the
uniform bound on the truncated force suffices. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

lemma out_mean_modulus {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) {f g : Ω → Pos} (hf : Integrable f μ)
    (hg : Integrable g μ) {B M : ℝ} (hB : 0 ≤ B)
    (hgood : ∀ w ∈ G, ‖f w - g w‖ ≤ B)
    (hbound : ∀ w, ‖f w - g w‖ ≤ M) :
    ‖(∫ w, f w ∂μ) - ∫ w, g w ∂μ‖ ≤ B + μ.real Gᶜ * M := by
  rw [← integral_sub hf hg]
  have hi : Integrable (Gᶜ.indicator (fun _ : Ω => M)) μ :=
    (integrable_const M).indicator hG.compl
  refine (norm_integral_le_of_norm_le ((integrable_const B).add hi)
    (Filter.Eventually.of_forall fun w => ?_)).trans_eq ?_
  · change ‖f w - g w‖ ≤ B + Gᶜ.indicator (fun _ : Ω => M) w
    by_cases hw : w ∈ G
    · simpa [hw] using hgood w hw
    · rw [indicator_of_mem (show w ∈ Gᶜ from hw)]
      exact (hbound w).trans (le_add_of_nonneg_left hB)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const B) hi, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hG.compl, smul_eq_mul]

private lemma out_mean_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure Phase} {X : Ω → Phase} (hp : MeasurePreserving X μ ν)
    {K : Pos → Pos} (hm : Measurable K) (x : Pos) :
    (∫ w : Phase, K (x - w.1) ∂ν) = ∫ z, K (x - (X z).1) ∂μ := by
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable
    (hm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable

lemma out_kernel_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν ν' : Measure Phase} {X Y : Ω → Phase} (hp : MeasurePreserving X μ ν)
    (hp' : MeasurePreserving Y μ ν') {G : Set Ω} (hG : MeasurableSet G)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hbad : μ.real Gᶜ ≤ d ^ 3)
    {K : Pos → Pos} (hm : Measurable K) (hK : ∀ x, ‖K x‖ ≤ 16 / d ^ 2)
    {x y : Pos} (hgood : ∀ z ∈ G, ‖K (x - (X z).1) - K (y - (Y z).1)‖ ≤ C * d) :
    ‖(∫ w : Phase, K (x - w.1) ∂ν) - ∫ w : Phase, K (y - w.1) ∂ν'‖ ≤ (C + 32) * d := by
  have hi (Z : Ω → Phase) (hZ : Measurable Z) (v : Pos) :
      Integrable (fun z => K (v - (Z z).1)) μ :=
    (integrable_const (16 / d ^ 2)).mono'
      (hm.comp (measurable_const.sub (measurable_fst.comp hZ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hK _)
  rw [out_mean_transport hp hm, out_mean_transport hp' hm]
  have hh (z : Ω) : ‖K (x - (X z).1) - K (y - (Y z).1)‖ ≤ 32 / d ^ 2 := by
    refine (norm_sub_le _ _).trans ((add_le_add (hK _) (hK _)).trans_eq ?_)
    ring
  refine (out_mean_modulus hG (hi X hp.measurable x) (hi Y hp'.measurable y)
    (mul_nonneg hC hd.le) hgood hh).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hbad
    (show 0 ≤ 32 / d ^ 2 by positivity)) _).trans_eq ?_
  field_simp

/-- Two displacements of size at most q⁵ change the far pair by O(d). -/
lemma out_pair_small {d q C : ℝ} (hq : 0 < q) (hq2 : q ≤ 1 / 2) (hqd : q ≤ d) (hC : 0 ≤ C)
    {K : Pos → Pos} (hlip : ∀ x y, ‖x - y‖ ≤ d / 8 → ‖K x - K y‖ ≤ C * ‖x - y‖ / d ^ 3)
    {x x' y y' : Pos} (hx : ‖x - x'‖ ≤ q ^ 5) (hy : ‖y - y'‖ ≤ q ^ 5) :
    ‖K (x - y) - K (x' - y')‖ ≤ 2 * C * d := by
  have hd : 0 < d := hq.trans_le hqd
  have h : ‖x - y - (x' - y')‖ ≤ 2 * q ^ 5 := by
    rw [show x - y - (x' - y') = x - x' - (y - y') by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (two_mul _).symm)
  have hp := pow_le_pow_left₀ hq.le hq2 4
  have hs : 2 * q ^ 5 ≤ d / 8 := by nlinarith [mul_le_mul_of_nonneg_left hp hq.le]
  have h5 : q ^ 5 ≤ d ^ 4 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by linarith : q ≤ 1)).trans
      (pow_le_pow_left₀ hq.le hqd 4)
  refine (hlip _ _ (h.trans hs)).trans ((div_le_iff₀ (by positivity : 0 < d ^ 3)).2 ?_)
  calc
    _ ≤ C * (2 * d ^ 4) := mul_le_mul_of_nonneg_left (h.trans (by linarith)) hC
    _ = 2 * C * d * d ^ 3 := by ring

/-- Sum a raw kernel bound and a mean bound over all partners once. -/
lemma out_cen_change {N : ℕ} (hN : 2 ≤ N) (χ ζ : ℝ → ℝ) (ε d : ℝ)
    (ν ν' : Measure Phase) (Z Z' : Config N) (i : Fin N)
    {B M : ℝ} (hBM : 0 ≤ B + M)
    (hk : ∀ j, ‖outForce χ ζ ε d ((Z i).1 - (Z j).1) -
        outForce χ ζ ε d ((Z' i).1 - (Z' j).1)‖ ≤ B)
    (hm : ‖(∫ w : Phase, outForce χ ζ ε d ((Z i).1 - w.1) ∂ν) -
        ∫ w : Phase, outForce χ ζ ε d ((Z' i).1 - w.1) ∂ν'‖ ≤ M) :
    ‖(∑ j ∈ Finset.univ.erase i, xt_cen χ ζ ε d (charge N) ν (Z i).1 (Z j)) -
      ∑ j ∈ Finset.univ.erase i, xt_cen χ ζ ε d (charge N) ν' (Z' i).1 (Z' j)‖ ≤ B + M := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, charge N * (B + M) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold xt_cen
      rw [integral_smul, integral_smul, ← smul_sub, ← smul_sub, ← smul_sub,
        norm_smul, Real.norm_of_nonneg hq]
      apply mul_le_mul_of_nonneg_left _ hq
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (add_le_add (hk j) hm)
    _ ≤ ∑ _j : Fin N, charge N * (B + M) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => mul_nonneg hq hBM
    _ = B + M := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, charge, mul_inv_cancel₀ hn.ne', one_mul]

end ChaosF.Proofs
