module

public import ChaosF.Section7.Proofs.ArrWeightedMainTail
public import ChaosF.Section7.Proofs.TutAux

/-! # Concentration for counts with weights clipped at one -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set

private lemma arr_ext_clip_mean {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Finset (Fin N)) (g : Phase → ℝ) (hg : Measurable g) (hi : Integrable g μ) :
    (∫ Z : Config N, (∑ k ∈ K, g (Z k)) ∂Measure.pi (fun _ : Fin N => μ)) =
      K.card * ∫ z, g z ∂μ := by
  let ν := Measure.pi (fun _ : Fin N => μ)
  have hmp (k : Fin N) := measurePreserving_eval (fun _ : Fin N => μ) k
  have hslice (k : Fin N) : ∫ Z : Config N, g (Z k) ∂ν = ∫ z, g z ∂μ := by
    rw [← (hmp k).map_eq]
    exact (integral_map (hmp k).measurable.aemeasurable hg.aestronglyMeasurable).symm
  have hf (k : Fin N) : Integrable (fun Z : Config N => g (Z k)) ν :=
    (hmp k).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ (fun k _ => hf k)]
  simp [hslice]

private lemma arr_ext_clip_replace {N : ℕ} (K : Finset (Fin N)) (g : Phase → ℝ)
    (hg : ∀ z, 0 ≤ g z) (X Y : Config N) (k : Fin N)
    (heq : ∀ i, i ≠ k → X i = Y i) :
    (∑ i ∈ K, g (X i)) - (∑ i ∈ K, g (Y i)) ≤ g (X k) + g (Y k) := by
  classical
  rw [← Finset.sum_sub_distrib]
  by_cases hk : k ∈ K
  · rw [Finset.sum_eq_single_of_mem k hk (fun i _ hi => by rw [heq i hi, sub_self])]
    linarith [hg (Y k)]
  · rw [Finset.sum_eq_zero (fun i hi => by rw [heq i (fun h => hk (h ▸ hi)), sub_self])]
    exact add_nonneg (hg _) (hg _)

theorem arr_ext_clip (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (K : Finset (Fin N)) (g : Phase → ℝ), Measurable g → (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
      (∫ z, g z ∂μ) ≤ charge N * likelihoodScale N →
      (Measure.pi fun _ : Fin N => μ) {Z | C * likelihoodScale N < ∑ k ∈ K, g (Z k)} ≤
        ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
  refine ⟨1 + 32*(a+2), by positivity, ?_⟩
  intro N hn μ hμ K g hg hb hm
  let p := likelihoodScale N
  let t := (a+2)*p
  let V := charge N*p
  let ν := Measure.pi (fun _ : Fin N => μ)
  let F (Z : Config N) : ℝ := ∑ k ∈ K, g (Z k)
  have hp : 1 ≤ p := (tut_log_le_p N (by omega)).2
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (by linarith) hp
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hV : 0 ≤ V := mul_nonneg hq (zero_le_one.trans hp)
  have hqN : (N : ℝ) * charge N = 1 := by
    unfold charge
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hr : (N : ℝ)*V = p := by dsimp [V]; rw [← mul_assoc, hqN, one_mul]
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hb z).1]; exact (hb z).2)
  have hg2 (z : Phase) : g z ^ 2 ≤ g z := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left (hb z).2 (hb z).1
  have hi2 : Integrable (fun z => g z ^ 2) μ :=
    hi.mono' (hg.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg2 z)
  have hv : (∫ z, g z ^ 2 ∂μ) ≤ V := (integral_mono hi2 hi hg2).trans hm
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun k _ => hg.comp (measurable_pi_apply k)
  have hFb : ∃ M : ℝ, ∀ Z, |F Z| ≤ M := by
    refine ⟨K.card, fun Z => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => (hb (Z k)).1))]
    exact (Finset.sum_le_sum fun k _ => (hb (Z k)).2).trans_eq (by simp)
  have htail := arr_weighted_main_tail μ g zero_le_one hV ht hb hi2 hv N F hFm hFb
    (arr_ext_clip_replace K g fun z => (hb z).1)
  have hmean : (∫ Z, F Z ∂ν) ≤ p := by
    rw [arr_ext_clip_mean μ K g hg hi]
    have hcard : (K.card : ℝ) ≤ N := by exact_mod_cast (K.card_le_univ.trans_eq (Fintype.card_fin N))
    calc
      _ ≤ (K.card : ℝ)*V := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (N : ℝ)*V := mul_le_mul_of_nonneg_right hcard hV
      _ = _ := hr
  have hsqrt : Real.sqrt (t*p) ≤ t := by
    have hpt : p ≤ t := le_mul_of_one_le_left (zero_le_one.trans hp) (by linarith)
    calc
      _ ≤ Real.sqrt (t*t) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpt (zero_le_one.trans ht))
      _ = _ := by rw [← pow_two, Real.sqrt_sq (zero_le_one.trans ht)]
  have hlevel : (∫ Z, F Z ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*V)) + t*1) ≤ (1+32*(a+2))*p := by
    rw [hr]
    calc
      _ ≤ p + 16*(t+t) := by gcongr; simp
      _ = _ := by dsimp [t]; ring
  have hexp : 2 * Real.exp (-t) ≤ Real.exp (-a*p) := by
    have h₂ : 2 ≤ Real.exp (2*p) :=
      (show (2:ℝ) ≤ 2*p+1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (2*p)*Real.exp (-t) := mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  exact ((measure_mono (fun Z hZ => hlevel.trans_lt hZ)).trans htail).trans
    (ENNReal.ofReal_le_ofReal hexp)

end ChaosF.Proofs
