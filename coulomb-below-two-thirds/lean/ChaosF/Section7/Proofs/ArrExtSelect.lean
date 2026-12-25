module

public import ChaosF.Section4.Proofs.TrpCen
public import ChaosF.Section7.Proofs.ArrExtClip

/-! # Retaining exterior receivers after clipping their prices -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

private noncomputable def arr_ext_clip_value (r : ℝ) (y : ℝ≥0∞) : ℝ :=
  (min y (ENNReal.ofReal r)).toReal / r

private lemma arr_ext_clip_value_bounds {r : ℝ} (hr : 0 < r) (y : ℝ≥0∞) :
    0 ≤ arr_ext_clip_value r y ∧ arr_ext_clip_value r y ≤ 1 := by
  have hmin : min y (ENNReal.ofReal r) ≤ ENNReal.ofReal r := min_le_right _ _
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmin
  rw [ENNReal.toReal_ofReal hr.le] at hreal
  exact ⟨div_nonneg ENNReal.toReal_nonneg hr.le, (div_le_one hr).mpr hreal⟩

private lemma arr_ext_select_mean (μ : Measure Phase) [IsProbabilityMeasure μ]
    (f : Phase → ℝ≥0∞) (hf : Measurable f) {p q M : ℝ} (hp : 0 < p) (hM : 0 < M)
    (hq : 0 ≤ q) (hm : ∫⁻ x, f x ∂μ ≤ ENNReal.ofReal (q*M)) :
    (∫ x, arr_ext_clip_value (M/p) (f x) ∂μ) ≤ q*p := by
  let r := M/p
  have hr : 0 < r := div_pos hM hp
  let g (x : Phase) := min (f x) (ENNReal.ofReal r)
  have hG (x : Phase) : g x ≤ ENNReal.ofReal r := min_le_right _ _
  have hfin (x : Phase) : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG x)
  have hg : Measurable g := hf.min measurable_const
  have hi : Integrable (fun x => (g x).toReal) μ := by
    refine Integrable.of_bound hg.ennreal_toReal.aestronglyMeasurable r
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal hr.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG x)
  have hbound : (∫ x, (g x).toReal ∂μ) ≤ q*M := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq hM.le)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact (lintegral_mono fun x => by
      rw [ENNReal.ofReal_toReal (hfin x)]
      exact min_le_left _ _).trans hm
  change (∫ x, (g x).toReal / r ∂μ) ≤ _
  rw [integral_div]
  apply (div_le_iff₀ hr).mpr
  convert hbound using 1
  dsimp [r]
  field_simp

private lemma arr_ext_select_sum {N : ℕ} (K : Finset (Fin N)) (U : Fin N → ℝ≥0∞)
    {r L : ℝ} (hr : 0 < r) (h : ∑ k ∈ K, arr_ext_clip_value r (U k) ≤ L) :
    let S := K.filter (fun k => U k ≤ ENNReal.ofReal r)
    ((K \ S).card : ℝ) ≤ L ∧ ∑ k ∈ S, U k ≤ ENNReal.ofReal (r*L) := by
  classical
  intro S
  have hs : S ⊆ K := Finset.filter_subset _ _
  have hB : ∀ k ∈ K \ S, arr_ext_clip_value r (U k) = 1 := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    have hlt : ENNReal.ofReal r ≤ U k :=
      le_of_not_ge fun hu => hk.2 (Finset.mem_filter.mpr ⟨hk.1, hu⟩)
    simp [arr_ext_clip_value, min_eq_right hlt, ENNReal.toReal_ofReal hr.le, hr.ne']
  have hsum (A : Finset (Fin N)) (hA : A ⊆ K) :
      (∑ k ∈ A, arr_ext_clip_value r (U k)) ≤ L :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA
      (fun k _ _ => (arr_ext_clip_value_bounds hr (U k)).1)).trans h
  refine ⟨?_, ?_⟩
  · have hcard := hsum (K \ S) Finset.sdiff_subset
    simpa only [Finset.sum_congr rfl hB, Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  · have hrepr (k : Fin N) (hk : k ∈ S) : U k = ENNReal.ofReal (r * arr_ext_clip_value r (U k)) := by
      have hu := (Finset.mem_filter.mp hk).2
      have hfin : U k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
      rw [arr_ext_clip_value, min_eq_left hu, mul_comm r, div_mul_cancel₀ _ hr.ne', ENNReal.ofReal_toReal hfin]
    calc
      _ = ENNReal.ofReal (∑ k ∈ S, r * arr_ext_clip_value r (U k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hr.le (arr_ext_clip_value_bounds hr (U k)).1)]
        exact Finset.sum_congr rfl hrepr
      _ ≤ _ := by rw [← Finset.mul_sum]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum S hs) hr.le)

theorem arr_ext_select (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (J K : Finset (Fin N)), Disjoint J K → ∀ (P : Config N → Phase → ℝ≥0∞) (M : ℝ),
        0 < M → Measurable (Function.uncurry P) →
        (∀ X Y, (∀ i ∈ J, X i = Y i) → P X = P Y) →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
          ∀ Z ∈ G, (∫⁻ x, P Z x ∂μ) ≤ ENNReal.ofReal (charge N*M) →
            let S := K.filter (fun k => P Z (Z k) ≤ ENNReal.ofReal (M / likelihoodScale N))
            ((K \ S).card : ℝ) ≤ C*likelihoodScale N ∧
              ∑ k ∈ S, P Z (Z k) ≤ ENNReal.ofReal (C*M) := by
  classical
  obtain ⟨C,hC,hclip⟩ := arr_ext_clip a ha
  refine ⟨C,hC,?_⟩
  intro N hn μ hμ J K hJK P M hM hP hdep
  let p := likelihoodScale N
  have hp : 0 < p := zero_lt_one.trans_le (tut_log_le_p N (by omega)).2
  let r := M/p
  have hr : 0 < r := div_pos hM hp
  let g (Z : Config N) (x : Phase) := arr_ext_clip_value r (P Z x)
  let E (Z : Config N) := ∫⁻ x, P Z x ∂μ
  let F (Z : Config N) := ∑ k ∈ K, g Z (Z k)
  let B := {Z | E Z ≤ ENNReal.ofReal (charge N*M) ∧ C*p < F Z}
  have hEm : Measurable E := hP.lintegral_prod_right'
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun k _ => ?_
    have hk : Measurable (fun Z : Config N => P Z (Z k)) :=
      hP.comp (measurable_id.prodMk (measurable_pi_apply k))
    exact ((hk.min measurable_const).ennreal_toReal).div_const _
  have hBm : MeasurableSet B :=
    (measurableSet_le hEm measurable_const).inter (measurableSet_lt measurable_const hFm)
  refine ⟨Bᶜ, ⟨hBm.compl, ?_⟩, ?_⟩
  · rw [compl_compl, one_mul]
    apply trp_fubini_le μ K B hBm
    intro Z₀
    have hfix (w : Config N) : P (K.piecewise w Z₀) = P Z₀ := by
      apply hdep
      intro i hi
      exact Finset.piecewise_eq_of_notMem K w Z₀ (fun hk => (Finset.disjoint_left.mp hJK hi hk))
    by_cases hE : E Z₀ ≤ ENNReal.ofReal (charge N*M)
    · have hg : Measurable (fun x => g Z₀ x) := by
        have hf : Measurable (P Z₀) := hP.comp (measurable_const.prodMk measurable_id)
        exact ((hf.min measurable_const).ennreal_toReal).div_const _
      have hm := arr_ext_select_mean μ (P Z₀)
        (hP.comp (measurable_const.prodMk measurable_id)) hp hM
        (by unfold charge; positivity) hE
      refine (measure_mono (t := {w | C*p < ∑ k ∈ K, g Z₀ (w k)}) ?_).trans ?_
      · intro w hw
        have hF : F (K.piecewise w Z₀) = ∑ k ∈ K, g Z₀ (w k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [g, hfix w, Finset.piecewise_eq_of_mem K w Z₀ hk]
        change C*p < ∑ k ∈ K, g Z₀ (w k)
        rw [← hF]
        exact hw.2
      · exact hclip N hn μ K (g Z₀) hg (fun x => arr_ext_clip_value_bounds hr _) hm
    · have he : {w | K.piecewise w Z₀ ∈ B} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        apply hE
        have hw' := hw.1
        change (∫⁻ x, P (K.piecewise w Z₀) x ∂μ) ≤ _ at hw'
        simpa only [hfix w] using hw'
      simp [he]
  · intro Z hZ hmean
    have hF : F Z ≤ C*p := le_of_not_gt fun hbad => hZ ⟨hmean, hbad⟩
    obtain ⟨hc,hs⟩ := arr_ext_select_sum K (fun k => P Z (Z k)) hr hF
    refine ⟨hc, hs.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    dsimp [r]
    field_simp
    rfl

end ChaosF.Proofs
