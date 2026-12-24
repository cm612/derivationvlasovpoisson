module
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Step.Rest.StepTransfer

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- (IP3-9a) Good/bad split of a time integral (abstract real analysis, no estimate): let `g = gfar + gnear` on `Icc a b`, all three integrable on `Icc a b`, `Bd` measurable with `volume (Bd ∩ Icc a b) ≤ ofReal ε`,
`|gfar u| ≤ F` for `u ∉ Bd`, `|gfar u| ≤ Cr` for all `u` (crude bound).  Then `|∫_{Icc a b} g| ≤ (b - a) F + ε Cr + ∫_{Icc a b} |gnear|`.
Route: `∫ g = ∫ gfar + ∫ gnear` (`integral_add`, `setIntegral_congr_fun`), `|∫ gnear| ≤ ∫ |gnear|` (`abs_integral_le_integral_abs`), `∫ gfar = ∫_{Icc \\ Bd} gfar + ∫_{Icc ∩ Bd} gfar` (`integral_add_compl`-type split of the set), the first `≤ F (b-a)`, the second `≤ Cr * ε`.
The last term is the ABSOLUTE near integrand: IP3-6 bounds `∑ |centredScore|` pair by pair, which is how it is proved.  [~30 lines] -/
theorem slice_good_bad (a b : ℝ) (hab : a ≤ b) (g gfar gnear : ℝ → ℝ) (hsum : ∀ u ∈ Icc a b, g u = gfar u + gnear u)
    (hg : IntegrableOn g (Icc a b)) (hfar : IntegrableOn gfar (Icc a b)) (hnear : IntegrableOn gnear (Icc a b))
    (Bd : Set ℝ) (hBd : MeasurableSet Bd) (ε : ℝ) (hε : volume (Bd ∩ Icc a b) ≤ ENNReal.ofReal ε) (F Cr : ℝ) (hF : 0 ≤ F) (hCr : 0 ≤ Cr)
    (hε0 : 0 ≤ ε) (hgood : ∀ u ∈ Icc a b, u ∉ Bd → |gfar u| ≤ F) (hcrude : ∀ u ∈ Icc a b, |gfar u| ≤ Cr) :
    |∫ u in Icc a b, g u| ≤ (b-a)*F + ε*Cr + ∫ u in Icc a b, |gnear u| := by
  have hI : MeasurableSet (Icc a b) := measurableSet_Icc
  have hsplit : ∫ u in Icc a b, g u = (∫ u in Icc a b, gfar u) + (∫ u in Icc a b, gnear u) := by
    rw [← integral_add hfar hnear]
    exact setIntegral_congr_fun hI (fun u hu => hsum u hu)
  have hnear' : |∫ u in Icc a b, gnear u| ≤ ∫ u in Icc a b, |gnear u| := abs_integral_le_integral_abs
  have hfin : volume (Icc a b) < ⊤ := measure_Icc_lt_top
  have hdec : (∫ u in Bd ∩ Icc a b, gfar u) + (∫ u in Icc a b \ Bd, gfar u) = ∫ u in Icc a b, gfar u := by
    rw [inter_comm]
    exact integral_inter_add_sdiff hBd hfar
  have hgoodpart : |∫ u in Icc a b \ Bd, gfar u| ≤ F * (b-a) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc a b \ Bd) (f := gfar) (C := F)
      (lt_of_le_of_lt (measure_mono sdiff_subset) hfin)
      (fun u hu => by rw [Real.norm_eq_abs]; exact hgood u hu.1 hu.2)
    have hr : volume.real (Icc a b \ Bd) ≤ b - a := by
      rw [← Real.volume_real_Icc_of_le hab]
      exact measureReal_mono sdiff_subset
    rw [Real.norm_eq_abs] at h
    calc |∫ u in Icc a b \ Bd, gfar u| ≤ F * volume.real (Icc a b \ Bd) := h
      _ ≤ F * (b-a) := mul_le_mul_of_nonneg_left hr hF
  have hbadpart : |∫ u in Bd ∩ Icc a b, gfar u| ≤ Cr * ε := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Bd ∩ Icc a b) (f := gfar) (C := Cr)
      (lt_of_le_of_lt hε (ENNReal.ofReal_lt_top))
      (fun u hu => by rw [Real.norm_eq_abs]; exact hcrude u hu.2)
    have hvr : volume.real (Bd ∩ Icc a b) ≤ ε := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hε0 hε
    rw [Real.norm_eq_abs] at h
    calc |∫ u in Bd ∩ Icc a b, gfar u| ≤ Cr * volume.real (Bd ∩ Icc a b) := h
      _ ≤ Cr * ε := mul_le_mul_of_nonneg_left hvr hCr
  have hfarI : |∫ u in Icc a b, gfar u| ≤ (b-a)*F + ε*Cr := by
    rw [← hdec]
    have h1 := abs_add_le (∫ u in Bd ∩ Icc a b, gfar u) (∫ u in Icc a b \ Bd, gfar u)
    linarith [hbadpart, hgoodpart, h1]
  rw [hsplit]
  linarith [abs_add_le (∫ u in Icc a b, gfar u) (∫ u in Icc a b, gnear u), hfarI, hnear']


/-- The row-violation event for one configuration: some label has `charge N * ∑ (…)⁻² > Rrow`. -/
def rowBadSet (δ c₀ Rrow : ℝ) (N : ℕ) : Set (Config N) :=
  {Z | ¬ ∀ i : Fin N, charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧
      ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N), (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ Rrow}

theorem rowBadSet_measurable (δ c₀ Rrow : ℝ) (N : ℕ) : MeasurableSet (rowBadSet δ c₀ Rrow N) := by
  have hset : rowBadSet δ c₀ Rrow N = (⋂ i : Fin N, {Z : Config N | charge N * ∑ j ∈ Finset.univ.filter
      (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧ ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N),
      (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ Rrow})ᶜ := by
    ext Z
    simp [rowBadSet]
  rw [hset]
  refine MeasurableSet.compl (MeasurableSet.iInter fun i => ?_)
  refine measurableSet_le ?_ measurable_const
  refine Measurable.const_mul ?_ _
  simp only [Finset.sum_filter]
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.setOf_and, Set.setOf_and]
    exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const))
  · fun_prop

/-- (IP3-7) Exceptional times: for every `Z` in a good set, the volume of the times of the stopped
interval at which the row property fails is at most `exp(-ℓ)`. Route: `transferred_tests` with
`times = ∅` and the row-violation test set (`rowBadSet`), whose probability is bounded by the row hypothesis
with `a = B+4`; then intersect with `goodInitial` (`sampleGood_inter_goodInitial`). -/
theorem bad_row_times (δ σ T pad Cdata cdata B c₀ : ℝ) (Rrow : ℕ → ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (∀ t ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood δ (B+4) 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
        charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(Z i).1-(Z j).1‖ ∧ ‖(Z i).1-(Z j).1‖ ≤ 2*radiusR δ N),
          (‖(Z i).1-(Z j).1‖^2)⁻¹ ≤ Rrow N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        MeasureTheory.volume {t ∈ Icc 0 (stopTime δ σ T B f Z) | ¬ ∀ i : Fin N,
          charge N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c₀*spacingD N ≤ ‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖ ∧
            ‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖ ≤ 2*radiusR δ N),
            (‖(particleFlow δ σ t Z i).1-(particleFlow δ σ t Z j).1‖^2)⁻¹ ≤ Rrow N} ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨C, c, hC, hc, N₀, htr⟩ :=
    transferred_tests δ σ T pad Cdata cdata B (B+4) 0 hδ hδ' hσ hσ1 hB (by linarith)
  refine ⟨C, c, hC, hc, N₀, fun f hf N hN hN2 hrowhyp => ?_⟩
  have hA : MeasurableSet {p : ℝ × Config N | p.2 ∈ rowBadSet δ c₀ (Rrow N) N} :=
    measurable_snd (rowBadSet_measurable δ c₀ (Rrow N) N)
  have hprob : ∀ t ∈ Icc 0 T, productLaw f t N {Z | (t,Z) ∈ {p : ℝ × Config N | p.2 ∈ rowBadSet δ c₀ (Rrow N) N}} ≤
      ENNReal.ofReal (Real.exp (-(B+4)*likelihoodScale δ N)) := by
    intro t ht
    obtain ⟨G, hG, hGrow⟩ := hrowhyp t ht
    have hsub : {Z | (t,Z) ∈ {p : ℝ × Config N | p.2 ∈ rowBadSet δ c₀ (Rrow N) N}} ⊆ Gᶜ := by
      intro Z hZ hZG
      exact hZ (fun i => hGrow Z hZG i)
    calc productLaw f t N {Z | (t,Z) ∈ {p : ℝ × Config N | p.2 ∈ rowBadSet δ c₀ (Rrow N) N}}
        ≤ productLaw f t N Gᶜ := measure_mono hsub
      _ ≤ ENNReal.ofReal (1 * Real.exp (-(B+4)*likelihoodScale δ N)) := hG.2
      _ = ENNReal.ofReal (Real.exp (-(B+4)*likelihoodScale δ N)) := by rw [one_mul]
  obtain ⟨G, hG, hGprop⟩ := htr f hf N hN hN2 ∅ (fun t ht => by simp at ht) (by simp)
    {p : ℝ × Config N | p.2 ∈ rowBadSet δ c₀ (Rrow N) N} hA hprob
  refine ⟨G ∩ goodInitial δ σ, StepRest.sampleGood_inter_goodInitial (by omega) hσ hσ1 hf hG,
    Set.inter_subset_right, fun Z hZ => ?_⟩
  exact (hGprop Z hZ.1).2

end RepulsiveChaos.RestartRest
