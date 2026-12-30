module

public import ChaosF.Final.Proofs.GwkC
public import ChaosF.Final.Proofs.WpoDefs
public import ChaosF.Final.Proofs.FinMain

/-! # Work bound for a smooth potential (prefix `gwk_`): `gwk_workpot`.

With `P f s := ChaosData T pad C₀ c₀ f ∧ ∃ h, PotData T pad Cs h s`, the work bounds of `gwk_Near` and `gwk_Outer`
and the stop of the likelihood (`fin_stop_prop`) give `WorkPot`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal

/-- The total mass of the product law of a density is one. -/
theorem gwk_prob {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) (N : ℕ) :
    IsProbabilityMeasure (productLaw f 0 N) := by
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  obtain ⟨hfi, hf1⟩ := hf.probability 0 hmem0
  have hf0 : ∀ z, 0 ≤ f 0 z := fun z => (hf.positive 0 hmem0 z).le
  haveI : IsProbabilityMeasure (CoulombCutoff.initialMeasure (f 0)) := by
    refine ⟨?_⟩
    unfold CoulombCutoff.initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]
  change IsProbabilityMeasure (CoulombCutoff.initialLaw (f 0) N)
  unfold CoulombCutoff.initialLaw
  infer_instance

/-- The work bound of a smooth potential, from the work bounds of the relation and the stop of the likelihood. -/
theorem gwk_workpot {ζ χ : ℝ → ℝ} {β T pad C₀ c₀ Cs : ℝ}
    (hN : gwk_Near ζ χ T pad (fun f s => ChaosData T pad C₀ c₀ f ∧ ∃ h, PotData T pad Cs h s))
    (hO : gwk_Outer ζ χ T pad (fun f s => ChaosData T pad C₀ c₀ f ∧ ∃ h, PotData T pad Cs h s))
    (hstop : fin_stop_prop) (hζ : Cutoff ζ) (hχ : RadialCutoff χ) (hβ : BetaRange β) (hT : 0 < T) (hpad : 0 < pad) :
    WorkPot ζ β T pad C₀ c₀ Cs := by
  have hP : ∀ f s, (fun f s => ChaosData T pad C₀ c₀ f ∧ ∃ h, PotData T pad Cs h s) f s →
      BaseData T pad C₀ c₀ f ∧ VelData T pad Cs s := fun f s h =>
    ⟨h.1.toBaseData, by
      obtain ⟨_, hpot⟩ := h.2
      exact hpot.toVelData⟩
  obtain ⟨C₂, hC₂, hW⟩ := gwk_work hN hO hP hζ hχ hT hpad
  obtain ⟨Cb, cb, hCb, hcb, Nb, hbad⟩ := hstop ζ hζ β hβ T pad C₀ c₀ hT hpad
  obtain ⟨c₁, hc₁, N₁, hW'⟩ := hW (Cb + 1) (by linarith)
  have hm : 0 < min cb c₁ := lt_min hcb hc₁
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = min cb c₁ / 2 := ⟨_, rfl⟩
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact div_pos hm two_pos
  have hl1 : ℓ ≤ cb := by rw [hℓ]; linarith [min_le_left cb c₁]
  have hl2 : ℓ ≤ c₁ := by rw [hℓ]; linarith [min_le_right cb c₁]
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = max Nb N₁ := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 1 + C₂ * (Cb + 1) * T := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 2 + ∑ N ∈ Finset.range M₀, Real.exp (ℓ * likelihoodScale N) := ⟨_, rfl⟩
  have hCc2 : 2 ≤ Cc := by
    rw [hCc]
    have : 0 ≤ ∑ N ∈ Finset.range M₀, Real.exp (ℓ * likelihoodScale N) :=
      Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
    linarith
  refine ⟨Cw, Cc, ℓ, ?_, ?_, hℓpos, ?_⟩
  · rw [hCw]; positivity
  · linarith
  intro f hf h s hpot N hN2
  have hfs : (fun f s => ChaosData T pad C₀ c₀ f ∧ ∃ h, PotData T pad Cs h s) f s := ⟨hf, h, hpot⟩
  haveI := gwk_prob hf.toDensData N
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  by_cases hbig : M₀ ≤ N
  · have hNb : Nb ≤ N := by rw [hM₀] at hbig; omega
    have hN₁ : N₁ ≤ N := by rw [hM₀] at hbig; omega
    have hsub : {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
        |∫ u in (0 : ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
          Cw * likelihoodScale N} ⊆
        likelihoodBad ζ β T Cb f ∪ {Z₀ : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T
          ((Cb + 1) * likelihoodScale N) Z₀),
          likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
            max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} := by
      intro Z₀ hZ₀
      rw [Set.mem_setOf_eq] at hZ₀
      by_cases hLB : ∃ t ∈ Icc 0 T, Cb * likelihoodScale N < |likelihood ζ β f t Z₀|
      · exact Or.inl hLB
      by_cases hGE : ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T
          ((Cb + 1) * likelihoodScale N) Z₀),
          likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
            max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|
      · exact Or.inr hGE
      exfalso
      apply hZ₀
      intro t ht
      have hLB' : ∀ u ∈ Icc 0 T, |General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀| ≤
          Cb * likelihoodScale N := fun u hu => not_lt.1 (fun h' => hLB ⟨u, hu, h'⟩)
      have hsub0 : {u ∈ Icc 0 T | (Cb + 1) * likelihoodScale N ≤
          General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀} ⊆ ({T} : Set ℝ) := by
        intro u hu
        exfalso
        have h1 := hLB' u hu.1
        have h2 := le_abs_self (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀)
        nlinarith [hu.2]
      have hstopT : General.stopTime (coreForce ζ (coreRadius β N)) f T
          ((Cb + 1) * likelihoodScale N) Z₀ = T := by
        unfold General.stopTime
        rw [Set.union_eq_left.2 hsub0, csInf_singleton]
      have h1 : |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
          likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
            max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) :=
        not_lt.1 (fun h' => hGE ⟨t, by rw [hstopT]; exact ht, h'⟩)
      have hIb : |∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))| ≤
          (1 + Cb) * likelihoodScale N * t := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          (C := (1 + Cb) * likelihoodScale N)
          (f := fun u => likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))
          (fun u hu => by
            rw [uIoc_of_le ht.1] at hu
            have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans ht.2⟩
            rw [Real.norm_of_nonneg (add_nonneg hp.le (le_max_left _ _))]
            have hmax : max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀) ≤
                Cb * likelihoodScale N :=
              max_le (mul_nonneg hCb.le hp.le) ((le_abs_self _).trans (hLB' u hu'))
            nlinarith)
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hb
        exact hb
      have hIT : (∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) ≤ (1 + Cb) * likelihoodScale N * T :=
        le_trans (le_abs_self _) (hIb.trans (mul_le_mul_of_nonneg_left ht.2
          (mul_nonneg (by linarith) hp.le)))
      have hC2 := mul_le_mul_of_nonneg_left hIT hC₂.le
      rw [hCw]
      nlinarith [h1, hC2]
    have hb1 := hbad f hf N hNb hN2
    have hb2 := hW' β hβ f s hfs N hN₁ hN2
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hb1 hb2).trans ?_))
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-cb * likelihoodScale N) ≤ Real.exp (-ℓ * likelihoodScale N) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hl1 hp.le])
    have e2 : Real.exp (-c₁ * likelihoodScale N) ≤ Real.exp (-ℓ * likelihoodScale N) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hl2 hp.le])
    have e3 : 2 * Real.exp (-ℓ * likelihoodScale N) ≤ Cc * Real.exp (-ℓ * likelihoodScale N) :=
      mul_le_mul_of_nonneg_right hCc2 (Real.exp_pos _).le
    linarith
  · have hNM : N < M₀ := by omega
    have h1 : Real.exp (ℓ * likelihoodScale N) ≤ ∑ i ∈ Finset.range M₀, Real.exp (ℓ * likelihoodScale i) :=
      Finset.single_le_sum (f := fun i : ℕ => Real.exp (ℓ * likelihoodScale i))
        (fun i _ => (Real.exp_pos _).le) (Finset.mem_range.2 hNM)
    have hsmall : Real.exp (ℓ * likelihoodScale N) ≤ Cc := by
      rw [hCc]
      linarith
    have hone : 1 ≤ Cc * Real.exp (-ℓ * likelihoodScale N) := by
      have e : Real.exp (ℓ * likelihoodScale N) * Real.exp (-ℓ * likelihoodScale N) = 1 := by
        rw [← Real.exp_add]
        simp
      have := mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (-ℓ * likelihoodScale N)).le
      linarith
    exact (prob_le_one).trans (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal hone))

end ChaosF
