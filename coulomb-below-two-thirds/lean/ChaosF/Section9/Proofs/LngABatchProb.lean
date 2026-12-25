module

public import ChaosF.Section9.Proofs.LngABatch

/-! # Part F, Section 9: product bound for disjoint batches -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

lemma lngA_bev_prob {ι : Type} {N M : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν]
    (X : Fin M → Finset (Fin N)) (W : ι → Fin M → Set (Config N))
    (hm : ∀ σ i, MeasurableSet (W σ i))
    (hd : ∀ σ i (Z Z' : Config N), (∀ k ∈ X i, Z k = Z' k) → (Z ∈ W σ i ↔ Z' ∈ W σ i))
    (q : ι → ℝ) (hq : ∀ σ, 0 ≤ q σ)
    (hb : ∀ σ i, Measure.pi (fun _ : Fin N => ν) (W σ i) ≤ ENNReal.ofReal (q σ))
    (b : ι → ℕ) (F : Finset (VcBatch ι M)) (hF : lngA_bdis X F) (hc : ∀ x ∈ F, x.2.card = b x.1) :
    Measure.pi (fun _ : Fin N => ν) (lngA_bev W F) ≤ ENNReal.ofReal (∏ x ∈ F, q x.1 ^ b x.1) := by
  let J := (Σ _ : VcBatch ι M, Fin M)
  let I : Finset J := F.sigma fun x => x.2
  let P := Measure.pi (fun _ : Fin N => ν)
  let E (p : J) := W p.1.1 p.2
  let G (p : J) := (E p).indicator (fun _ : Config N => (1 : ℝ≥0∞))
  have hgm (p : J) : Measurable (G p) := measurable_const.indicator (hm p.1.1 p.2)
  have hdep (p : J) (Z Z' : Config N) (h : ∀ k ∈ X p.2, Z k = Z' k) : G p Z = G p Z' := by
    unfold G E
    simp only [indicator_apply]
    rw [hd p.1.1 p.2 Z Z' h]
  have hdis (p : J) (hp : p ∈ I) (p' : J) (hp' : p' ∈ I) (hne : p ≠ p') :
      Disjoint (X p.2) (X p'.2) := by
    obtain ⟨hpF, hpi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hp'F, hp'i⟩ := Finset.mem_sigma.mp hp'
    apply hF p.1 hpF p.2 hpi p'.1 hp'F p'.2 hp'i
    intro h
    exact hne (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
  have hmem (Z : Config N) : Z ∈ lngA_bev W F ↔ ∀ p ∈ I, Z ∈ E p := by
    constructor
    · intro h p hp
      obtain ⟨hpF, hpi⟩ := Finset.mem_sigma.mp hp
      exact h p.1 hpF p.2 hpi
    · intro h x hx i hi
      exact h ⟨x, i⟩ (Finset.mem_sigma.mpr ⟨hx, hi⟩)
  have hEq : lngA_bev W F = ⋂ p ∈ I, E p := by
    ext Z
    simpa only [mem_iInter] using hmem Z
  have hMeas : MeasurableSet (lngA_bev W F) := by
    rw [hEq]
    exact I.measurableSet_biInter fun p _ => hm p.1.1 p.2
  have hprod (Z : Config N) :
      (lngA_bev W F).indicator (fun _ : Config N => (1 : ℝ≥0∞)) Z = ∏ p ∈ I, G p Z := by
    by_cases hZ : Z ∈ lngA_bev W F
    · rw [indicator_of_mem hZ]
      exact (Finset.prod_eq_one fun p hp => indicator_of_mem ((hmem Z).1 hZ p hp) _).symm
    · rw [indicator_of_notMem hZ]
      obtain ⟨p, hp, hmiss⟩ : ∃ p ∈ I, Z ∉ E p := by
        by_contra! h
        exact hZ ((hmem Z).2 h)
      exact (Finset.prod_eq_zero hp (indicator_of_notMem hmiss _)).symm
  have hfactor : P (lngA_bev W F) = ∏ p ∈ I, P (E p) := by
    calc
      _ = ∫⁻ Z, (lngA_bev W F).indicator (fun _ : Config N => (1 : ℝ≥0∞)) Z ∂P := by
        rw [lintegral_indicator_const hMeas, one_mul]
      _ = ∫⁻ Z, ∏ p ∈ I, G p Z ∂P := lintegral_congr hprod
      _ = ∏ p ∈ I, ∫⁻ Z, G p Z ∂P := CoulombCutoff.lintegral_prod_indep ν I (fun p => X p.2) hdis G hgm hdep
      _ = _ := by
        refine Finset.prod_congr rfl fun p _ => ?_
        unfold G E
        rw [lintegral_indicator_const (hm p.1.1 p.2), one_mul]
  rw [hfactor]
  calc
    _ ≤ ∏ p ∈ I, ENNReal.ofReal (q p.1.1) := Finset.prod_le_prod' fun p _ => hb p.1.1 p.2
    _ = ∏ x ∈ F, (ENNReal.ofReal (q x.1)) ^ b x.1 := by
      dsimp only [I]
      rw [Finset.prod_sigma]
      refine Finset.prod_congr rfl fun x hx => ?_
      change ∏ _i ∈ x.2, ENNReal.ofReal (q x.1) = (ENNReal.ofReal (q x.1)) ^ b x.1
      rw [Finset.prod_const, hc x hx]
    _ = _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun x _ => pow_nonneg (hq x.1) _)]
      exact Finset.prod_congr rfl fun x _ => (ENNReal.ofReal_pow (hq x.1) _).symm

end ChaosF.Proofs
