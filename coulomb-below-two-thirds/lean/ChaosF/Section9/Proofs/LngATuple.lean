module

public import ChaosF.Section9.Proofs.LngAVisitCount
public import ChaosF.Section3.Proofs.GroupOmit

/-! # Uniform counts of disjoint tuples for sublists of visit tests -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set Classical
open scoped ENNReal

lemma lngA_tuple_mass {N w : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν]
    (S : Set (Fin w → Phase)) :
    let μ := Measure.pi fun _ : Fin w => ν
    ∑ e : Fin w ↪ Fin N, Measure.pi (fun _ : Fin N => ν)
        {Z | (fun j => Z (e j)) ∈ toMeasurable μ S} ≤
      ENNReal.ofReal ((N : ℝ) ^ w * (μ S).toReal) := by
  let μ := Measure.pi fun _ : Fin w => ν
  have he (e : Fin w ↪ Fin N) : Measure.pi (fun _ : Fin N => ν)
        {Z | (fun j => Z (e j)) ∈ toMeasurable μ S} = μ S :=
    (go_marginal ν e e.injective _ (measurableSet_toMeasurable μ S)).trans
      (measure_toMeasurable S)
  have hc : Fintype.card (Fin w ↪ Fin N) ≤ N ^ w := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact Nat.descFactorial_le_pow _ _
  change (∑ e : Fin w ↪ Fin N, Measure.pi (fun _ : Fin N => ν)
      {Z | (fun j => Z (e j)) ∈ toMeasurable μ S}) ≤ ENNReal.ofReal ((N : ℝ) ^ w * (μ S).toReal)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ) ^ w), ENNReal.ofReal_pow (Nat.cast_nonneg N),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem lngA_tuple_count (a κ : ℝ) (ha : 0 < a) (hκ : 0 < κ) (m w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ν : Measure Phase, IsProbabilityMeasure ν →
      ∀ (Γ : Finset VisitTest), Γ.card + 1 ≤ (2 * N) ^ (40 * m + 62) →
      ∀ A : Finset VisitTest → Set (Fin w → Phase), ∃ G : Set (Config N),
        SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
        ∀ Z ∈ G, ∀ σ ⊆ Γ, ∀ F : Finset (Fin w ↪ Fin N),
          (∀ e ∈ F, (fun j => Z (e j)) ∈ A σ) →
          (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') →
          (F.card : ℝ) ≤ C * (σ.card + likelihoodScale N / logScale N +
            (N : ℝ) ^ κ * ((N : ℝ) ^ w * (Measure.pi (fun _ : Fin w => ν) (A σ)).toReal)) := by
  let m' := 2 * (40 * m + 62)
  obtain ⟨C, hC, N₀, hcount⟩ := witness_count_generic (α := Phase) w m'
    (40 * (m : ℝ) + 63) κ a (100315 * eta) (by positivity) hκ ha (by norm_num [eta])
    (fun N ν _ support V hV hdep b => disjoint_witness_tail_proof ν support V hV hdep b)
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN₀ hN ν hν Γ hΓ A
  let _ : IsProbabilityMeasure ν := hν
  let ρ := Measure.pi fun _ : Fin w => ν
  let v (c : ↥Γ.powerset) : ℝ := c.1.card
  let μ (c : ↥Γ.powerset) : ℝ := (N : ℝ) ^ w * (ρ (A c.1)).toReal
  let W (c : ↥Γ.powerset) := toMeasurable ρ (A c.1)
  have hΓ' : Γ.card ≤ N ^ m' := by
    calc
      Γ.card ≤ Γ.card + 1 := Nat.le_succ _
      _ ≤ (2 * N) ^ (40 * m + 62) := hΓ
      _ ≤ (N ^ 2) ^ (40 * m + 62) := by
        apply Nat.pow_le_pow_left
        simpa only [pow_two] using Nat.mul_le_mul_right N hN
      _ = N ^ m' := by rw [← pow_mul]
  have hdata (c : ↥Γ.powerset) : 0 ≤ v c ∧ v c ≤ (N : ℝ) ^ m' ∧ 0 ≤ μ c ∧ MeasurableSet (W c) := by
    have hc : c.1.card ≤ Γ.card := Finset.card_le_card (Finset.mem_powerset.mp c.property)
    have hv : v c ≤ (N : ℝ) ^ m' := by
      dsimp only [v]
      exact_mod_cast hc.trans hΓ'
    exact ⟨Nat.cast_nonneg _, hv,
      mul_nonneg (by positivity) ENNReal.toReal_nonneg, measurableSet_toMeasurable ρ _⟩
  obtain ⟨G, hG, hbound⟩ := hcount N hN₀ hN ν hν (↥Γ.powerset) v μ W hdata
    (fun s hs => lngA_sub_entropy hN Γ hΓ s hs) (fun c => lngA_tuple_mass ν (A c.1))
  refine ⟨G, ?_, ?_⟩
  · simpa only [SampleGood, likelihoodScale, one_mul] using hG
  intro Z hZG σ hσ F hF hdis
  let c : ↥Γ.powerset := ⟨σ, Finset.mem_powerset.mpr hσ⟩
  exact hbound Z hZG c F (fun e he => subset_toMeasurable ρ _ (hF e he)) hdis

lemma lngA_inter {a : ℝ} {N : ℕ} (hN : 2 ≤ N) {μ : Measure (Config N)}
    {G G' : Set (Config N)} (h : SampleGood (a + 1) 1 μ G) (h' : SampleGood (a + 1) 1 μ G') :
    SampleGood a 1 μ (G ∩ G') := by
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  refine ⟨h.1.inter h'.1, ?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add h.2 h'.2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-a * likelihoodScale N) =
      Real.exp (-(a + 1) * likelihoodScale N) * Real.exp (likelihoodScale N) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have h₁ : 2 ≤ Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
  nlinarith [Real.exp_pos (-(a + 1) * likelihoodScale N)]

end ChaosF.Proofs
