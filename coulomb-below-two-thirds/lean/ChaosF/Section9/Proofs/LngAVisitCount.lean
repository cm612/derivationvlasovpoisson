module

public import ChaosF.Section3.Proofs.OneList
public import ChaosF.Section9.Proofs.WitnessCount
public import ChaosF.Level0.Proofs.DisjointWitness
public import Mathlib.Data.Fintype.CardEmbedding

/-! # Part F, Section 9: simultaneous counts for finite lists of single-mark events -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set Classical
open scoped ENNReal

lemma lngA_sub_entropy {N m : ℕ} (hN : 2 ≤ N) (Γ : Finset VisitTest)
    (hΓ : Γ.card + 1 ≤ (2 * N) ^ (40 * m + 62)) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter fun σ : ↥Γ.powerset => (σ.1.card : ℝ) ≤ s).card : ℝ) ≤
      Real.exp ((40 * (m : ℝ) + 63) * (s + 1) * logScale N) := by
  let d := ⌊s⌋₊
  let D : Finset ↥Γ.powerset := Finset.univ.filter fun σ : ↥Γ.powerset => (σ.1.card : ℝ) ≤ s
  let forget : ↥Γ.powerset ↪ Finset VisitTest := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : D.map forget ⊆ Γ.powerset.filter (fun σ => σ.card ≤ d) := by
    intro σ hσ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hσ
    exact Finset.mem_filter.mpr ⟨ρ.property, Nat.le_floor (Finset.mem_filter.mp hρ).2⟩
  have hsize : D.card ≤ (2 * (Γ.card + 1)) ^ d := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_map] at h
    exact h.trans (ol_card_sub Γ d)
  have hbase : 2 * (Γ.card + 1) ≤ (2 * N) ^ (40 * m + 63) := by
    calc
      _ ≤ 2 * (2 * N) ^ (40 * m + 62) := Nat.mul_le_mul_left 2 hΓ
      _ ≤ (2 * N) ^ (40 * m + 62) * (2 * N) := by
        rw [mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  have hpow : (D.card : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ ((40 * m + 63) * d) := by
    rw [pow_mul]
    exact_mod_cast hsize.trans (Nat.pow_le_pow_left hbase d)
  rw [ol_pow_exp N _ (by omega)] at hpow
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hd := Nat.floor_le hs
  have hL : 0 ≤ logScale N := (vc_L_ge_one hN).trans' zero_le_one
  push_cast
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) (by positivity)) hL

/-- The sum of singleton witness probabilities is the number of labels times the event mass. -/
lemma lngA_single_sum {N : ℕ} (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase) :
    ∑ e : Fin 1 ↪ Fin N, Measure.pi (fun _ : Fin N => ν)
        {Z | (fun j => Z (e j)) ∈ (fun z : Fin 1 → Phase => z 0) ⁻¹' toMeasurable ν S} =
      ENNReal.ofReal ((N : ℝ) * (ν S).toReal) := by
  have he (e : Fin 1 ↪ Fin N) : Measure.pi (fun _ : Fin N => ν)
        {Z | (fun j => Z (e j)) ∈ (fun z : Fin 1 → Phase => z 0) ⁻¹' toMeasurable ν S} = ν S := by
    change Measure.pi (fun _ : Fin N => ν) ((Function.eval (e 0)) ⁻¹' toMeasurable ν S) = ν S
    rw [(measurePreserving_eval (μ := fun _ : Fin N => ν) (e 0)).measure_preimage
      (measurableSet_toMeasurable ν S).nullMeasurableSet, measure_toMeasurable]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq_of_unique,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (measure_ne_top ν S)]

/-- Simultaneous concentration on all sublists of a polynomial-size singleton catalogue. -/
theorem lngA_single_count (a κ : ℝ) (ha : 0 < a) (hκ : 0 < κ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ν : Measure Phase, IsProbabilityMeasure ν →
      ∀ (Γ : Finset VisitTest), Γ.card + 1 ≤ (2 * N) ^ (40 * m + 62) →
      ∀ A : VisitTest → Set Phase, ∃ G : Set (Config N),
        SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
        ∀ Z ∈ G, ∀ σ ⊆ Γ,
          ((Finset.univ.filter fun i : Fin N => Z i ∈ ⋃ τ ∈ σ, A τ).card : ℝ) ≤
            C * (σ.card + likelihoodScale N / logScale N +
              (N : ℝ) ^ κ * ((N : ℝ) * (ν (⋃ τ ∈ σ, A τ)).toReal)) := by
  let m' := 2 * (40 * m + 62)
  obtain ⟨C, hC, N₀, hcount⟩ := witness_count_generic (α := Phase) 1 m'
    (40 * (m : ℝ) + 63) κ a (100315 * eta) (by positivity) hκ ha (by norm_num [eta])
    (fun N ν _ support V hV hdep b => disjoint_witness_tail_proof ν support V hV hdep b)
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN₀ hN ν hν Γ hΓ A
  let _ : IsProbabilityMeasure ν := hν
  let S (c : ↥Γ.powerset) : Set Phase := ⋃ τ ∈ c.1, A τ
  let v (c : ↥Γ.powerset) : ℝ := c.1.card
  let μ (c : ↥Γ.powerset) : ℝ := (N : ℝ) * (ν (S c)).toReal
  let W (c : ↥Γ.powerset) : Set (Fin 1 → Phase) :=
    (fun z => z 0) ⁻¹' toMeasurable ν (S c)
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
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg,
      (measurableSet_toMeasurable ν (S c)).preimage (measurable_pi_apply (0 : Fin 1))⟩
  obtain ⟨G, hG, hbound⟩ := hcount N hN₀ hN ν hν (↥Γ.powerset) v μ W hdata
    (fun s hs => lngA_sub_entropy hN Γ hΓ s hs) (fun c => (lngA_single_sum ν (S c)).le)
  refine ⟨G, ?_, ?_⟩
  · simpa only [SampleGood, likelihoodScale, one_mul] using hG
  intro Z hZG σ hσ
  let c : ↥Γ.powerset := ⟨σ, Finset.mem_powerset.mpr hσ⟩
  let labels := Finset.univ.filter fun i : Fin N => Z i ∈ S c
  let singleton (i : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let embed : Fin N ↪ (Fin 1 ↪ Fin N) := ⟨singleton, fun _ _ h => congrArg (fun e => e 0) h⟩
  let witnesses := labels.map embed
  have hW : ∀ e ∈ witnesses, (fun j => Z (e j)) ∈ W c := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    exact subset_toMeasurable ν (S c) (Finset.mem_filter.mp hi).2
  have hdis : ∀ e ∈ witnesses, ∀ e' ∈ witnesses, e ≠ e' → ∀ j j', e j ≠ e' j' := by
    intro e he e' he' hne j j'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp he'
    intro hij
    exact hne (congrArg embed (show i = i' from hij))
  have hb := hbound Z hZG c witnesses hW hdis
  simpa only [witnesses, Finset.card_map, labels, v, μ, S, c, likelihoodScale,
    logScale, RepulsiveChaos.logScale] using hb

end ChaosF.Proofs
