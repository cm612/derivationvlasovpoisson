module

public import Mathlib.Data.Fintype.CardEmbedding
public import ChaosF.Section9.Proofs.LngABatchCount
public import ChaosF.Section3.Proofs.GroupOmit

/-! # A common exceptional set for tuples of fixed arity -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_btuple {ι : Type} [Fintype ι] {N w d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2*N)^d) (hd : 1 ≤ d) (hdN : (d:ℝ) ≤ logScale N)
    (hw : 0 < w) (ν : Measure Phase) [IsProbabilityMeasure ν] (A : ι → Set (Fin w → Phase)) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ w * ((2*a+2)*likelihoodScale N) ∧
      ∀ σ, ∀ S : Finset (Fin w ↪ Fin N), (∀ e ∈ S, (fun j => Z (e j)) ∈ A σ) →
      (∀ e ∈ S, ∀ j, e j ∉ O) → (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ∀ j j', e j ≠ e' j') →
      (S.card : ℝ) ≤ 8*logScale N^4*(1+(N:ℝ)^w *
        (Measure.pi (fun _ : Fin w => ν) (A σ)).toReal) + 1 := by
  let M := Fintype.card (Fin w ↪ Fin N)
  let e : (Fin w ↪ Fin N) ≃ Fin M := Fintype.equivFin _
  let X (i : Fin M) := Finset.univ.image (e.symm i)
  let μ := Measure.pi fun _ : Fin w => ν
  let W (σ : ι) (i : Fin M) := {Z : Config N | (fun j => Z (e.symm i j)) ∈ toMeasurable μ (A σ)}
  let q (σ : ι) := (μ (A σ)).toReal
  have hx (i) : (X i).card ≤ w := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := (e.symm i : Fin w → Fin N)))
  have hne (i) : (X i).Nonempty := ⟨e.symm i ⟨0,hw⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hm (σ i) : MeasurableSet (W σ i) :=
    (measurableSet_toMeasurable μ (A σ)).preimage
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (e.symm i j))
  have hdep (σ i) (Z Z' : Config N) (h : ∀ k ∈ X i, Z k = Z' k) : Z ∈ W σ i ↔ Z' ∈ W σ i := by
    have he : (fun j => Z (e.symm i j)) = (fun j => Z' (e.symm i j)) :=
      funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp only [W,mem_setOf_eq,he]
  have hmass (σ i) : Measure.pi (fun _ : Fin N => ν) (W σ i) ≤ ENNReal.ofReal (q σ) := by
    rw [show ENNReal.ofReal (q σ) = μ (A σ) from ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ((go_marginal ν (e.symm i) (e.symm i).injective _
      (measurableSet_toMeasurable μ (A σ))).trans (measure_toMeasurable _)).le
  obtain ⟨G,hG,hgood⟩ := lngA_bcount a ha hN hcard hd hdN ν X hx hne W hm hdep q
    (fun _ => ENNReal.toReal_nonneg) hmass
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcut⟩ := hgood Z hZ
  refine ⟨O,hO,?_⟩
  intro σ S hS hO' hdis
  have hh : ∀ i ∈ S.image e, Z ∈ W σ i := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    simp only [W,mem_setOf_eq,Equiv.symm_apply_apply]
    exact subset_toMeasurable _ _ (hS t ht)
  have hout : ∀ i ∈ S.image e, Disjoint (X i) O := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    simp only [X,Equiv.symm_apply_apply]
    apply Finset.disjoint_left.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
    exact hO' t ht k
  have hd' : ∀ i ∈ S.image e, ∀ j ∈ S.image e, i ≠ j → Disjoint (X i) (X j) := by
    intro i hi j hj hij
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    simp only [X,Equiv.symm_apply_apply]
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨l',_,hl'⟩ := Finset.mem_image.mp hk'
    exact hdis t ht s hs (fun h => hij (congrArg e h)) l l' hl'.symm
  have h := hcut σ _ hh hout hd'
  rw [Finset.card_image_of_injective _ e.injective] at h
  have hM : M ≤ N^w := by
    unfold M
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact Nat.descFactorial_le_pow _ _
  have hM' : (M : ℝ) ≤ (N : ℝ)^w := by exact_mod_cast hM
  refine h.trans ?_
  unfold q μ
  gcongr

end ChaosF.Proofs
