module

public import ChaosF.Section9.Proofs.LngABatchSum
public import ChaosF.Section9.Proofs.LngABatchProb
public import ChaosF.Section9.Proofs.LngCBatchDet
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Omitting labels to bound disjoint tuple counts on a polynomial grid -/

@[expose] public section

namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_bcount {ι : Type} [Fintype ι] {N M w d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2*N)^d) (hd : 1 ≤ d) (hdN : (d:ℝ) ≤ logScale N)
    (ν : Measure Phase) [IsProbabilityMeasure ν]
    (X : Fin M → Finset (Fin N)) (hx : ∀ i, (X i).card ≤ w) (hne : ∀ i, (X i).Nonempty)
    (W : ι → Fin M → Set (Config N)) (hm : ∀ σ i, MeasurableSet (W σ i))
    (hdep : ∀ σ i (Z Z' : Config N), (∀ k ∈ X i, Z k = Z' k) → (Z ∈ W σ i ↔ Z' ∈ W σ i))
    (q : ι → ℝ) (hq : ∀ σ, 0 ≤ q σ)
    (hmass : ∀ σ i, Measure.pi (fun _ : Fin N => ν) (W σ i) ≤ ENNReal.ofReal (q σ)) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ w * ((2*a+2)*likelihoodScale N) ∧
      ∀ σ, ∀ S : Finset (Fin M), (∀ i ∈ S, Z ∈ W σ i) → (∀ i ∈ S, Disjoint (X i) O) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (X i) (X j)) →
      (S.card : ℝ) ≤ 8*logScale N^4*(1+(M:ℝ)*q σ) + 1 := by
  let b := fun σ => ⌈8*logScale N^4*(1+(M:ℝ)*q σ)⌉₊
  have hL := vc_L_ge_one hN
  have hL4 : 1 ≤ logScale N^4 := one_le_pow₀ hL
  have hNn : 0 ≤ (M:ℝ) := by positivity
  have hqN (σ : ι) : 0 ≤ (M:ℝ)*q σ := mul_nonneg hNn (hq σ)
  have hpos (σ : ι) : 0 < 8*logScale N^4*(1+(M:ℝ)*q σ) := by
    exact mul_pos (by positivity) (by linarith [hqN σ])
  have hbge (σ : ι) : 8*logScale N^4 ≤ (b σ:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    exact le_mul_of_one_le_right (by positivity) (by linarith [hqN σ])
  have hbq (σ : ι) : Real.exp 2*((M:ℝ)*q σ) ≤ (b σ:ℝ) := by
    calc
      _ ≤ 8*((M:ℝ)*q σ) := mul_le_mul_of_nonneg_right vc_exp2_le (hqN σ)
      _ ≤ 8*logScale N^4*(1+(M:ℝ)*q σ) := by
        have := mul_le_mul_of_nonneg_right hL4 (show 0 ≤ 1+(M:ℝ)*q σ by linarith [hqN σ])
        nlinarith [hqN σ]
      _ ≤ _ := Nat.le_ceil _
  have hsum := vc_sum_bound N d hN b hbge hcard hd hdN
  have hb1 (σ) : 1 ≤ b σ := Nat.ceil_pos.mpr (hpos σ)
  obtain ⟨G,hGm,hGbd,hGvis⟩ := lngA_bsum ν X W q b ((2*a+2)*likelihoodScale N) hq
    (lngA_bev_prob ν X W hm hdep q hq hmass b) hb1 hbq hsum
  have hp : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by unfold eta; norm_num)
  refine ⟨G,⟨hGm,?_⟩,?_⟩
  · rw [one_mul]
    exact hGbd.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))
  intro Z hZ
  obtain ⟨O,hO,hcut⟩ := lngC_batch_det X hx hne W b hb1 _ Z (hGvis Z hZ)
  refine ⟨O,hO,?_⟩
  intro σ S hS hX hdis
  exact (Nat.cast_le.mpr (hcut σ S hS hX hdis).le).trans
    (Nat.ceil_lt_add_one (hpos σ).le).le

end ChaosF.Proofs
