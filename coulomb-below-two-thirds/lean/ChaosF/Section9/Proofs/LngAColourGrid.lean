module

public import ChaosF.Section9.Proofs.LngABatchTuple
public import ChaosF.Section9.Proofs.LngAClassify
public import ChaosF.Section9.Proofs.LngASecondaryMass
public import ChaosF.Section9.Proofs.LngAGroupBox
public import ChaosF.Section9.Proofs.LngATuple

/-! # Group counts from two- and three-label witnesses (L10376–10412) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9

lemma lngA_colour_grid {ι : Type} [Fintype ι] {N d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2*N)^d) (hd : 1 ≤ d) (hdN : (d:ℝ) ≤ logScale N)
    (m₀ : ℕ) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (S : ι → Set Phase) (M : Set (Phase × Phase)) (hsymm : ∀ x y, (x,y) ∈ M → (y,x) ∈ M)
    (B : ι → ℝ) (hB : ∀ σ, 0 ≤ B σ)
    (hμ : ∀ σ, (N : ℝ)^2 * (Measure.pi (fun _ : Fin 2 => ν)
          {y | y 0 ∈ S σ ∧ (y 0, y 1) ∈ M}).toReal ≤ B σ ∧
        (N : ℝ)^3 * (Measure.pi (fun _ : Fin 3 => ν)
          {y | y 0 ∈ S σ ∧ (y 0, y 1) ∈ lngA_B m₀ N ∧ (y 1, y 2) ∈ M}).toReal ≤ B σ) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (10*a+20)*likelihoodScale N ∧
        ∀ D : Block N, D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
          (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
          ∀ Q : Fin N → Prop, (∀ i, Q i → ∃ j ∈ grp D i, ∃ k ∈ grp D i, j ≠ k ∧ (Z j,Z k) ∈ M) →
          ∀ σ, ((live D.O fun i => Q i ∧ Z i ∈ S σ).card : ℝ) ≤
            18 * m₀ * logScale N^4 * (1+B σ) := by
  let A₂ (σ : ι) : Set (Fin 2 → Phase) := {y | y 0 ∈ S σ ∧ (y 0,y 1) ∈ M}
  let A₃ (σ : ι) : Set (Fin 3 → Phase) :=
    {y | y 0 ∈ S σ ∧ (y 0,y 1) ∈ lngA_B m₀ N ∧ (y 1,y 2) ∈ M}
  obtain ⟨G₂,hG₂,h₂⟩ := lngA_btuple (a+1) (by linarith) hN hcard hd hdN (by decide) ν A₂
  obtain ⟨G₃,hG₃,h₃⟩ := lngA_btuple (a+1) (by linarith) hN hcard hd hdN (by decide) ν A₃
  refine ⟨G₂ ∩ G₃,lngA_inter hN hG₂ hG₃,?_⟩
  intro Z hZ
  obtain ⟨O₂,hO₂,hc₂⟩ := h₂ Z hZ.1
  obtain ⟨O₃,hO₃,hc₃⟩ := h₃ Z hZ.2
  refine ⟨O₂ ∪ O₃,?_,?_⟩
  · have hc : ((O₂ ∪ O₃).card : ℝ) ≤ O₂.card + (O₃.card : ℝ) := by
      exact_mod_cast Finset.card_union_le O₂ O₃
    norm_num at hO₂ hO₃
    linarith
  intro D hDz hO hclose hsize Q hQ σ
  let A := live D.O fun i => Q i ∧ Z i ∈ S σ
  have hm {i} (hi : i ∈ A) : i ∉ D.O ∧ Q i ∧ Z i ∈ S σ := by
    simpa only [A, live, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hout {i j} (hi : i ∈ A) (hj : j ∈ grp D i) : j ∉ D.O :=
    fun h => (hm hi).1 (hclose j h (lngA_mem_grp_symm D hj))
  let c := 9 * logScale N ^ 4 * (1 + B σ)
  have hl : 1 ≤ logScale N ^ 4 := one_le_pow₀ (vc_L_ge_one hN)
  have hpay (x : ℝ) (hx : x ≤ B σ) : 8*logScale N^4*(1+x)+1 ≤ c := by
    unfold c
    have h0 := hB σ
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ logScale N ^ 4)]
  let E₂ (e : Fin 2 ↪ Fin N) := (fun j => Z (e j)) ∈ A₂ σ ∧ ∀ j, e j ∉ O₂
  let E₃ (e : Fin 3 ↪ Fin N) := (fun j => Z (e j)) ∈ A₃ σ ∧ ∀ j, e j ∉ O₃
  have heq : 18 * m₀ * logScale N^4 * (1+B σ) = (c+c)*m₀ := by unfold c; ring
  rw [heq]
  refine lngA_colour D m₀ A (fun i hi => hsize i (hm hi).1) (fun i j => (Z i,Z j) ∈ M)
    (fun _ _ => hsymm _ _) (fun i hi => hQ i (hm hi).2.1) E₂ E₃ c c ?_ ?_ ?_ ?_
  · intro F hF hdis
    exact (hc₂ σ F (fun e he => (hF e he).1) (fun e he => (hF e he).2) hdis).trans
      (hpay _ (hμ σ).1)
  · intro F hF hdis
    exact (hc₃ σ F (fun e he => (hF e he).1) (fun e he => (hF e he).2) hdis).trans
      (hpay _ (hμ σ).2)
  · intro e hi hj hM
    exact ⟨⟨(hm hi).2.2,hM⟩,fun j h => hout hi (hj j) (hO (Finset.mem_union_left _ h))⟩
  · intro e hi hj hM
    have hbox := lngA_group_box D (e 0) (e 1) (hsize _ (hm hi).1) (hj 1)
    rw [hDz] at hbox
    exact ⟨⟨(hm hi).2.2,hbox,hM⟩,fun j h => hout hi (hj j) (hO (Finset.mem_union_right _ h))⟩

end ChaosF.Proofs
