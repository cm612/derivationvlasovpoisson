module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngASingle
public import ChaosF.Section9.Proofs.LngASecondary

/-! # Counts for a marked member and a secondary marked member -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_joint (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ,
      BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc xT N < pad → ∀ t₀ ∈ Icc 0 T,
      ∀ (α : Type) (Γ : Finset α), Γ.card + 1 ≤ (2 * N) ^ (40*m + 62) →
      ∀ A : Finset α → Set Phase, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
      (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → ∀ σ ⊆ Γ,
      let L := (σ.card : ℝ) + likelihoodScale N / logScale N
      let p := (RepulsiveChaos.markLaw f t₀ (A σ)).toReal
      ((live D.O fun i => Z i ∈ A σ).card : ℝ) ≤ C * (L + (N : ℝ)^κ * (N * p)) ∧
      ((live D.O fun i => Sec D i ∧ Z i ∈ A σ).card : ℝ) ≤
        C * (L + (N : ℝ)^κ * (Cs * sc xrho N * (N * p))) := by
  obtain ⟨Cs,hCs,Ns,hNs⟩ := lngA_secondary_mass T pad Cf cf m₀
  obtain ⟨C₁,hC₁,N₁,hN₁⟩ := lngA_single_catalogue (a+1) κ (by linarith) hk m
  obtain ⟨C₂,hC₂,N₂,hN₂⟩ := lngA_catalogue (a+1+1) κ (by linarith) hk m 2
  obtain ⟨C₃,hC₃,N₃,hN₃⟩ := lngA_catalogue (a+1+1) κ (by linarith) hk m 3
  let C := max C₁ ((C₂ + C₃) * m₀)
  refine ⟨C,hC₁.trans_le (le_max_left _ _),max 1 Cs,le_max_left _ _,Ns+N₁+N₂+N₃,?_⟩
  intro f hf φ hφ N hn hN hpad t₀ ht α Γ hΓ A
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)
  let B := lngA_B m₀ N
  let M := lngA_M φ N t₀
  let W₂ (σ : Finset α) : Set (Fin 2 → Phase) := {y | y 0 ∈ A σ ∧ (y 0, y 1) ∈ M}
  let W₃ (σ : Finset α) : Set (Fin 3 → Phase) :=
    {y | y 0 ∈ A σ ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M}
  obtain ⟨G₁,hG₁,hF₁⟩ := hN₁ N (by omega) hN ν hν α Γ hΓ A
  obtain ⟨G₂,hG₂,hF₂⟩ := hN₂ N (by omega) hN ν hν α Γ hΓ W₂
  obtain ⟨G₃,hG₃,hF₃⟩ := hN₃ N (by omega) hN ν hν α Γ hΓ W₃
  refine ⟨G₁ ∩ (G₂ ∩ G₃), ?_, ?_⟩
  · rw [hprod N]
    exact lngA_inter hN hG₁ (lngA_inter hN hG₂ hG₃)
  intro Z hZ D hDφ hDt hDz hsize σ hσ
  let X := (σ.card : ℝ) + likelihoodScale N / logScale N
  have hX : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (div_nonneg
    (by unfold likelihoodScale; positivity) (zero_le_one.trans (vc_L_ge_one hN)))
  let p := (ν (A σ)).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  constructor
  · have hsub : live D.O (fun i => Z i ∈ A σ) ⊆ Finset.univ.filter (fun i => Z i ∈ A σ) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.2⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((hF₁ Z hZ.1 σ hσ).trans ?_)
    exact mul_le_mul_of_nonneg_right (show C₁ ≤ C from le_max_left _ _)
      (by positivity : 0 ≤ X + (N : ℝ) ^ κ * (N * p))
  obtain ⟨hp₂,hp₃⟩ := hNs f hf φ hφ N (by omega) hN hpad t₀ ht (A σ)
  let L := live D.O (fun i => Sec D i ∧ Z i ∈ A σ)
  let Y := X + (N : ℝ)^κ * (max 1 Cs * sc xrho N * (N * p))
  have hρ : 0 ≤ sc xrho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hscale (q : ℝ) (hq : q ≤ Cs * sc xrho N * (N * p)) : X + (N : ℝ)^κ * q ≤ Y := by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ) (by positivity)
  have hmem (i) (hi : i ∈ L) : i ∉ D.O ∧ Sec D i ∧ Z i ∈ A σ := by
    simpa only [L, live, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hs (i) (hi : i ∈ L) := hsize i (hmem i hi).1
  have hsec (i) (hi : i ∈ L) := (hmem i hi).2.1
  have hM' (i j) (h : Meets D (100 * sc (xT + xD) N) (10 * sc xs N) i j) :
      (Z i, Z j) ∈ M := by
    unfold Meets Block.bar at h
    rw [hDφ, hDt, hDz] at h
    exact h
  have hbound : (L.card : ℝ) ≤ (C₂ * Y + C₃ * Y) * m₀ := by
    refine lngA_two_classes D m₀ L hs hsec
      (fun e => (fun j => Z (e j)) ∈ W₂ σ) (fun e => (fun j => Z (e j)) ∈ W₃ σ)
      _ _ ?_ ?_ ?_ ?_
    · intro F hF hdis
      exact (hF₂ Z hZ.2.1 σ hσ F hF hdis).trans (mul_le_mul_of_nonneg_left (hscale _ hp₂) hC₂.le)
    · intro F hF hdis
      exact (hF₃ Z hZ.2.2 σ hσ F hF hdis).trans (mul_le_mul_of_nonneg_left (hscale _ hp₃) hC₃.le)
    · intro e hi hm
      exact ⟨(hmem _ hi).2.2, hM' _ _ hm⟩
    intro e hi hg hm
    have hb := lngA_group_box D _ _ (hs _ hi) hg
    rw [hDz] at hb
    exact ⟨(hmem _ hi).2.2, hb, hM' _ _ hm⟩
  rw [← add_mul, mul_right_comm] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)

end ChaosF.Proofs
