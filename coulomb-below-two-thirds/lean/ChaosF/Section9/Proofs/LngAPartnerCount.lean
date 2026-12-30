module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngACatalogue
public import ChaosF.Section9.Proofs.LngAPartnerMass
public import ChaosF.Section9.Proofs.LngAPartnerSelect
public import ChaosF.Section9.Proofs.LngAApart
public import ChaosF.Section9.Proofs.LngASecondary

/-! # Simultaneous partner counts in a polynomial catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_partner_count (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ,
      BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc xT N < pad → ∀ t₀ ∈ Icc 0 T,
      ∀ (α : Type) (Γ : Finset α), Γ.card + 1 ≤ (2 * N) ^ (40*m + 62) →
      ∀ (A : Finset α → Set Phase) (R : Finset α → Set (Phase × Phase)),
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
      (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → ∀ σ ⊆ Γ, MeasurableSet (R σ) →
      ∀ r : ℝ, 0 ≤ r → (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z,y) ∈ R σ} ≤ ENNReal.ofReal r) →
      ∀ L : Finset (Fin N × Fin N), Apart D L →
      (∀ e ∈ L, ¬ Sec D e.1 ∧ Z e.1 ∈ A σ ∧ (Z e.1,Z e.2) ∈ R σ) →
      let X := (σ.card : ℝ) + likelihoodScale N / logScale N
      let p := (N : ℝ)^2 * ((RepulsiveChaos.markLaw f t₀ (A σ)).toReal * r)
      (L.card : ℝ) ≤ C * (X + (N : ℝ)^κ * p) ∧
      ((∀ e ∈ L, Sec D e.2) → (L.card : ℝ) ≤ C * (X + (N : ℝ)^κ * (Cs * sc xrho N * p))) := by
  obtain ⟨Cs,hCs,Ns,hNs⟩ := lngA_partner_mass T pad Cf cf m₀
  obtain ⟨C₁,hC₁,N₁,hN₁⟩ := lngA_catalogue (a+1) κ (by linarith) hk m 2
  obtain ⟨C₂,hC₂,N₂,hN₂⟩ := lngA_catalogue (a+1+1) κ (by linarith) hk m 3
  obtain ⟨C₃,hC₃,N₃,hN₃⟩ := lngA_catalogue (a+1+1) κ (by linarith) hk m 4
  let C := max C₁ (C₂ + C₃)
  refine ⟨C,hC₁.trans_le (le_max_left _ _),max 1 Cs,le_max_left _ _,Ns+N₁+N₂+N₃,?_⟩
  intro f hf φ hφ N hn hN hpad t₀ ht α Γ hΓ A R
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)
  let B := lngA_B m₀ N
  let M := lngA_M φ N t₀
  let W₁ (σ : Finset α) : Set (Fin 2 → Phase) := {y | y 0 ∈ A σ ∧ (y 0,y 1) ∈ R σ}
  let W₂ (σ : Finset α) : Set (Fin 3 → Phase) :=
    {y | y 0 ∈ A σ ∧ (y 0,y 1) ∈ R σ ∧ (y 1,y 2) ∈ M}
  let W₃ (σ : Finset α) : Set (Fin 4 → Phase) :=
    {y | y 0 ∈ A σ ∧ (y 0,y 1) ∈ R σ ∧ (y 1,y 2) ∈ B ∧ (y 2,y 3) ∈ M}
  obtain ⟨G₁,hG₁,hF₁⟩ := hN₁ N (by omega) hN ν hν α Γ hΓ W₁
  obtain ⟨G₂,hG₂,hF₂⟩ := hN₂ N (by omega) hN ν hν α Γ hΓ W₂
  obtain ⟨G₃,hG₃,hF₃⟩ := hN₃ N (by omega) hN ν hν α Γ hΓ W₃
  refine ⟨G₁ ∩ (G₂ ∩ G₃), ?_, ?_⟩
  · rw [hprod N]
    exact lngA_inter hN hG₁ (lngA_inter hN hG₂ hG₃)
  intro Z hZ D hDφ hDt hDz hsize σ hσ hR r hr hrR L hL hrel
  let X := (σ.card : ℝ) + likelihoodScale N / logScale N
  have hX : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (div_nonneg
    (by unfold likelihoodScale; positivity) (zero_le_one.trans (vc_L_ge_one hN)))
  let p := (N : ℝ)^2 * ((ν (A σ)).toReal * r)
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨hp₁,hp₂,hp₃⟩ := hNs f hf φ hφ N (by omega) hN hpad t₀ ht (A σ) (R σ) hR r hr hrR
  constructor
  · obtain ⟨F,hcard,hmem,hdis⟩ := lngA_apart hL
    have hF (e) (he : e ∈ F) : (fun j => Z (e j)) ∈ W₁ σ := (hrel _ (hmem e he)).2
    rw [← hcard]
    refine (hF₁ Z hZ.1 σ hσ F hF hdis).trans ?_
    exact mul_le_mul (show C₁ ≤ C from le_max_left _ _)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₁ (by positivity)))
      (add_nonneg hX (by positivity)) (hC₁.trans_le (le_max_left _ _)).le
  intro hsec
  obtain ⟨F,G,hcard,hmem,hmem',hdis,hdis'⟩ :=
    lngA_partner_select hL (fun e he => (hrel e he).1) hsec
  let Y := X + (N : ℝ)^κ * (max 1 Cs * sc xrho N * p)
  have hρ : 0 ≤ sc xrho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hscale (q : ℝ) (hq : q ≤ Cs * sc xrho N * p) : X + (N : ℝ)^κ * q ≤ Y := by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ) (by positivity)
  have hM' (i j) (h : Meets D (100 * sc (xT + xD) N) (10 * sc xs N) i j) :
      (Z i, Z j) ∈ M := by
    unfold Meets Block.bar at h
    rw [hDφ, hDt, hDz] at h
    exact h
  have hF (e) (he : e ∈ F) : (fun j => Z (e j)) ∈ W₂ σ := by
    obtain ⟨hi,hm⟩ := hmem _ he
    exact ⟨(hrel _ hi).2.1,(hrel _ hi).2.2,hM' _ _ hm⟩
  have hG (e) (he : e ∈ G) : (fun j => Z (e j)) ∈ W₃ σ := by
    obtain ⟨hi,hg,hm⟩ := hmem' _ he
    have hb := lngA_group_box D (e 1) (e 2) (hsize _ (hL.1 _ hi).2.1) hg
    rw [hDz] at hb
    exact ⟨(hrel _ hi).2.1,(hrel _ hi).2.2,hb,hM' _ _ hm⟩
  have hbound : (L.card : ℝ) ≤ C₂ * Y + C₃ * Y := by
    refine (show (L.card : ℝ) ≤ F.card + (G.card : ℝ) by exact_mod_cast hcard).trans
      (add_le_add ?_ ?_)
    · exact (hF₂ Z hZ.2.1 σ hσ F hF hdis).trans (mul_le_mul_of_nonneg_left (hscale _ hp₂) hC₂.le)
    · exact (hF₃ Z hZ.2.2 σ hσ G hG hdis').trans (mul_le_mul_of_nonneg_left (hscale _ hp₃) hC₃.le)
  rw [← add_mul] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)

end ChaosF.Proofs
