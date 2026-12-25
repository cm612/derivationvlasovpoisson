module

public import ChaosF.Section7.RestartDefs

/-! # Decomposing the two near-price rows -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Classical

theorem pth_prop_bn_symm {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (S₀ : Finset (Fin N)) (i j : Fin N) :
    bn F L b X S₀ i j = bn F L b X S₀ j i := by
  have hpr : L.I.pr F.E b (X i) (X j) = L.I.pr F.E b (X j) (X i) := by
    simp [Step.pr, norm_sub_rev]
  have hpb : L.I.pb F.E b (X i) (X j) = L.I.pb F.E b (X j) (X i) := by
    unfold Step.pb Step.pu
    rw [hpr, norm_sub_rev]
  have hne : S7.Ne F L b X S₀ i j ↔ S7.Ne F L b X S₀ j i := by
    unfold S7.Ne
    unfold Step.near
    rw [hpr]
    constructor
    · rintro ⟨hi, hj, hij, hnear⟩
      exact ⟨hj, hi, hij.symm, hnear⟩
    · rintro ⟨hj, hi, hji, hnear⟩
      exact ⟨hi, hj, hji.symm, hnear⟩
  simp only [bn, hne, hpb]

theorem pth_prop_near {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (S₀ : Finset (Fin N)) (i j k : Fin N)
    (hi : i ∈ S₀) (hj : j ∈ S₀) (hk : k ∈ S₀)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let B := bn F L b X S₀
    (∑ l ∈ S₀.erase i, B i l) + (∑ l ∈ S₀.erase k, B k l) =
      (∑ l ∈ ((S₀.erase i).erase j).erase k, (B i l + B k l)) + B i j + 2 * B i k + B j k := by
  intro B
  let R := ((S₀.erase i).erase j).erase k
  have hj' : j ∈ S₀.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hk' : k ∈ (S₀.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
  have hi' : i ∈ S₀.erase k := Finset.mem_erase.mpr ⟨hik, hi⟩
  have hj'' : j ∈ (S₀.erase k).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hjk, hj⟩⟩
  have hR : ((S₀.erase k).erase i).erase j = R := by
    ext l
    simp only [R, Finset.mem_erase]
    tauto
  have hrowi : (∑ l ∈ S₀.erase i, B i l) = (∑ l ∈ R, B i l) + B i j + B i k := by
    have h₁ := Finset.sum_erase_add (S₀.erase i) (B i) hj'
    have h₂ := Finset.sum_erase_add ((S₀.erase i).erase j) (B i) hk'
    change (∑ l ∈ R, B i l) + B i k = _ at h₂
    linarith
  have hrowk : (∑ l ∈ S₀.erase k, B k l) = (∑ l ∈ R, B k l) + B i k + B j k := by
    have h₁ := Finset.sum_erase_add (S₀.erase k) (B k) hi'
    have h₂ := Finset.sum_erase_add ((S₀.erase k).erase i) (B k) hj''
    rw [hR] at h₂
    have hki : B k i = B i k := pth_prop_bn_symm F L b X S₀ k i
    have hkj : B k j = B j k := pth_prop_bn_symm F L b X S₀ k j
    linarith
  change _ = (∑ l ∈ R, (B i l + B k l)) + B i j + 2 * B i k + B j k
  rw [hrowi, hrowk, Finset.sum_add_distrib]
  ring

end ChaosF.Proofs
