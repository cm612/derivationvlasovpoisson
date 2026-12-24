module

public import ChaosF.Section9.Proofs.LngBBall

/-! # Part F, Section 9: short-interval occupation candidates (L10100–10140) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Pm LaunchTests xT xD)
open Set Classical

/-- A bound on the velocity along the interval gives a bound on displacement from its left endpoint. -/
lemma lngB_occ_pos {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : S9.Physical D T pad f) {a b V R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    (j : Fin N) (hV : ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ V) (hVR : V * (b - a) ≤ R / 2) :
    ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ R / 2 := by
  have hsub : Icc a b ⊆ Icc 0 D.tf := Icc_subset_Icc ha hb
  have hder (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun v => (D.γ v j).1) (D.γ s j).2 (Icc a b) s :=
    (hD.system.position j (Finset.mem_univ _) s (hsub hs)).mono hsub
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV a ha')
  intro t ht
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hV (convex_Icc a b) ha' ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hV0).trans hVR)

lemma lngB_occ_pos_slow {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : S9.Physical D T pad f) {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    (j : Fin N) (hV : ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ 2 * logScale N ^ 2)
    (hR : 100 * logScale N ^ 2 * (b - a) ≤ R) :
    ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ R / 2 := by
  refine lngB_occ_pos D hD ha hab hb j hV ?_
  have h0 := mul_nonneg (sq_nonneg (logScale N)) (sub_nonneg.mpr hab)
  linarith

theorem lngB_occ_close {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hp : 0 < P.C)
    (hL : LaunchTests P D) {a b : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (hab : a ≤ b)
    (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ‖(D.γ a j).1 - (D.bar a j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (i : Fin N)
    (hpos : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ sc (xT + xD) N / 2)
    (hi : ∀ t ∈ Icc a b, ‖(D.γ t i).1 - (D.γ a i).1‖ ≤ sc (xT + xD) N / 2) :
    let R := sc (xT + xD) N
    ((S.filter fun j => ∃ t ∈ Icc a b, D.r t i j ≤ R).card : ℝ) ≤
      8 * (10000 * P.Lc N * N) * R ^ 3 := by
  intro R
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hR2 : R ≤ 2 * R := by linarith
  have hball := lngB_ball hN D P hp hL ha S hs hd (D.γ a i).1 hR2
  refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hball.trans_eq ?_)
  · intro j hj
    obtain ⟨hjS, t, ht, hclose⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (D.γ a j).1 (D.γ t j).1 (D.γ a i).1
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (D.γ t j).1 (D.γ t i).1 (D.γ a i).1
    rw [norm_sub_rev (D.γ a j).1 (D.γ t j).1] at h₁
    rw [norm_sub_rev (D.γ t j).1 (D.γ t i).1] at h₂
    change ‖(D.γ t i).1 - (D.γ t j).1‖ ≤ R at hclose
    have hpj : ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ R / 2 := hpos j hjS t ht
    have hpi : ‖(D.γ t i).1 - (D.γ a i).1‖ ≤ R / 2 := hi t ht
    linarith
  · ring

#print axioms lngB_occ_pos
#print axioms lngB_occ_pos_slow
#print axioms lngB_occ_close

end ChaosF.Proofs
