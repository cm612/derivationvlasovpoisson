module

public import ChaosF.Section9.Proofs.LngAPartnerGrid

/-! # Common catalogue for sources and prescribed centres -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

noncomputable def lngA_source_grid {α : Type} (G : Finset α)
    (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) :=
  let R := vc_rgrid (vc_eps N m) 1 (vc_nn N m)
  G.disjSum ((lngA_long_grid φ t₀ (sc xT N) N m).disjSum (R.disjSum (R.disjSum R)))

lemma lngA_source_card {α : Type} (G : Finset α) (φ : ℝ → ℝ → Phase → Phase)
    (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) (hg : G.card ≤ (2 * N) ^ (40*m+62)) :
    (lngA_source_grid G φ t₀ N m).card + 1 ≤ (2*N)^(40*(m+1)+62) := by
  let M := (2*N)^(40*m+62)
  have ht := lngA_long_grid_card φ t₀ (sc xT N) N m hN
  have hR : (vc_rgrid (vc_eps N m) 1 (vc_nn N m)).card ≤ M := by
    refine (vc_rgrid_card _ _ _).trans ?_
    have h := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at h
    have hb := Nat.pow_le_pow_right (by omega : 0 < 2 * vc_nn N m + 2) (by decide : 1 ≤ 10)
    rw [pow_one] at hb
    unfold M
    omega
  have hp : 5 ≤ (2 * N) ^ 40 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2 * N) (by decide : 2 ≤ 40)
    have h' := Nat.pow_le_pow_left (by omega : 4 ≤ 2*N) 2
    exact le_trans (by decide : 5 ≤ 4^2) (h'.trans h)
  simp only [lngA_source_grid, Finset.card_disjSum]
  rw [show 40 * (m+1) + 62 = 40 * m + 62 + 40 by omega, pow_add]
  exact le_trans (by unfold M at *; omega : _ ≤ M * 5) (Nat.mul_le_mul_left M hp)

noncomputable def lngA_scode {α : Type} (A : Finset α) (L : Finset VisitTest) (y d V : ℝ) :=
  A.disjSum (L.disjSum (({y} : Finset ℝ).disjSum (({d} : Finset ℝ).disjSum {V})))

lemma lngA_scode_sub {α : Type} {G A : Finset α} {φ : ℝ → ℝ → Phase → Phase}
    {t₀ y d V : ℝ} {N m : ℕ} {L : Finset VisitTest} (hA : A ⊆ G)
    (hL : L ⊆ lngA_long_grid φ t₀ (sc xT N) N m)
    (hy : y ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m))
    (hd : d ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m))
    (hv : V ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m)) :
    lngA_scode A L y d V ⊆ lngA_source_grid G φ t₀ N m :=
  Finset.disjSum_mono hA (Finset.disjSum_mono hL
    (Finset.disjSum_mono (Finset.singleton_subset_iff.mpr hy)
      (Finset.disjSum_mono (Finset.singleton_subset_iff.mpr hd) (Finset.singleton_subset_iff.mpr hv))))

end ChaosF.Proofs
