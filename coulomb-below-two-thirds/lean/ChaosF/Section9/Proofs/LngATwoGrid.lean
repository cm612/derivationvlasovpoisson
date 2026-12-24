module

public import ChaosF.Section9.Proofs.LngADiscretise
public import Mathlib.Data.Finset.Sum

/-! # A polynomial catalogue for two visits and their separation -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

noncomputable def lngA_two_grid (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) :=
  let Γ := (lngA_long_grid φ t₀ (sc xT N) N m).image ld_dbl
  Γ.disjSum (Γ.disjSum (vc_rgrid (vc_eps N m) 1 (vc_nn N m)))

lemma lngA_two_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_two_grid φ t₀ N m).card + 1 ≤ (2 * N) ^ (40 * (m+1) + 62) := by
  let Γ := (lngA_long_grid φ t₀ (sc xT N) N m).image ld_dbl
  let M := (2 * N) ^ (40 * m + 62)
  have hT : Γ.card + 1 ≤ M := (Nat.add_le_add_right Finset.card_image_le 1).trans
    (lngA_long_grid_card φ t₀ (sc xT N) N m hN)
  have hR : (vc_rgrid (vc_eps N m) 1 (vc_nn N m)).card ≤ M := by
    refine (vc_rgrid_card _ _ _).trans ?_
    have h := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at h
    have hb := Nat.pow_le_pow_right (by omega : 0 < 2 * vc_nn N m + 2) (by decide : 1 ≤ 10)
    rw [pow_one] at hb
    unfold M
    omega
  have hp : 3 ≤ (2 * N) ^ 40 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2 * N) (by decide : 1 ≤ 40)
    rw [pow_one] at h
    omega
  change (Γ.disjSum (Γ.disjSum (vc_rgrid (vc_eps N m) 1 (vc_nn N m)))).card + 1 ≤ _
  rw [Finset.card_disjSum, Finset.card_disjSum, show 40 * (m+1) + 62 = 40 * m + 62 + 40 by omega, pow_add]
  exact le_trans (by omega : _ ≤ M * 3) (Nat.mul_le_mul_left M hp)

lemma lngA_sep_mem {N : ℕ} (hN : 2 ≤ N) (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 1) :
    ld_D0 (vc_eps N m) D ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m) := by
  have he := vc_eps_pos hN m
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd := hD'.trans (one_le_pow₀ hNr (n := m+2))
  have hh := (Int.floor_le (D / vc_eps N m)).trans
    ((div_le_div_of_nonneg_right hd he.le).trans (Nat.le_ceil _))
  refine vc_rgrid_mem_int _ ?_
  rw [abs_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hD he.le))]
  have hle : ⌊D / vc_eps N m⌋ ≤ (⌈(N : ℝ) ^ (m+2) / vc_eps N m⌉₊ : ℤ) := by
    exact_mod_cast hh
  unfold vc_nn
  omega

def lngA_two_set (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ)
    (s : Finset (VisitTest ⊕ VisitTest ⊕ ℝ)) : Set Phase :=
  {z | ∃ D ∈ s.toRight.toRight, ∃ τ ∈ s.toLeft, ∃ τ' ∈ s.toRight.toLeft, τ.Hit₂ φ t₀ K D τ' z z}

lemma lngA_two_set_eq (φ : ℝ → ℝ → Phase → Phase) (t₀ K D : ℝ) (A B : Finset VisitTest) :
    lngA_two_set φ t₀ K (A.disjSum (B.disjSum {D})) =
      {z | ∃ τ ∈ A, ∃ τ' ∈ B, τ.Hit₂ φ t₀ K D τ' z z} := by simp [lngA_two_set]

end ChaosF.Proofs
