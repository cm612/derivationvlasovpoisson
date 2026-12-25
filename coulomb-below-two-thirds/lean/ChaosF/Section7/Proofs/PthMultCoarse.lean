module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.ArrOmitWindow

/-! # Counting coarse hits on a moving reference tube -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

def pth_mult_hits {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (S : Finset (Fin N)) (w : Phase) (r u : ℝ) (i : Fin N) : Prop :=
  Hits F L b X w r u F.α F.θ i ∧
    ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N

theorem pth_mult_coarse {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (h : Tubes F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (ho : F.α ≤ F.θ)
    (hlen : F.θ - F.α ≤ scTau N) (hτ : 0 < scTau N)
    (w : Phase) (r u : ℝ) (hr : scRf N ≤ r) (hr' : r ≤ scTau N) (hu : r / scTau N ≤ u)
    (hs : N * scTau N * r ^ 2 * ff N * min 1 (u ^ 4) ≤ 1) :
    ((S.filter (pth_mult_hits F L b X S w r u)).card : ℝ) ≤ 4 * (1 + ‖w.2‖) * Λ := by
  obtain ⟨J, hJ, hw, hcover⟩ := arr_omit_window F.α F.θ (scTau N) ‖w.2‖ ho hτ hlen (norm_nonneg _)
  let A := fun p : ℝ × ℝ => S.filter fun i =>
    Hits F L b X w r u p.1 p.2 i ∧
      ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N
  have hsub : S.filter (pth_mult_hits F L b X S w r u) ⊆ J.biUnion A := by
    intro i hi
    obtain ⟨hiS, hhit, hnear⟩ := Finset.mem_filter.mp hi
    obtain ⟨t, ht, hpos, hvel⟩ := hhit
    obtain ⟨p, hp, ht'⟩ := hcover t ht
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hiS, ⟨t, ht', hpos, hvel⟩, hnear⟩⟩
  have hcard (p : ℝ × ℝ) (hp : p ∈ J) : ((A p).card : ℝ) ≤ 2 * Λ := by
    obtain ⟨ha, hab, hb, hlen'⟩ := hw p hp
    exact (h.coarse w r u p.1 p.2 ha hab hb hlen' hr hr' hu).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hs) hΛ).trans_eq (show Λ * (1 + 1) = 2 * Λ by ring))
  calc
    _ ≤ ((J.biUnion A).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ p ∈ J, ((A p).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := J) (t := A))
    _ ≤ ∑ _p ∈ J, 2 * Λ := Finset.sum_le_sum hcard
    _ = (J.card : ℝ) * (2 * Λ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (1 + ‖w.2‖)) * (2 * Λ) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
