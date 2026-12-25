module

public import ChaosF.Section7.Proofs.PthLargePrice
public import ChaosF.Section7.Proofs.PthLargeFlow

/-! # Displacement of third labels measured against either reference -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)

theorem pth_large_absorb {R G e I D x y : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (he : 0 < e) (hg : G * e ≤ 1/2) (hi : I ≤ e/2 * R) (hd : D ≤ e/2 * (R+x))
    (hf : x ≤ y + G * (I+D)) : D ≤ e * (R+y) := by
  have hs : I+D ≤ e*(R+x) := by linarith only [hi,hd,mul_nonneg he.le hx]
  have ht := mul_le_mul_of_nonneg_left hs hG
  rw [← mul_assoc] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_right hg (add_nonneg hR hx))
  have hr : R+x ≤ 2*(R+y) := by linarith only [hf,hb]
  exact hd.trans ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ e/2)).trans_eq (by ring))

theorem pth_large_third (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ Λ e : ℝ)
    (hN : 2 ≤ N) (b : Bool) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hok : L.Ok F Λ₀) (hsol : F.E.Solution Z) (hR : 0 ≤ scRf N) (he : 0 < e)
    (hg : (1 + Real.exp (max 1 Cf)) * e ≤ 1/2)
    {S₀ S : Finset (Fin N)} {i j : Fin N}
    (hgood : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S i j)
    (hgood' : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S j i)
    (hi : i ∈ S) (hj : j ∈ S)
    (hp : ∀ r ∈ ({i,j} : Finset (Fin N)), ∀ k, Ne F L b (Z (L.I.from' b)) S₀ r k →
      Λ * scTau N * L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) k) ≤ scRf N)
    (hmargin : ∀ k ∈ S, ∀ Y ≥ scRf N, (∀ l, Ne F L b (Z (L.I.from' b)) S₀ k l →
      Λ * scTau N * L.I.pb F.E b (Z (L.I.from' b) k) (Z (L.I.from' b) l) ≤ Y) →
      scTau N * dvv F L Z k ≤ e/2 * Y)
    (r : Fin N) (hr : r ∈ ({i,j} : Finset (Fin N))) (k : Fin N) (hk : k ∈ S)
    (hki : k ≠ i) (hkj : k ≠ j) (a : Bool) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    scTau N * dvv F L Z k ≤ e * (scRf N +
      ‖(F.rel (L.I.from' a) (Z (L.I.from' a)) r k t).1‖) := by
  have hrS : r ∈ S := by
    rcases Finset.mem_insert.mp hr with h|h
    · exact h.symm ▸ hi
    · exact (Finset.mem_singleton.mp h).symm ▸ hj
  have hr' := hmargin r hrS _ le_rfl (hp r hr)
  refine pth_large_absorb (norm_nonneg _) hR (by positivity) he hg hr' ?_
    (pth_large_flow F L Z P Bs T pad Cf cf Λ₀ hN h hok hsol r k b a t ht)
  refine hmargin k hk _ (le_add_of_nonneg_right (norm_nonneg _)) ?_
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact pth_large_source F L b _ Λ S₀ S _ _ hgood hR hp k hk hki hkj t ht
  · exact pth_large_source F L b _ Λ S₀ S _ _ hgood' hR
      (fun l hl => hp l (by simpa [or_comm] using hl)) k hk hkj hki t ht

end ChaosF.Proofs
