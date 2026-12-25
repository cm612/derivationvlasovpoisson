module

public import ChaosF.Section7.Proofs.ArrSparseMatch
public import ChaosF.Section7.Proofs.ArrSparseSpeed

/-! # Sparse matching bounds in balls with arbitrary centres -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7

theorem arr_sparse_ball {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S D : Finset (Fin N)) (κ K z y u : ℝ) (x : Pos)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hmesh : lightMesh N ≤ L.I.h)
    (hbox : logScale N^3 + logScale N^2 ≤ (N:ℝ)^2) (hK : 0 ≤ K)
    (hd : ∀ i ∈ S, i ∉ D) (hb : ∀ i ∈ S, ‖(Z i).1‖ ≤ logScale N^2)
    (hs : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4*logScale N^2)
    (ha : arr_SparseAt F L b Z D κ K z y u) (t : ℕ) (M : Fin t → Fin 3 → Fin N)
    (hi : Function.Injective (Function.uncurry M))
    (hm : ∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ M e 2 ∈ S ∧
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
      ‖(Z (M e 2)).1-x‖ ≤ logScale N^3*L.I.h ∧
      ∃ r ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).1‖ ≤ y ∧
        ‖(F.rel (L.I.from' b) Z (M e 0) (M e 2) r).2‖ ≤ u) :
    (t:ℝ) ≤ K * arr_sparse_cost L z y u := by
  by_cases ht : t = 0
  · rw [ht, Nat.cast_zero]
    exact mul_nonneg hK (arr_sparse_cost_nonneg L hh z y u)
  have hl : 1 ≤ logScale N ^ 3 := one_le_pow₀ (st_logScale_one hn)
  have hx : ‖x‖ ≤ (N:ℝ)^2 := by
    let e : Fin t := ⟨0, Nat.pos_of_ne_zero ht⟩
    obtain ⟨_, _, h₂, _, hdist, _⟩ := hm e
    have ht' := norm_sub_le (Z (M e 2)).1 ((Z (M e 2)).1-x)
    rw [sub_sub_cancel] at ht'
    exact ht'.trans ((add_le_add (hb _ h₂)
      (hdist.trans (mul_le_of_le_one_right (zero_le_one.trans hl) hh₁))).trans
      (by linarith only [hbox]))
  obtain ⟨v, hv, hxv⟩ := light_grid_cover N hn x hx
  have hlen : lightMesh N ≤ logScale N ^ 3 * L.I.h :=
    hmesh.trans (le_mul_of_one_le_left hh hl)
  refine ha v hv t M hi ?_ ?_
  · intro e j
    obtain ⟨h₀, h₁, h₂, _⟩ := hm e
    fin_cases j
    · exact hd _ h₀
    · exact hd _ h₁
    · exact hd _ h₂
  · intro e
    obtain ⟨h₀, h₁, _, hf, hdist, hhit⟩ := hm e
    have htri := norm_add_le ((Z (M e 2)).1-x) (x-v)
    rw [sub_add_sub_cancel] at htri
    exact ⟨hf, htri.trans (by linarith only [hdist, hxv, hlen]), hhit, hs _ h₀ _ h₁⟩

end ChaosF.Proofs
