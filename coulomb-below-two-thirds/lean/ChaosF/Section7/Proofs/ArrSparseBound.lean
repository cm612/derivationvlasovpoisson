module

public import ChaosF.Section7.Proofs.ArrSparseBall
public import ChaosF.Section7.Proofs.ArrSparseColumn
public import ChaosF.Section7.Proofs.ArrSparseDet
public import ChaosF.Section7.Proofs.ArrSparseEvent
public import ChaosF.Section7.Proofs.ArrSparseSpeed
public import ChaosF.Section7.Proofs.ArrTubeData

/-! # Distinct fine pairs witnessed by a third label in a prescribed ball -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_sparse_bound {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (κ A K : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hlen : F.θ-F.α ≤ scTau N)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hmesh : lightMesh N ≤ L.I.h)
    (hbox : logScale N^3+logScale N^2 ≤ (N:ℝ)^2)
    (hvel : ∀ i k : Fin N, ‖(Z i).2‖ ≤ logScale N^2 → ‖(Z k).2‖ ≤ logScale N^2 →
      ∀ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z i k t).2‖ ≤ 8*logScale N^2)
    (hdata : arr_TubeData F L b Z κ A S) (hsp : arr_SparseTests F L b Z κ K S)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (x : Pos) (y u : ℝ)
    (hy : scRf N ≤ y) (hyt : y ≤ scTau N) (hu : y/scTau N ≤ u)
    (hsparse : N*scTau N*y^2*min 1 (u^4) ≤ powScale 20000 N) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
      ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧ ‖(Z k).1-x‖ ≤ logScale N^3*L.I.h ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z e.1 k t).1‖ ≤ y ∧
          ‖(F.rel (L.I.from' b) Z e.1 k t).2‖ ≤ u).card:ℝ) ≤
      3*(K*arr_sparse_cost L z y u)*(2*A+8*logScale N^2*A) := by
  obtain ⟨D,hd,hmatch⟩ := hsp
  obtain ⟨S',hs,hc⟩ := hdata.coarse
  have hinc := arr_sparse_incidence F L b Z S' S κ A z hs hc hA
    (fun i hi j hj => hdata.adj i hi j hj z hz) hdata.spd
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ht : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have ht₀ : 0 < scTau N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hcol := arr_sparse_column hn F L b Z S κ A z y u hlen hA hz hyt hsparse
    (fun W hw => (hdata.count z hz y ⟨hy,hyt.trans (ht.trans hn₁)⟩ u hu W hw).2)
  let P := Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let B (i k : Fin N) := ‖(Z k).1-x‖ ≤ logScale N^3*L.I.h ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z i k t).1‖ ≤ y ∧
      ‖(F.rel (L.I.from' b) Z i k t).2‖ ≤ u
  have hj := arr_sparse_cost_nonneg L hh z y u
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (arr_sparse_det S P B _ _ (K*arr_sparse_cost L z y u) (by positivity : 0 ≤ 2*A)
    (by positivity : 0 ≤ 8*logScale N^2*A) (by positivity)
    (fun _ _ he => he.1) hinc ?_ ?_)
  · intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact he
  · intro k hk
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hcol k (hc.speed k (hs hk)))
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    obtain ⟨he,h₁,h₂,h₃,_,ht⟩ := he
    exact ⟨he,h₁,h₂,h₃,ht⟩
  intro t M hi hm
  let v := min u (8*logScale N^2)
  have hl : 1 ≤ logScale N^2 := one_le_pow₀ (st_logScale_one hn)
  have hv : y/scTau N ≤ v := le_min hu (((div_le_one ht₀).mpr hyt).trans (by linarith))
  have hbound := hmatch z hz y ⟨hy,hyt⟩ v ⟨hv,min_le_right _ _⟩
  refine (arr_sparse_ball hn F L b Z S D κ K z y v x hh hh₁ hmesh hbox hK hd
    hdata.box hdata.spd hbound t M hi ?_).trans ?_
  · intro e
    obtain ⟨h₀,h₁,h₂,hf,hb,r,hr,hx,hs'⟩ := hm e
    exact ⟨h₀,h₁,h₂,hf,hb,r,hr,hx,le_min hs'
      (hvel _ _ (hc.speed _ (hs h₀)) (hc.speed _ (hs h₂)) r hr)⟩
  have hy₀ : 0 ≤ y := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy
  have hv₀ := (div_nonneg hy₀ ht₀.le).trans hv
  have hv' : v ≤ u := min_le_left _ _
  unfold arr_sparse_cost
  gcongr

end ChaosF.Proofs
