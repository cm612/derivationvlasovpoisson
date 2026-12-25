module

public import ChaosF.Section7.Proofs.HatTestsSparseDet
public import ChaosF.Section7.Proofs.HatTestsTubeSmall
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd

/-! # Extract the exact sparse tube count on a translated array -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem hat_tests_sparse_bound {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (ξ : Fin N → Pos) (S' S D : Finset (Fin N))
    (κ Λ K₀ A K : ℝ)
    (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hlen : F.θ-F.α ≤ scTau N)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hmesh : lightMesh N ≤ L.I.h)
    (hbox : logScale N^3+logScale N^2 ≤ (N:ℝ)^2)
    (hs : S ⊆ S') (hc : F.Coarse L.I.a Zh 20 Λ S') (hd : ∀ i ∈ S, i ∉ D)
    (hpos : ∀ i ∈ S, ‖(shift Zh ξ i).1‖ ≤ logScale N^2)
    (hrow : ∀ i ∈ S, ∀ j ∈ S, hatRowOK F L K₀ Zh i j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, spd F L false (shift Zh ξ) i j ≤ 4*logScale N^2)
    (hvel : ∀ i k : Fin N, ‖(shift Zh ξ i).2‖ ≤ logScale N^2 → ‖(shift Zh ξ k).2‖ ≤ logScale N^2 →
      ∀ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a (shift Zh ξ) i k t).2‖ ≤ 8*logScale N^2)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (x : Pos) (y u : ℝ)
    (hy : scRf N ≤ y) (hyt : y ≤ scTau N) (hu : y/scTau N ≤ u)
    (hsparse : N*scTau N*y^2*min 1 (u^4) ≤ powScale 20000 N) :
    let Z := shift Zh ξ
    let Y := fun i j t => ypos F L false Z i j t +
      if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
    (∀ i ∈ S, ∀ j ∈ S, Fine F L false Z Y κ z (Icc L.I.b L.T') i j →
      (F.cgraph L.I.a Zh 20).Adj i j) →
    (∀ W : arr_Window, W.Valid F N →
      ((((S.filter (Hits F L false Z W.w y u W.l W.r)) ×ˢ S).filter fun e =>
        Fine F L false Z Y κ z (Icc L.I.b L.T') e.1 e.2).card : ℝ) ≤
        A * (1 + (N : ℝ)^2 * scTau N * z^2 * arr_tube_vol N y u)) →
    (∀ v ∈ Icc (y/scTau N) (8*logScale N^2),
      hatSparseAt F L χ Zh ξ D K₀ κ K z y v) →
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L false Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧
      ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧ ‖(Z k).1-x‖ ≤ logScale N^3*L.I.h ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a Z e.1 k t).1‖ ≤ y ∧
          ‖(F.rel L.I.a Z e.1 k t).2‖ ≤ u).card:ℝ) ≤
      3*(K*arr_sparse_cost L z y u)*(2*Λ+8*logScale N^2*A) := by
  dsimp only
  let Z := shift Zh ξ
  let Y := fun i j t => ypos F L false Z i j t +
    if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  intro hadj hcount hmatch
  have hinc := hat_tests_sparse_incidence F L false Zh Z Y S' S κ Λ z hs hc hΛ hadj hspd
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have ht₀ : 0 < scTau N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hcol := hat_tests_sparse_column hn F L false Z Y S κ A z y u hlen hA hz hyt hsparse hcount
  let P := Fine F L false Z Y κ z (Icc L.I.b L.T')
  let B (i k : Fin N) := ‖(Z k).1-x‖ ≤ logScale N^3*L.I.h ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a Z i k t).1‖ ≤ y ∧
      ‖(F.rel L.I.a Z i k t).2‖ ≤ u
  have hj := arr_sparse_cost_nonneg L hh z y u
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (arr_sparse_det S P B _ _ (K*arr_sparse_cost L z y u) (by positivity : 0 ≤ 2*Λ)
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
  have hbound := hmatch v ⟨hv,min_le_right _ _⟩
  refine (hat_tests_sparse_ball_count hn F L χ Zh ξ K₀ S D κ K z y v x hh hh₁ hmesh hbox hK hd
    hpos hspd hrow hbound t M hi ?_).trans ?_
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
