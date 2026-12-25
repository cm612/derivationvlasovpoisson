module

public import ChaosF.Section7.Proofs.HatTestsSparseEvent
public import ChaosF.Section7.Proofs.HatTestsVisitMass
public import ChaosF.Section7.Proofs.HatTestsTubeWeight
public import ChaosF.Section7.Proofs.ArrSparseBound

/-! # Deterministic incidence for sparse translated triples -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

theorem hat_tests_sparse_incidence {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Zh Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S' S : Finset (Fin N)) (κ Λ z : ℝ) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Zh 20 Λ S') (hΛ : 0 ≤ Λ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Zh 20).Adj i j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4 * logScale N^2) (i : Fin N) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧
      (e.1 = i ∨ e.2 = i)).card : ℝ) ≤ 2 * Λ := by
  classical
  let U := 2 * logScale N^2
  let P : Finset (Fin N × Fin N) := (S ×ˢ S).filter fun e =>
    Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧ spd F L b Z e.1 e.2 ≤ 2*U
  let A := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
    Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧ (e.1 = i ∨ e.2 = i)
  have hsub : A ⊆ P.filter (fun e => e.1 = i ∨ e.2 = i) := by
    intro e he
    obtain ⟨_, h₁, h₂, hF, hE⟩ := mem_filter.mp he
    have hp : spd F L b Z e.1 e.2 ≤ 2*U := by unfold U; linarith [hspd _ h₁ _ h₂]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, hF, hp⟩, hE⟩
  have hi := hat_tests_visit_incidence F L b Zh Z Y S' S κ Λ z U hs hc hf i
  have hcard : A.card ≤ 2 * ⌊Λ⌋₊ := (Finset.card_le_card hsub).trans hi
  have hcard' : (A.card : ℝ) ≤ 2 * (⌊Λ⌋₊ : ℝ) := by exact_mod_cast hcard
  exact hcard'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hΛ) (by norm_num))


private lemma hat_tests_sparse_column_scale {N : ℕ} (hn : 2 ≤ N) {z y u : ℝ}
    (hz₀ : 0 ≤ z) (hz : z ≤ scRho N) (hy : y ≤ scTau N)
    (hsp : N * scTau N * y^2 * min 1 (u^4) ≤ powScale 20000 N) :
    (N : ℝ)^2 * scTau N * z^2 * arr_tube_vol N y u ≤ 1 := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn₁
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn₀.le _
  have hpow : 0 ≤ powScale 20000 N := Real.rpow_nonneg hn₀.le _
  have hρ : (N : ℝ) * scTau N * (scRho N)^2 * powScale 20000 N ≤ 1 := by
    unfold scTau scRho powScale
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  calc
    _ = ((N : ℝ) * scTau N * z^2) * (N * scTau N * y^2 * min 1 (u^4)) := by
      rw [arr_tube_vol, if_pos hy]
      ring
    _ ≤ ((N : ℝ) * scTau N * z^2) * powScale 20000 N :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hz 2)
      (mul_nonneg hn₀.le hτ)) hpow).trans hρ

theorem hat_tests_sparse_column {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ A z y u : ℝ)
    (hlen : F.θ - F.α ≤ scTau N) (hA : 0 ≤ A) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hy : y ≤ scTau N) (hsp : N * scTau N * y^2 * min 1 (u^4) ≤ powScale 20000 N)
    (hc : ∀ W : arr_Window, W.Valid F N →
      ((((S.filter (Hits F L b Z W.w y u W.l W.r)) ×ˢ S).filter fun e =>
        Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2).card : ℝ) ≤
        A * (1 + (N : ℝ)^2 * scTau N * z^2 * arr_tube_vol N y u))
    (k : Fin N) (hk : ‖(Z k).2‖ ≤ logScale N^2) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z e.1 k t).1‖ ≤ y ∧
        ‖(F.rel (L.I.from' b) Z e.1 k t).2‖ ≤ u).card : ℝ) ≤ 8 * logScale N^2 * A := by
  classical
  obtain ⟨G, hGc, hGm, hGcov⟩ := arr_sparse_window hn F (Z k) hlen hk
  let P (W : arr_Window) := ((S.filter (Hits F L b Z W.w y u W.l W.r)) ×ˢ S).filter
    (fun e => Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2)
  let B := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
    Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2 ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z e.1 k t).1‖ ≤ y ∧
      ‖(F.rel (L.I.from' b) Z e.1 k t).2‖ ≤ u
  have hB : B ⊆ G.biUnion P := by
    intro e he
    obtain ⟨_, hi, hj, hf, t, ht, hp, hvel⟩ := mem_filter.mp he
    obtain ⟨W, hW, htW⟩ := hGcov t ht
    have heq := (hGm W hW).2
    have hhit : Hits F L b Z W.w y u W.l W.r e.1 := by
      rw [heq]
      exact ⟨t, htW, by simpa only [Pred.rel, Pred.path, Prod.fst_sub] using hp,
        by simpa only [Pred.rel, Pred.path, Prod.snd_sub] using hvel⟩
    exact mem_biUnion.mpr ⟨W, hW, mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi, hhit⟩, hj⟩, hf⟩⟩
  have hvol := hat_tests_sparse_column_scale hn
    ((Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ F.E.ε N).trans hz.1) hz.2 hy hsp
  have hP (W : arr_Window) (hW : W ∈ G) : ((P W).card : ℝ) ≤ 2*A := by
    refine (hc W (hGm W hW).1).trans ?_
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, mul_comm A 2] using
      mul_le_mul_of_nonneg_left (add_le_add_right hvol 1) hA
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ∑ W ∈ G, ((P W).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB).trans card_biUnion_le
    _ ≤ ∑ _W ∈ G, (2*A) := sum_le_sum hP
    _ = (G.card : ℝ) * (2*A) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * logScale N^2) * (2*A) := mul_le_mul_of_nonneg_right hGc (by positivity)
    _ = _ := by ring


theorem hat_tests_sparse_ball_count {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (ξ : Fin N → Pos) (K₀ : ℝ) (S D : Finset (Fin N)) (κ K z y u : ℝ) (x : Pos)
    (hh : 0 ≤ L.I.h) (hh₁ : L.I.h ≤ 1) (hmesh : lightMesh N ≤ L.I.h)
    (hbox : logScale N^3 + logScale N^2 ≤ (N:ℝ)^2) (hK : 0 ≤ K)
    (hd : ∀ i ∈ S, i ∉ D) (hb : ∀ i ∈ S, ‖(shift Zh ξ i).1‖ ≤ logScale N^2)
    (hs : ∀ i ∈ S, ∀ j ∈ S, spd F L false (shift Zh ξ) i j ≤ 4*logScale N^2)
    (hrow : ∀ i ∈ S, ∀ j ∈ S, hatRowOK F L K₀ Zh i j)
    (ha : hatSparseAt F L χ Zh ξ D K₀ κ K z y u) (t : ℕ) (M : Fin t → Fin 3 → Fin N)
    (hi : Function.Injective (Function.uncurry M))
    (hm : ∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ M e 2 ∈ S ∧
      Fine F L false (shift Zh ξ) (fun i j t => ypos F L false (shift Zh ξ) i j t +
        if F.mult L.I.a (shift Zh ξ) i j = 0 then 0 else Qhat F L χ Zh (shift Zh ξ) i j t) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
      ‖(shift Zh ξ (M e 2)).1-x‖ ≤ logScale N^3*L.I.h ∧
      ∃ r ∈ Icc F.α F.θ, ‖(F.rel L.I.a (shift Zh ξ) (M e 0) (M e 2) r).1‖ ≤ y ∧
        ‖(F.rel L.I.a (shift Zh ξ) (M e 0) (M e 2) r).2‖ ≤ u) :
    (t:ℝ) ≤ K * arr_sparse_cost L z y u := by
  by_cases ht : t = 0
  · rw [ht, Nat.cast_zero]
    exact mul_nonneg hK (arr_sparse_cost_nonneg L hh z y u)
  have hl : 1 ≤ logScale N ^ 3 := one_le_pow₀ (st_logScale_one hn)
  have hx : ‖x‖ ≤ (N:ℝ)^2 := by
    let e : Fin t := ⟨0, Nat.pos_of_ne_zero ht⟩
    obtain ⟨_, _, h₂, _, hdist, _⟩ := hm e
    have ht' := norm_sub_le (shift Zh ξ (M e 2)).1 ((shift Zh ξ (M e 2)).1-x)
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
    have htri := norm_add_le ((shift Zh ξ (M e 2)).1-x) (x-v)
    rw [sub_add_sub_cancel] at htri
    exact ⟨htri.trans (by linarith only [hdist, hxv, hlen]), hhit,hrow _ h₀ _ h₁,hs _ h₀ _ h₁,hf⟩

end ChaosF.Proofs
