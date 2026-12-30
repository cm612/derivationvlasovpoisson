module
public import ChaosF.Section7.Proofs.W1HatTubeData
public import ChaosF.Section7.Proofs.W1HatTubeWeights
public import ChaosF.Section7.Proofs.ArrTubeData

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

/-- The unchanged coarse-window count can be taken from the ordinary
array. The translated weighted tube field gives the exact fine pair
count by dividing each nonzero entry by q/z². Thus no separate
translated window event is needed for the propagation sums. -/
theorem w1_hat_tube_data_from_tests {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (Y : Fin N→Fin N→ℝ→Pos) (κ A B C : ℝ) (S : Finset (Fin N)) (hN : 2≤N)
    (hA : A≤C) (hB : B≤C)
    (hOrd : arr_TubeData F L false Z κ A S)
    (hT : Tubes F L false Z Y κ B S)
    (henc : ∀ z∈Icc (F.E.ε N) (scRho N),∀ i∈S,∀ j∈S,
      Fine F L false Z Y κ z (Icc L.I.b L.T') i j→
        ∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N) :
    W1HatTubeData F L false Z Y κ C S := by
  obtain ⟨S',hSS',hc⟩ := hOrd.coarse
  refine ⟨⟨S',hSS',arr_coarse_mono hA hc⟩,hOrd.box,hOrd.spd,?_ ,?_⟩
  · intro i hi j hj z hz hf
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hf.1,Or.inl (henc z hz i hi j hj hf)⟩
  · intro z hz y hy u hu W hW
    let B' := Hits F L false Z W.w y u W.l W.r
    let V := arr_tube_vol N y u
    have hV : 0≤V := arr_tube_vol_nonneg (by exact (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hy.1) u
    have ht : 0≤scTau N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hC := (hOrd.count z hz y hy u hu W hW).1
    refine ⟨hC.trans (mul_le_mul_of_nonneg_right hA (by positivity)),?_⟩
    have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hz₀ : 0<z := (show 0<F.E.ε N from Real.rpow_pos_of_pos hn _).trans_le hz.1
    have hq : 0<charge N := inv_pos.mpr hn
    have H := hT.weighted z hz W.w y u W.l W.r hW.1 hW.2.1 hW.2.2.1 hW.2.2.2 hy.1 hu
    rw [w1_hat_tube_weights F L false Z Y S κ z B'] at H
    have he : (if y≤scTau N then (N:ℝ)*scTau N^2*y^2*min 1 (u^4) else (N:ℝ)*scTau N*y^3)=
        (N:ℝ)*scTau N*V := by
      unfold V arr_tube_vol
      split_ifs <;> ring
    rw [he] at H
    have hpos : 0<charge N/z^2 := div_pos hq (sq_pos_of_pos hz₀)
    apply le_of_mul_le_mul_right _ hpos
    refine H.trans ?_
    have hscale : C*(1+(N:ℝ)^2*scTau N*z^2*V)*(charge N/z^2)=
        C*(charge N/z^2+N*scTau N*V) := by unfold charge; field_simp [hn.ne',hz₀.ne'] <;> ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_right hB (by positivity)

end ChaosF.Proofs
