module

public import ChaosF.Section7.Proofs.ArrTubeInput
public import ChaosF.Section7.Proofs.ArrTubeCount
public import ChaosF.Section7.Proofs.ArrMonotone
public import ChaosF.Section7.Proofs.ArrVisitDegree
public import ChaosF.Section7.Proofs.ArrVisitIncidence

/-! # Uniform bounds on counts in windows and the coarse incidence graph -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

structure arr_TubeData {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ A : ℝ) (S : Finset (Fin N)) : Prop where
  coarse : ∃ S' : Finset (Fin N), S ⊆ S' ∧ F.Coarse (L.I.from' b) Z 20 A S'
  box : ∀ i ∈ S, ‖(Z i).1‖ ≤ logScale N^2
  spd : ∀ i ∈ S, ∀ j ∈ S, S7.spd F L b Z i j ≤ 4*logScale N^2
  adj : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ Icc (F.E.ε N) (scRho N),
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j
  count : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (N:ℝ), ∀ u,
    y/scTau N ≤ u → ∀ W : arr_Window, W.Valid F N →
    let B := Hits F L b Z W.w y u W.l W.r
    let V := arr_tube_vol N y u
    ((S.filter fun i => B i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20*scRf N).card:ℝ) ≤
        A*(1+(N:ℝ)^2*scTau N*(scRf N)^2*V) ∧
    ((((S.filter B) ×ˢ S).filter fun e =>
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ) ≤
        A*(1+(N:ℝ)^2*scTau N*z^2*V)

theorem arr_tube_data (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => arr_TubeData F L b Z κ Λ S := by
  obtain ⟨n,hdeg⟩ := arr_visit_degree P hP Bs T pad Cf cf κ hκ
  obtain ⟨n',hspd⟩ := arr_visit_speed P Bs T pad Cf cf
  obtain ⟨n'',hsetup⟩ := arr_window_setup P Bs T pad Cf cf
  have hco := arr_coarse P hP Bs T pad Cf cf (a+1) (by linarith)
  have hbox := arr_position_box T pad Cf cf (a+1+1) (by linarith) P Bs
  have hw := arr_window_tests P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  refine arr_raise (arr_collect (a:=a) hco (arr_collect (a:=a+1) hbox hw))
    4 3 0 (n+n'+n'') (by norm_num) ?_
  intro N hN F L b Z Λ A B c S₀ S h ho _ hA hAB hpoly hdata
  obtain ⟨_,hok⟩ := ho
  obtain ⟨⟨C,hC,_,_,S',hs,hc⟩,M,hM,_,_,⟨_,_,_,_,hb⟩,K,hK,_,_,D,hd,hm⟩ := hdata
  have hle := hC.2.trans hAB
  have hf := hdeg F N L b (by omega) h hok.order hok.stop Z S' S C hs hc
  have hspeed := hspd F N L b (by omega) h Z S' S C hs hc
  refine ⟨⟨S',hs,arr_coarse_mono hle hc⟩,hb,hspeed,fun i hi => (hf i hi).1,?_⟩
  intro z hz y hy u hu W hv
  have hy₀ : 0 ≤ y := (show 0 ≤ scRf N from Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hy.1
  have hn := h.two
  have hbox' (i) (hi : i ∈ S) : arr_Window.Bounded N (Z i) := by
    have hpow : logScale N^2 ≤ (N:ℝ)^3 := (hsetup N (by omega) F _ h).speed.trans (by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀
        (by exact_mod_cast (show 1 ≤ N by omega))))
    have hi' := hc.speed i (hs hi)
    exact ⟨by rw [Prod.norm_def]; exact max_le ((hb i hi).trans hpow) (hi'.trans hpow),hi'⟩
  obtain ⟨h₁,h₂⟩ := arr_tube_count F L b Z D S' S κ C K z y u hs hd hc hC.1.le hK.1.le
    hy₀ hbox' hspeed (fun i hi j hj => (hf i hi).1 j hj z hz) (hm z hz y hy u hu) W hv
  rw [pow_zero,mul_one] at hpoly
  have hKC : 4*K*C ≤ B ∧ 4*K*C^2 ≤ B := by
    have hk := hK.2.trans hM.2
    have hkp := hK.1
    have hcp := hC.1
    have hc' := hC.2
    constructor
    · refine (show 4*K*C ≤ 4*A*A by gcongr).trans ?_
      linarith only [hpoly,hA,sq_nonneg A,show 0 ≤ A^3 by positivity]
    · refine (show 4*K*C^2 ≤ 4*A*A^2 by gcongr).trans ?_
      linarith only [hpoly,hA,sq_nonneg A]
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hv' := arr_tube_vol_nonneg (N:=N) hy₀ u
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hKC.1 (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right hKC.2 (by positivity))⟩

end ChaosF.Proofs
