module
public import ChaosF.Section7.Proofs.MatrixConstants

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
theorem matrix_local_final {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (χ : ℝ→ℝ) (κ Λ Λ₀ Λ₁ K A : ℝ)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (hN : 2≤N) (hβ : BetaRange F.E.β)
    {ΛL : ℝ} (hL : L.Ok F ΛL) (hΛ₀ : 0≤Λ₀) (hA : 0≤A) (hp : L.I.Prices F.E back Λ₀ S₀ Z)
    (hB : ∀ i j,0≤L.I.Bker F.E back L.I.d (Z i) (Z j) ∧ L.I.Bker F.E back L.I.d (Z i) (Z j)≤charge N/L.I.d^3)
    (hcap : ∀ i,∑ j∈S₀.erase i,min 1 (L.I.Bker F.E back L.I.d (Z i) (Z j))≤Λ₀)
    (hT : ∀ i j,0≤Tw F L back Z (Icc F.α F.θ) i j)
    (hK : K≤Λ₁)
    (hcoef : 100*(1+Λ)*(1+Λ₀)*A≤Λ₁)
    (hcoef' : 100*(1+Λ)*(1+Λ₀)*A≤(N:ℝ)^(1/10000:ℝ))
    (hOld : matrixOldQuery χ κ F L back Z Λ K 0 S₀ S)
    (hdata : ∀ z∈Icc (F.E.ε N) (scRho N),MatrixBounds F L back Z κ z A S₀ S) :
    PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ (1/10000) S₀ S (Icc F.α F.θ) := by
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
  have hh := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hM := (matrix_cap_bounds hN L hL.level).1
  have ha0 : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have he := matrix_ext_mono χ κ F L back Z Λ K Λ₁ 0 0 S₀ S hK hOld.1
  have hnear := matrix_near_mono κ F L back Z Λ K Λ₁ 0 0 S₀ S hK hOld.2.1
  have hr := matrix_repeat_mono κ F L back Z Λ K Λ₁ 0 0 S₀ S hh.le hK hOld.2.2
  refine ⟨he,hnear,fun z hz=>(hr z hz).1,?_,?_⟩
  · intro z hz
    have H := (hr z hz).2
    have hqN : (N:ℝ)*charge N=1 := by unfold charge; exact mul_inv_cancel₀ hn.ne'
    have heq : (N:ℝ)*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N)=
        scTau N*(scTau N+scTau N*L.I.h/scRf N) := by
      calc
        _=(N*charge N)*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by ring
        _=_ := by rw [hqN,one_mul]
    rw [heq]
    exact H
  · intro z hz sl hsl
    have hΛ : 0≤Λ := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg (fun i _=>sq_nonneg (sl i))).trans hsl.square) hh
    have H := matrix_deterministic F L back Z κ z Λ Λ₀ A hΛ hΛ₀ hA S₀ S hS hp hN hβ hL hB hcap hT
      (hdata z hz) sl hsl
    rw [matrix_triple_sum_nested] at H
    let lead := N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N))
    let small := tiny L (1/5000)/scTau N
    let C := 100*(1+Λ)*(1+Λ₀)*A
    have hlead : 0≤lead := by unfold lead; positivity [show 0≤charge N/L.I.d^3 from zero_le_one.trans hM]
    refine H.trans ?_
    change C*(lead+small)≤Λ₁*lead+tiny L (1/10000)/scTau N
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hcoef hlead) (matrix_absorb_tiny hN L hh.le C hcoef')

end ChaosF.Proofs
