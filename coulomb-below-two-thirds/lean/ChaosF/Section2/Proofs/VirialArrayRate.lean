module

public import ChaosF.Section2.Proofs.VirialPairBound

/-! # Part F, Section 2: the array transport bound with a general force constant (node F-V1)

Port of `RepulsiveChaos.virial_array_rate` (Part D) through `vr_pair_lower`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open RepulsiveChaos

theorem vr_array_rate {ι : Type*} (S : Finset ι)
    (X V Acc ext : ι → Pos) (F : ι → ι → ℝ) (η ε U s Cb : ℝ)
    (hCb : 0 < Cb) (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hU : s ≤ U)
    (hF : ∀ i l, 0 ≤ F i l) (hFs : ∀ i l, F i l = F l i) (hFd : ∀ i, F i i = 0)
    (hsep : ∀ i l, i ≠ l → η ≤ ‖X i-X l‖)
    (hcap : ∀ i l, F i l ≤ Cb*s^2*ε/(ε+‖X i-X l‖)^2)
    (hacc : ∀ i, Acc i = (∑ l ∈ S, (F i l/‖X i-X l‖) • (X i-X l))+ext i) :
    vr_c Cb*(∑ i ∈ S,∑ l ∈ S,F i l*(1+‖V i-V l‖/s)) ≤
      (∑ i ∈ S,∑ l ∈ S,virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) +
      (12*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) +
      12*(S.card : ℝ)*(∑ i ∈ S, ‖ext i‖) := by
  classical
  have hUpos := hs.trans_le hU
  let R := fun i l => ‖X i-X l‖
  let A := fun i l (j : Fin 3) =>
    virialPhiD η ε ((X i-X l) j)*(V i-V l) j*virialPsi U ((V i-V l) j)
  let B := fun i l (j : Fin 3) =>
    (F i l/R i l)*((X i-X l) j)*
      (virialPhi η ε ((X i-X l) j)*virialPsiD U ((V i-V l) j))
  let C := fun i l (j : Fin 3) =>
      virialPhi η ε ((X i-X l) j)*virialPsiD U ((V i-V l) j)*((Acc i-Acc l) j)
  have hforce : ∀ j : Fin 3,
      (∑ i ∈ S,∑ l ∈ S,B i l j) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) -
        4*(S.card : ℝ)*(∑ i ∈ S,‖ext i‖) ≤
      ∑ i ∈ S,∑ l ∈ S,C i l j := by
    intro j
    have hR : ∀ i l, |X i j-X l j| ≤ R i l := by
      intro i l; exact coord_abs_le_norm (X i-X l) j
    have hRs : ∀ i l, R i l = R l i := fun i l => norm_sub_rev _ _
    have hf := virial_coordinate_force_lower S (fun i => X i j) (fun i => V i j)
      (fun i => ext i j) F R η ε U hη hε hUpos hF hFs hR hRs
    dsimp only at hf
    have haccj : ∀ i, Acc i j = (∑ l ∈ S, (F i l/R i l)*(X i j-X l j))+ext i j := by
      intro i
      rw [hacc i]
      simp [R,PiLp.add_apply,Finset.sum_apply]
    have hf' : (∑ i ∈ S,∑ l ∈ S,B i l j) -
        (4*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*|V i j-V l j|) -
        4*(S.card : ℝ)*(∑ i ∈ S,|ext i j|) ≤
      ∑ i ∈ S,∑ l ∈ S,C i l j := by
      simp only [B,C,PiLp.sub_apply]
      simp_rw [haccj]
      exact hf
    have h1 : (∑ i ∈ S,∑ l ∈ S,F i l*|V i j-V l j|) ≤
        ∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖ :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (coord_abs_le_norm (V i-V l) j) (hF i l)))
    have h2 : (∑ i ∈ S, |ext i j|) ≤ ∑ i ∈ S, ‖ext i‖ :=
      Finset.sum_le_sum (fun i _ => coord_abs_le_norm (ext i) j)
    have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*(S.card : ℝ)/U by positivity)
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(S.card : ℝ) by positivity)
    linarith
  have hsum : (∑ j : Fin 3, ∑ i ∈ S,∑ l ∈ S,B i l j) -
        (12*(S.card : ℝ)/U)*(∑ i ∈ S,∑ l ∈ S,F i l*‖V i-V l‖) -
        12*(S.card : ℝ)*(∑ i ∈ S,‖ext i‖) ≤
      ∑ j : Fin 3,∑ i ∈ S,∑ l ∈ S,C i l j := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hforce j)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    ring_nf at h ⊢
    exact h
  have hpair : ∀ i l, vr_c Cb*F i l*(1+‖V i-V l‖/s) ≤
      ∑ j : Fin 3,(A i l j+B i l j) := by
    intro i l
    by_cases h : i=l
    · subst l
      simp [A,B,hFd,virialPhi,virialPsi,virialSat]
    · exact vr_pair_lower Cb η ε U s (F i l) (X i-X l) (V i-V l)
        hCb hη hε hs hU (hF i l) (hsep i l h) (hcap i l)
  have hsumPair := Finset.sum_le_sum (fun i (_ : i ∈ S) =>
    Finset.sum_le_sum (fun l (_ : l ∈ S) => hpair i l))
  simp only [Finset.sum_add_distrib] at hsumPair
  have hrw : (∑ i ∈ S,∑ l ∈ S,vr_c Cb*F i l*(1+‖V i-V l‖/s)) =
      vr_c Cb*(∑ i ∈ S,∑ l ∈ S,F i l*(1+‖V i-V l‖/s)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
  rw [hrw] at hsumPair
  have hsum_order (D : ι → ι → Fin 3 → ℝ) :
      (∑ j : Fin 3, ∑ i ∈ S,∑ l ∈ S,D i l j) = ∑ i ∈ S,∑ l ∈ S,∑ j : Fin 3,D i l j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum_order B,hsum_order C] at hsum
  have hrate : (∑ i ∈ S,∑ l ∈ S,virialPairRate η ε U (X i-X l) (V i-V l) (Acc i-Acc l)) =
      (∑ i ∈ S,∑ l ∈ S,∑ j,A i l j) + ∑ i ∈ S,∑ l ∈ S,∑ j,C i l j := by
    simp only [virialPairRate,Finset.sum_add_distrib,A,C]
  rw [hrate]
  linarith


end ChaosF.Proofs
