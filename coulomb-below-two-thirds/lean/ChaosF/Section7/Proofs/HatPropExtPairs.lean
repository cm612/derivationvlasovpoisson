module
public import ChaosF.Section7.Proofs.HatPropExtTest
public import ChaosF.Section7.Proofs.ArrExtPairs
public import ChaosF.Section7.Proofs.HatPropPartnerPairDegree

public import ChaosF.Section7.Proofs.ArrExtIndex
public import ChaosF.Section7.Proofs.ArrExtScales

/-! # Pair costs after removal of the exceptional labels -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem w2_hat_ext_pairs_gen {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (S' : Finset (Fin N)) (hS : S ⊆ S') (hco : F.Coarse (L.I.from' b) Z 20 A S')
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp (L.I.from' b) Z 20 i ∧ i ∈ F.ccomp (L.I.from' b) Z 20 j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, arr_rep_speed F L b (n:=0) (4*logScale N^2)
      (fun d => Z (![i,j] d)))
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X) (s : ℝ) (hs : charge N ≤ s)
    (J O : Finset (Fin N)) (g : (Fin 2 → Phase) → ℝ)
    (hc : w2_hat_ExtTest F L b Z Y J O κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*s))))
    (hg : ∀ w, g w ≤ (N:ℝ)^6) (V : Finset (Fin N)) (hv : V ⊆ S)
    (hav : ∀ i ∈ V, i ∉ O ∧ i ∉ J) :
    (∑ i ∈ V, ∑ j ∈ V.erase i,
      Ww F L b Z Y κ z (Icc L.I.b L.T') i j *
        g (fun d => Z (![i,j] d))) ≤
      (1+C*X*(2*(A+1))) * (N*scTau N^3*s) := by
  obtain ⟨U,hm,heq⟩ := arr_ext_index V (Fine F L b Z Y κ z (Icc L.I.b L.T'))
    (charge N/z^2) (fun e => g fun d => Z (e d))
  have hco' : F.Coarse (L.I.from' b) Z 20 (A * logScale N ^ (0 : ℕ)) S' := by simpa using hco
  have hdeg (v : Fin N) : (U.filter fun e => ∃ i, e i = v).card ≤ 2 * ⌈A⌉₊ := by
    have he (e : Fin 2 → Fin N) (he : e ∈ U) :
        e 0 ∈ V ∧ e 1 ∈ V ∧ Fine F L b Z Y κ z (Icc L.I.b L.T') (e 0) (e 1) :=
      ⟨(hm e he).2.1 0,(hm e he).2.1 1,(hm e he).2.2⟩
    simpa only [pow_zero,mul_one] using
      w2_hat_part_pair_degree F L b Z Z Y κ z A 0 V S' (hv.trans hS) hco' U he
        (fun i hi j hj hf => hAdj i (hv hi) j (hv hj) hf) v
  have ht := hc z hz U (fun e he i => hav _ ((hm e he).2.1 i)) (fun e he =>
    ⟨(hm e he).1,(hm e he).2.2,
      hspd _ (hv ((hm e he).2.1 0)) _ (hv ((hm e he).2.1 1)),hg _⟩) _ hdeg
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hn' := zero_lt_one.trans_le hn
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hlo : ∀ a : ℝ, -1 ≤ a → (N:ℝ)⁻¹ ≤ (N:ℝ)^a :=
    fun a ha => by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn ha
  have hr : (N:ℝ)⁻¹ ≤ scTau N := hlo _ (by norm_num [eta])
  have hz' := (hlo (-F.E.β) (by linarith [h.env.beta.2])).trans hz.1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
  have hu : (U.card:ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (by simpa only [Fintype.card_fun,Fintype.card_fin] using
      Finset.card_le_univ U : U.card ≤ N^2)
  refine heq.le.trans ((mul_le_mul_of_nonneg_left ht (div_nonneg hq.le (sq_nonneg _))).trans ?_)
  refine le_trans ?_ (arr_ext_arith hn hr hz' hR hs hA hC hX)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu (by positivity))
    le_rfl) (div_nonneg hq.le (sq_nonneg _))

theorem w2_hat_ext_pairs {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (S' : Finset (Fin N)) (hS : S ⊆ S') (hco : F.Coarse (L.I.from' b) Z 20 A S')
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp (L.I.from' b) Z 20 i ∧ i ∈ F.ccomp (L.I.from' b) Z 20 j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, arr_rep_speed F L b (n:=0) (4*logScale N^2)
      (fun d => Z (![i,j] d)))
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X)
    (J O : Finset (Fin N)) (g : (Fin 2 → Phase) → ℝ)
    (hc : w2_hat_ExtTest F L b Z Y J O κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*L.sq))))
    (hg : ∀ w, g w ≤ (N:ℝ)^6) (V : Finset (Fin N)) (hv : V ⊆ S)
    (hav : ∀ i ∈ V, i ∉ O ∧ i ∉ J) :
    (∑ i ∈ V, ∑ j ∈ V.erase i,
      Ww F L b Z Y κ z (Icc L.I.b L.T') i j *
        g (fun d => Z (![i,j] d))) ≤
      (1+C*X*(2*(A+1))) * (N*scTau N^3*L.sq) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hs : charge N ≤ L.sq := by
    refine (Real.sqrt_sq hq.le).symm.le.trans ?_
    rw [Restart.sq]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact mul_le_mul_of_nonneg_left (arr_ext_scales L h.two ho).1 hq.le
  exact w2_hat_ext_pairs_gen F L b Z Y S κ z A C X hz S' hS hco hAdj hspd h ho hκ hρ hA hC hX L.sq hs J O g hc hg V hv hav

end ChaosF.Proofs
