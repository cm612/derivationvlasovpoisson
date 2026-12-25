module

public import ChaosF.Section7.Proofs.OutORows
public import ChaosF.Section7.Proofs.OutOLinear
public import ChaosF.Section7.Proofs.OutORepeatSecond
public import ChaosF.Section7.Proofs.ArrRepeatFirst

/-! # Distinct and repeated labels in the cutoff near test -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
  (S₀ S : Finset (Fin N)) (κ z Λ : ℝ)

noncomputable def out_o_near_term (i _j k : Fin N) :=
  (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (Z i) (Z l) ≤ Λ * rr L),
    bn F L b Z S₀ i l) + ∑ l ∈ (S₀.erase k).filter (fun l => L.I.pr F.E b (Z k) (Z l) ≤ Λ * rr L),
      bn F L b Z S₀ k l

theorem out_o_pb_nonneg {N : ℕ} (I : Step N) (E : Env)
    (b : Bool) (x z : Phase) : 0 ≤ I.pb E b x z := by
  have hr : 0 ≤ I.pr E b x z := by
    apply Real.sInf_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact (norm_nonneg _).trans (le_max_right _ _)
  have hu : 0 ≤ I.pu E b x z := (norm_nonneg _).trans (le_max_left _ _)
  exact div_nonneg (by unfold charge; positivity) (mul_nonneg hr hu)

theorem out_o_bn_nonneg (i j : Fin N) : 0 ≤ bn F L b Z S₀ i j := by
  unfold bn
  split
  · exact out_o_pb_nonneg ..
  · exact le_rfl

theorem out_o_near_sum {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (y : Fin N → Fin N → ℝ → Pos) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ A, L.Ok F A)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    {A B C : ℝ} (hc : out_o_YControl F L b Z y κ S (out_o_near_row F L b Λ) A)
    (h₁ : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
        Ww F L b Z y κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k ≤ B * scTau N ^ 2)
    (h₂ : out_o_sum F L b Z y κ z S (fun i j k => bn F L b Z S₀ i k + bn F L b Z S₀ j k)
        ≤ C * scTau N^2) :
    out_o_sum F L b Z y κ z S (out_o_filt F L b Z (out_o_near_term F L b Z S₀ Λ)) ≤
      max 1 Λ*A*(N*scTau N^3*L.sq/scLam N) + (B+2*C)*scTau N^2 := by
  let U := out_o_filt F L b Z (out_o_near_term F L b Z S₀ Λ)
  let V := out_o_filt F L b Z (fun i j _ => bn F L b Z S₀ i j)
  let W (i j k : Fin N) := bn F L b Z S₀ i k + bn F L b Z S₀ j k
  let D := out_o_sum F L b Z y κ z S
  let Y := max 1 Λ
  have hy : 0 < Y := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hl : 0 < scLam N := Real.rpow_pos_of_pos hn _
  have hh := (show 0 < charge N from inv_pos.mpr hn).trans_le (arr_ext_scales L h.two ho).1
  have hr : 0 < rr L := div_pos (Real.rpow_pos_of_pos (mul_pos hn hh) _) hl
  have hV : D V ≤ B*scTau N^2 := by
    unfold D V
    rw [out_o_sum_filt]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h₁
    rw [← Finset.sum_mul,mul_comm _ (bn _ _ _ _ _ _ _),← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (out_o_W_nonneg ..) (out_o_bn_nonneg ..))
    exact Finset.sum_le_sum fun k _ => out_o_unit_tw_le Z h ho i k
  let p (i j k : Fin N) := Y⁻¹ * (scLam N * (U i j k + (-1)*V i j k + (-2)*W i j k))
  have hnn (J : Finset (Fin N)) (x) : 0 ≤ out_o_near F L b J Y Z x := by
    refine mul_nonneg hl.le (Finset.sum_nonneg fun l _ => ?_)
    split
    · exact out_o_pb_nonneg ..
    · exact le_rfl
  have hprice : D p ≤ A*(N*scTau N^3*L.sq) := by
    apply hc z hz
    intro i hi j hj k hk J K hd hu
    unfold p out_o_near_row
    rw [← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hy.le)
    have hij := (Finset.mem_erase.mp hj).1.symm
    have hjk := (Finset.mem_erase.mp hk).1.symm
    have hik := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    by_cases he : out_o_dir F L b Z i j
    · simp only [U,V,W,out_o_filt,ite_eq_left he]
      have hx := out_o_near_point F L b Z S₀ Λ i j k hij hik hjk J K hd hu hh hr
      unfold out_o_near_term
      linarith only [hx]
    simp only [U,V,out_o_filt,ite_eq_right he]
    have hw : 0 ≤ W i j k := add_nonneg (out_o_bn_nonneg ..) (out_o_bn_nonneg ..)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)) (add_nonneg
      (add_nonneg (hnn ..) (hnn ..)) (add_nonneg (hnn ..) (hnn ..)))
  have heq : D p = Y⁻¹ * (scLam N * (D U + (-1)*D V + (-2)*D W)) := by
    unfold p D
    rw [out_o_sum_mul,out_o_sum_mul,out_o_sum_add,out_o_sum_add,
      out_o_sum_mul,out_o_sum_mul]
  rw [heq,inv_mul_le_iff₀ hy,← le_div_iff₀' hl] at hprice
  change D W ≤ C*scTau N^2 at h₂
  change D U ≤ Y*A*((N:ℝ)*scTau N^3*L.sq/scLam N) + (B+2*C)*scTau N^2
  rw [← mul_div_assoc, mul_assoc Y]
  linarith only [hprice,hV,h₂]

end ChaosF.Proofs
