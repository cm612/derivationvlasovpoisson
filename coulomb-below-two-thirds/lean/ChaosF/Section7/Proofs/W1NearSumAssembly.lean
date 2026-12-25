module
public import ChaosF.Section7.Proofs.W1NearSumCard
public import ChaosF.Section7.Proofs.W1NearShell

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

noncomputable def w1NearSum {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S S₀ : Finset (Fin N)) (κ z : ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*
      ∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
      ∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l)

theorem w1_near_sum_grid_card (N K : ℕ) (hN : 200≤N) (hK : (K:ℝ)≤5*Real.log N+2) :
    (Fintype.card (W1NearSumClass K):ℝ)≤8192*logScale N^4 := by
  have H := (w1_near_grid_size N K hN hK).2
  have hlog : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hlog' : Real.log N≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log (by exact_mod_cast (show 0<N by omega)) (by nlinarith : (N:ℝ)≤2*N)
  have hA : 1≤((K:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) K])
  have hcard : (Fintype.card (W1NearSumClass K):ℝ)=(((K:ℝ)+1)^2+1)*((K:ℝ)+1)^2 := by
    simp [W1NearSumClass,W1NearIndex,Fintype.card_prod]
    ring
  calc
    _ = _ := hcard
    _ ≤ 2*((K:ℝ)+1)^4 := by nlinarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg ((K:ℝ)+1))]
    _ ≤ 8192*(Real.log N)^4 := H
    _ ≤ _ := by gcongr

set_option maxHeartbeats 750000 in
theorem w1_near_sum_of_classes {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (s κ z : ℝ) (D : ℕ)
    (hR : 0<scRf N) (hR2 : scRf N≤2) (hτ : 0<scTau N) (hh : 0<L.I.h)
    (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N) (hz : 0<z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l)
    (hθ : ∀ i∈S,∀ k∈S,∃ e : Option (W1NearIndex K),
      w1NearMid F L back Z e i k ∧ Tw F L back Z (Icc F.α F.θ) i k≤512*w1NearMidPrice N K e)
    (hp : ∀ i∈S,∀ l∈S₀,Ne F L back Z S₀ i l→∃ f : W1NearIndex K,
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) i l)
    (hclass : ∀ c : Bool,∀ e : W1NearSumClass K,
      (charge N/z^2)*w1NearMidPrice N K e.1*
        (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w1NearClassQuad F L back Z S S₀ s κ z c e).card≤
        32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq)) :
    w1NearSum F L back Z S S₀ κ z≤
      1048576*(Fintype.card (W1NearSumClass K):ℝ)*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  have hbound (c : Bool) := (w1_near_one_endpoint_sum F L back Z S S₀ hS s κ z c hR hR2 hτ hh hd hε hz hnon hθ hp).trans
    (Finset.sum_le_sum fun e _=>by
      have H := mul_le_mul_of_nonneg_left (hclass c e) (by norm_num : (0:ℝ)≤512*32)
      convert H using 1 <;> ring)
  have h₀ := hbound false
  have h₂ := hbound true
  simp only [Bool.false_eq_true,if_false,if_true] at h₀ h₂
  unfold w1NearSum
  simp only [Finset.sum_add_distrib,mul_add] 
  refine (add_le_add h₀ h₂).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem w1_near_shell_compare {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (S S₀ : Finset (Fin N)) (κ z z' : ℝ) (hκ : 0≤κ)
    (hz : 0<z) (hzz : z≤z') (hz'z : z'≤2*z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l) :
    w1NearSum F L back Z S S₀ κ z≤4*w1NearSum F L back Z S S₀ κ z' := by
  let X := fun i j=>∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
        ∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l)
  have hX (i j : Fin N) : 0≤X i j := sum_nonneg fun k _=>
    mul_nonneg (pdo_Tw_nonneg F L back Z _ i k) (sum_nonneg fun l _=>add_nonneg (hnon _ _) (hnon _ _))
  have H := w1_near_shell_sum F L back Z κ hκ (ypos F L back Z) z z' hz (Icc L.I.b L.T') hzz hz'z S X hX
  refine H.trans_eq ?_
  unfold w1NearSum
  change _=4*∑ i∈S,∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j*X i j
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold Ww
  split_ifs <;> ring

end ChaosF.Proofs
