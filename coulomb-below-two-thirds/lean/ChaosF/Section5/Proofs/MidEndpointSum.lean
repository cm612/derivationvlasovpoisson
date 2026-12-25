module
public import ChaosF.Section5.Proofs.MidEndpointAlgebra

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

theorem mid_pairSum_approx {N n : ℕ} (S : Finset (Fin N)) (P : Phase→Phase→ℝ)
    (F : Fin n→Phase→Phase→ℝ) (z : Config N) (ε : ℝ) (hε : 0≤ε)
    (hP : ∀ x y,|P x y-∑ l,F l x y|≤ε) :
    |pairSum S P z-∑ l,pairSum S (F l) z|≤(N:ℝ)^2*ε := by
  have he : ∑ l,pairSum S (F l) z=∑ i∈S,∑ j∈S.filter (fun j=>i<j),∑ l,F l (z i) (z j) := by
    unfold pairSum
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
  rw [he]
  unfold pairSum
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hc : (S.card:ℝ)≤N := by exact_mod_cast S.card_le_univ.trans_eq (Fintype.card_fin N)
  calc
    _ ≤ ∑ i∈S,∑ _j∈S.filter (fun j=>i<j),ε := sum_le_sum fun i hi=>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj=>hP _ _)
    _ ≤ ∑ _i∈S,(N:ℝ)*ε := by
      apply sum_le_sum; intro i hi
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((by exact_mod_cast card_filter_le S (fun j=>i<j) : ((S.filter (fun j=>i<j)).card:ℝ)≤S.card).trans hc) hε
    _ = (S.card:ℝ)*(N:ℝ)*ε := by simp; ring
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hε

theorem mid_piece_sum_bound {N n : ℕ} (S : Finset (Fin N)) (P : Phase→Phase→ℝ)
    (F : Fin n→Phase→Phase→ℝ) (y z : Config N) (ε δ : ℝ) (hε : 0≤ε)
    (hP : ∀ x y,|P x y-∑ l,F l x y|≤ε)
    (hF : ∀ l,|pairSum S (F l) z-pairSum S (F l) y|≤δ) :
    |pairSum S P z-pairSum S P y|≤(n:ℝ)*δ+2*(N:ℝ)^2*ε := by
  have hy := mid_pairSum_approx S P F y ε hε hP
  have hz := mid_pairSum_approx S P F z ε hε hP
  have hs : |∑ l,pairSum S (F l) z-∑ l,pairSum S (F l) y|≤(n:ℝ)*δ := by
    rw [←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun l _=>hF l).trans_eq (by simp))
  have he : pairSum S P z-pairSum S P y =
      ((pairSum S P z-∑ l,pairSum S (F l) z)+(∑ l,pairSum S (F l) z-∑ l,pairSum S (F l) y))-
        (pairSum S P y-∑ l,pairSum S (F l) y) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hz hs)) hy).trans_eq (by ring))

theorem mid_piece_sum_absorb (C d₀ : ℝ) (hC : 0<C) (hd₀ : 0<d₀) :
    ∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      C*logScale N^2*((N:ℝ)^(-d₀)*(likelihoodScale N*scH N))+2*(N:ℝ)^2*(N:ℝ)^(-3:ℝ)
      ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧ C*logScale N^2≤(N:ℝ) := by
  let d := min d₀ (1/2)/2
  have hd : 0<d := div_pos (lt_min hd₀ (by norm_num)) (by norm_num)
  have hd₁ : 2*d≤d₀ := by unfold d; linarith [min_le_left d₀ (1/2:ℝ)]
  have hd₂ : 2*d≤1/2 := by unfold d; linarith [min_le_right d₀ (1/2:ℝ)]
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (C+2) d 1 2 hd one_pos)
  obtain ⟨Nb,hNb⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C 1 1 2 one_pos one_pos)
  refine ⟨d,hd,Na+Nb,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hl := mid_logScale_one_le N hN
  let p := likelihoodScale N*scH N
  have hp : 0≤p := by unfold p likelihoodScale scH powScale; positivity
  have h₁ : (N:ℝ)^(-d₀)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h₂ : (N:ℝ)^2*(N:ℝ)^(-3:ℝ)≤(N:ℝ)^(-(2*d))*p := by
    unfold p likelihoodScale scH powScale
    rw [←Real.rpow_natCast,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta] at hd₂ ⊢
    linarith
  have hA : (C+2)*logScale N^2*(N:ℝ)^(-d)≤1 := by simpa only [logScale,mul_assoc,neg_mul] using hNa N (by omega)
  constructor
  · calc
      _ ≤ C*logScale N^2*((N:ℝ)^(-(2*d))*p)+2*((N:ℝ)^(-(2*d))*p) := by
        have h := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hp) (show 0≤C*logScale N^2 by positivity))
          (mul_le_mul_of_nonneg_left h₂ (show 0≤(2:ℝ) by norm_num))
        simpa only [mul_assoc] using h
      _ ≤ (C+2)*logScale N^2*(N:ℝ)^(-(2*d))*p := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n:=2)) (show 0≤(N:ℝ)^(-(2*d))*p by positivity)
        nlinarith only [h]
      _ = ((C+2)*logScale N^2*(N:ℝ)^(-d))*((N:ℝ)^(-d)*p) := by
        rw [show (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; ring]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hA
  · have h := hNb N (by omega)
    change C*RepulsiveChaos.logScale N^2*(N:ℝ)^(-1:ℝ)≤1 at h
    rw [Real.rpow_neg_one] at h
    have h' : C*logScale N^2/(N:ℝ)≤1 := by simpa only [logScale,div_eq_mul_inv] using h
    exact (div_le_one hn).mp h'

end ChaosF.Proofs
