module
public import ChaosF.Section7.Proofs.MatrixPointwise

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem matrix_direct_split {V : Type*} [DecidableEq V] (S : Finset V)
    (W T D : V→V→ℝ) (r : V→V→ℝ) (R : ℝ)
    (hW : ∀ i j,0≤W i j) (hT : ∀ i j,0≤T i j) (hD : ∀ i j,0≤D i j) :
    matrixTripleSum S W T (fun i j _=>D i j)≤
      (∑ i∈S,∑ j∈(S.erase i).filter (fun j=>R≤r i j),W i j*D i j*∑ k∈(S.erase i).erase j,T i k)+
      (∑ i∈S,∑ j∈S.erase i,if r i j≤R then W i j*D i j*∑ k∈(S.erase i).erase j,T i k else 0) := by
  unfold matrixTripleSum
  simp_rw [show ∀ i j k,W i j*T i k*D i j=(W i j*D i j)*T i k by intros;ring,←Finset.mul_sum]
  simp_rw [Finset.sum_filter (fun j=>R≤r _ j)]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have h₀ : 0≤W i j*D i j*∑ k∈(S.erase i).erase j,T i k :=
    mul_nonneg (mul_nonneg (hW _ _) (hD _ _)) (Finset.sum_nonneg fun k _=>hT _ _)
  rcases le_total R (r i j) with h|h
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by split_ifs <;> first | assumption | exact le_rfl)
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (by split_ifs <;> first | assumption | exact le_rfl)

theorem matrix_triple_near_scaled {N : ℕ} (hN : 2≤N) (L : Restart N) (hlevel : L.Outer∨L.InnerL)
    (β : ℝ) (hβ : BetaRange β)
    (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (W T D : Fin N→Fin N→ℝ)
    (hdiag : ∀ i,D i i=0) (hsymm : ∀ i j,D i j=D j i)
    (hrow : ∀ i,∑ j,D i j=∑ j∈S₀.erase i,D i j)
    (A : ℝ) (hA : 0≤A)
    (hnear : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,(D i l+D k l))≤A*(N*scTau N^3*L.sq))
    (hfour : matrixTripleSum S W T (fun i j k=>∑ l∈((S₀.erase i).erase j).erase k,D j l)≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N))
    (hrepeat : matrixTripleSum S W T (fun i j k=>D i k+D j k)≤A*(N*scTau N*(charge N*scTau N+charge N*scTau N*L.I.h/scRf N)))
    (hdirect : matrixTripleSum S W T (fun i j _=>D i j)≤A*(scTau N^2+N*scRdir N*(charge N/(coreRadius β N*scBf N)))) :
    let M := charge N/L.I.d^3
    let lead := N*scTau N^3*(L.I.h^3*M*(L.I.h+a0 L.I.d N))
    let small := tiny L (1/5000)/scTau N
    L.I.h^2*M*matrixTripleSum S W T (fun i j k=>(∑ l,D i l)+(∑ l,D j l)+(∑ l,D k l))≤A*(lead+9*small) := by
  intro M lead small
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hlevel
  have hh : 0<L.I.h := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hM : 0≤M := zero_le_one.trans (matrix_cap_bounds hN L hlevel).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := matrix_coincidence_scales hN L hlevel
  have h₅ := matrix_sum_small_partner_scalar hN L hlevel β hβ
  have hs : tiny L (1/50)/scTau N≤small := div_le_div_of_nonneg_right
    (pth_tiny_mono hN hh.le (by norm_num : (1/5000:ℝ)≤1/50)) hτ.le
  have h₁' := h₁.trans hs
  have h₂' := h₂.trans hs
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hcoef : 0≤L.I.h^2*M := mul_nonneg (sq_nonneg _) hM
  have H₁ := mul_le_mul_of_nonneg_left hnear hcoef
  have H₂ := mul_le_mul_of_nonneg_left hfour hcoef
  have H₃ := mul_le_mul_of_nonneg_left hrepeat hcoef
  have H₄ := mul_le_mul_of_nonneg_left hdirect hcoef
  have E₁ := mul_le_mul_of_nonneg_left h₁' hA
  have E₂ := mul_le_mul_of_nonneg_left h₄ hA
  have E₃ := mul_le_mul_of_nonneg_left h₃' hA
  have E₄ := mul_le_mul_of_nonneg_left (add_le_add h₂' h₅) hA
  rw [matrix_triple_near_rows S₀ S hS W T D hdiag hsymm hrow]
  change _≤A*(lead+9*small)
  change L.I.h^2*M*(N*scTau N^3*L.I.h*dPlus L.I.h N)≤lead at h₄
  change A*(L.I.h^2*M*(N*scTau N^3*L.I.h*dPlus L.I.h N))≤A*lead at E₂
  nlinarith only [H₁,H₂,H₃,H₄,E₁,E₂,E₃,E₄]

theorem matrix_five_scaled {N : ℕ} (hN : 2≤N) (L : Restart N) (hlevel : L.Outer∨L.InnerL)
    (β : ℝ) (hβ : BetaRange β) (A X : ℝ) (hA : 0≤A)
    (hX : X≤A*(N*scTau N^3*L.I.h*dPlus L.I.h N+
      likelihoodScale N*(charge N/coreRadius β N^2)*Real.sqrt (L.I.h/likelihoodScale N))) :
    let M := charge N/L.I.d^3
    let lead := N*scTau N^3*(L.I.h^3*M*(L.I.h+a0 L.I.d N))
    let small := tiny L (1/5000)/scTau N
    L.I.h^2*X≤A*(lead+small) := by
  intro M lead small
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hlevel
  have hh : 0<L.I.h := ht.trans_le hth
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have h₁ := matrix_sum_distinct_scalar hN L hlevel
  have h₂ := (matrix_sum_light_scalar hN L hlevel β hβ).trans
    (div_le_div_of_nonneg_right (pth_tiny_mono hN hh.le (by norm_num : (1/5000:ℝ)≤1/1000)) hτ.le)
  have H := mul_le_mul_of_nonneg_left hX (sq_nonneg L.I.h)
  have H' := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA
  change _≤A*(lead+small) at H'
  nlinarith only [H,H']

end ChaosF.Proofs
