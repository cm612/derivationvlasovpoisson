module
public import ChaosF.Section7.Proofs.CurShiftSourceRows
public import ChaosF.Section7.Proofs.CurShiftTrimNumerics
public import ChaosF.Section7.Proofs.CurShiftMeanScales

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def curStarSum {N : ℕ} (S : Finset (Fin N)) (W J : Fin N→Fin N→ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,W i j*(∑ k∈(Finset.univ.erase i).erase j,J i k)

noncomputable def curPriceSum {N : ℕ} (S : Finset (Fin N)) (W : Fin N→Fin N→ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,W i j

set_option maxHeartbeats 800000 in
/-- The four current-shell tests on any retained list. Mass and degree
bounds are recorded with one common polylogarithmic parameter H. -/
theorem cur_shift_shell_all {F : Pred} {N n : ℕ} (hN : 3≤N) (L : Restart N) (χ : ℝ→ℝ)
    (B r U Cf : ℝ) (hr : 0<r) (f : Bool) (p : Config N×(Fin N→Pos)) (S S₀ : Finset (Fin N))
    (hS : S⊆S₀) (Λ : ℝ) (hS₀ : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (hnear : ∀ i j,curShiftFine F L χ B r f p i j→L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j))
    (hcoarse : ∀ i∈S,∀ j∈S,curShiftFine F L χ B r f p i j→curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j))
    (H M Q P₀ : ℝ) (hH : 1≤H) (hp : 1≤P₀) (hQ : 1≤Q)
    (hΛ : max 0 Λ≤H) (hn : (n:ℝ)≤H*P₀) (hprice : charge N/r^2≤M)
    (C Np Mp : Fin N→Fin N→ℝ)
    (hC : ∀ i j,0≤C i j) (hNp : ∀ i j,0≤Np i j) (hMp : ∀ i j,0≤Mp i j)
    (hCrows : ∀ i∈S,∑ k∈Finset.univ.erase i,C i k≤H*Q)
    (hCcols : ∀ k,∑ i∈S.erase k,C i k≤H*Q)
    (hNrows : ∀ i,((Finset.univ.filter (fun j=>0<curRow N S Np i j)).card:ℝ)≤1000*H)
    (hNcols : ∀ j,((Finset.univ.filter (fun i=>0<curRow N S Np i j)).card:ℝ)≤1000*H)
    (hMrows : ∀ i,((Finset.univ.filter (fun j=>0<curRow N S Mp i j)).card:ℝ)≤1000*H)
    (hMcols : ∀ j,((Finset.univ.filter (fun i=>0<curRow N S Mp i j)).card:ℝ)≤1000*H)
    (hCeq : ∀ i j,C i j=L.I.Bker F.E false (rCur L) (p.1 i) (p.1 j))
    (hNeq : ∀ i j,Np i j=curNearMark F L χ (curPhysicalMark N (p.1 i,p.2 i)) (curPhysicalMark N (p.1 j,p.2 j)))
    (hMeq : ∀ i j,Mp i j=(if 1≤gz 2 N*curMultRow F N L.I.a (curPhysicalMark N (p.1 i,p.2 i)) (curPhysicalMark N (p.1 j,p.2 j)) then 1 else 0))
    (m b : Fin 4→ℝ) (hm : ∀ k,0≤m k) (hb : ∀ k,0<b k) (hm' : ∀ k,m k≤H*b k)
    (hG : ∀ k,CurStarEvent (n:=n) (fun t=>curShiftTriple F L χ B r U Cf f (curShiftKernel F L χ r k) t p) (m k)) :
    let W := fun i j=>if curShiftFine F L χ B r f p i j then charge N/r^2 else 0
    let V := fun i j=>if curShiftFine F L χ B r f p i j then charge N/r else 0
    ∃ O : Finset (Fin N),(O.card:ℝ)≤240000*H^3*P₀ ∧ ∀ O' : Finset (Fin N),O⊆O'→
      curPriceSum (S\O') W≤60*H^3*(b 0+P₀*M*Q) ∧
      curStarSum (S\O') W C≤60*H^3*(b 1+P₀*M*Q) ∧
      curStarSum (S\O') W Np≤20000*H^3*b 2 ∧
      curStarSum (S\O') V Mp≤20000*H^3*b 3 := by
  classical
  intro W V
  have hc : 0≤charge N/r^2 := by unfold charge; positivity
  have hc' : 0≤charge N/r := by unfold charge; positivity
  have hH0 : 0≤H := by linarith
  have hp0 : 0<P₀ := by linarith
  have hE : 0≤1000*H := by positivity
  have hD : 0≤max 0 Λ := le_max_left _ _
  have hN2 : 0<(N:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2<N by omega))
  -- The dense constant and cube kernels.
  let J₀ : Fin N→Fin N→ℝ := fun _ _=>((N:ℝ)-2)⁻¹
  have hJ₀ (i j : Fin N) : 0≤J₀ i j := inv_nonneg.mpr hN2.le
  have hJ₀r (i : Fin N) (hi : i∈S) : ∑ k∈Finset.univ.erase i,J₀ i k≤3 := by
    obtain ⟨hr,_⟩ := cur_dummy_rows hN S
    have he : (∑ k,curRow N S J₀ i k)=∑ k∈Finset.univ.erase i,J₀ i k := by
      unfold curRow
      simp only [hi,true_and]
      rw [←Finset.sum_filter]
      congr 1
      ext k; simp [ne_comm]
    exact he ▸ hr i
  have hJ₀c (k : Fin N) : ∑ i∈S.erase k,J₀ i k≤3 := by
    obtain ⟨_,hc⟩ := cur_dummy_rows hN S
    have he : (∑ i,curRow N S J₀ i k)=∑ i∈S.erase k,J₀ i k := by
      unfold curRow
      rw [←Finset.sum_filter]
      congr 1
      ext i; simp [and_comm]
    exact he ▸ hc k
  have hK0 (i j : Fin N) : curShiftKernel F L χ r 0 (p.1 i,p.2 i) (p.1 j,p.2 j)=(charge N/r^2)*J₀ i j := by
    unfold curShiftKernel J₀
    norm_num [div_eq_mul_inv]
  have hK1 (i j : Fin N) : curShiftKernel F L χ r 1 (p.1 i,p.2 i) (p.1 j,p.2 j)=(charge N/r^2)*C i j := by
    rw [hCeq]
    norm_num [curShiftKernel]
  have hK2 (i j : Fin N) : curShiftKernel F L χ r 2 (p.1 i,p.2 i) (p.1 j,p.2 j)=(charge N/r^2)*Np i j := by
    rw [hNeq]
    norm_num [curShiftKernel]
  have hK3 (i j : Fin N) : curShiftKernel F L χ r 3 (p.1 i,p.2 i) (p.1 j,p.2 j)=(charge N/r)*Mp i j := by
    rw [hMeq]
    unfold curShiftKernel
    norm_num <;> split_ifs <;> simp
  -- The sparse near and multiplier costs can be trimmed independently,
  -- with all sources still included in the retained work sum.
  obtain ⟨O₂,hO₂,h₂⟩ := cur_shift_sparse_shell L χ B r U Cf _ hc f p S S₀ hS Λ hS₀ hnear hcoarse
    (curShiftKernel F L χ r 2) Np hNp hK2 (fun i j=>0<curRow N S Np i j) (fun _ _ h=>h)
    (1000*H) (m 2) (b 2/P₀) hE (hm 2) (div_pos (hb 2) hp0) hNrows hNcols (hG 2)
  obtain ⟨O₃,hO₃,h₃⟩ := cur_shift_sparse_shell L χ B r U Cf _ hc' f p S S₀ hS Λ hS₀ hnear hcoarse
    (curShiftKernel F L χ r 3) Mp hMp hK3 (fun i j=>0<curRow N S Mp i j) (fun _ _ h=>h)
    (1000*H) (m 3) (b 3/P₀) hE (hm 3) (div_pos (hb 3) hp0) hMrows hMcols (hG 3)
  obtain ⟨hcard₂,hcost₂⟩ := cur_trim_numerics H P₀ (m 2) (b 2) (max 0 Λ) (1000*H) n hH hp (hm 2) (hb 2) (hm' 2) hn hD hΛ hE le_rfl
  obtain ⟨hcard₃,hcost₃⟩ := cur_trim_numerics H P₀ (m 3) (b 3) (max 0 Λ) (1000*H) n hH hp (hm 3) (hb 3) (hm' 3) hn hD hΛ hE le_rfl
  let O := O₂∪O₃
  have hcard (k : Fin 4) (o : Finset (Fin N))
      (ho : o.card≤3*⌈2*Real.exp 1*m k/(b k/P₀)+2*(n:ℝ)*3⌉₊*⌈3*(max 0 Λ)*(1000*H)⌉₊)
      (h : (3:ℝ)*⌈2*Real.exp 1*m k/(b k/P₀)+2*(n:ℝ)*3⌉₊*⌈3*(max 0 Λ)*(1000*H)⌉₊≤120000*H^3*P₀) :
      (o.card:ℝ)≤120000*H^3*P₀ := by
    have H : (o.card:ℝ)≤(3:ℝ)*⌈2*Real.exp 1*m k/(b k/P₀)+2*(n:ℝ)*3⌉₊*⌈3*(max 0 Λ)*(1000*H)⌉₊ := by exact_mod_cast ho
    exact H.trans h
  have hO : (O.card:ℝ)≤240000*H^3*P₀ := by
    have H' : (O.card:ℝ)≤(O₂.card:ℝ)+(O₃.card:ℝ) := by exact_mod_cast Finset.card_union_le O₂ O₃
    linarith [hcard 2 O₂ hO₂ hcard₂,hcard 3 O₃ hO₃ hcard₃]
  refine ⟨O,hO,?_⟩
  intro O' hO'
  have h₀ := cur_shift_dense_shell L χ B r U Cf _ hc f p S S₀ hS Λ hS₀ hnear hcoarse
    (curShiftKernel F L χ r 0) J₀ hJ₀ hK0 3 (m 0) (by norm_num) hJ₀r hJ₀c (hG 0) O'
  have h₁ := cur_shift_dense_shell L χ B r U Cf _ hc f p S S₀ hS Λ hS₀ hnear hcoarse
    (curShiftKernel F L χ r 1) C hC hK1 (H*Q) (m 1) (by positivity [show 0≤Q by linarith]) hCrows hCcols (hG 1) O'
  have he₀ : curStarSum (S\O') W J₀=curPriceSum (S\O') W := by
    unfold curStarSum curPriceSum
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (∑ k∈(Finset.univ.erase i).erase j,J₀ i k)=1 from cur_dummy_sum hN i j (Finset.mem_erase.mp hj).1.symm,mul_one]
  have hx₀ := cur_dense_numerics H P₀ (m 0) (b 0) (max 0 Λ) (charge N/r^2) M 3 Q n
    hH hp0.le (hm 0) (hb 0).le (hm' 0) hn hD hΛ hc hprice (by norm_num) hQ (by nlinarith [mul_le_mul_of_nonneg_left hQ hH0])
  have hx₁ := cur_dense_numerics H P₀ (m 1) (b 1) (max 0 Λ) (charge N/r^2) M (H*Q) Q n
    hH hp0.le (hm 1) (hb 1).le (hm' 1) hn hD hΛ hc hprice (by positivity [show 0≤Q by linarith]) hQ (by nlinarith [mul_nonneg hH0 (show 0≤Q by linarith)])
  change curStarSum (S\O') W J₀≤_ at h₀
  rw [he₀] at h₀
  exact ⟨h₀.trans hx₀,h₁.trans hx₁,(h₂ O' (Finset.subset_union_left.trans hO')).trans hcost₂,
    (h₃ O' (Finset.subset_union_right.trans hO')).trans hcost₃⟩

end ChaosF.Proofs
