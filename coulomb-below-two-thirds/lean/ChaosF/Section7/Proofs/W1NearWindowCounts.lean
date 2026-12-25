module
public import ChaosF.Section7.Proofs.W1NearWindows
public import ChaosF.Section7.Proofs.W1NearCatalogue
public import ChaosF.Section7.Proofs.W1NearMatchCount
public import ChaosF.Section7.Proofs.ArrTubeWeights

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Visit throughout the full averaging interval to another mark. -/
def w1NearHit {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y u : ℝ) (i k : Fin N) : Prop :=
  Hits F L back Z (Z k) y u F.α F.θ i

theorem w1_near_hit_symm {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y u : ℝ) (i k : Fin N) : w1NearHit F L back Z y u i k→w1NearHit F L back Z y u k i := by
  rintro ⟨t,ht,hx,hv⟩
  exact ⟨t,ht,by simpa only [Pred.path, norm_sub_rev] using hx,by simpa only [Pred.path, norm_sub_rev] using hv⟩

/-- A finite union over logarithmically many windows gives the whole
interval counts, with the marks and the predicates unaltered. -/
theorem w1_near_full_count {ι : Type*} [DecidableEq ι] {K : ℕ} (A : Finset ι)
    (B : Fin K→ι→Prop) (H : ι→Prop) (C : ℝ) (hC : 0≤C)
    (hcover : ∀ x∈A,H x→∃ k,B k x)
    (hbound : ∀ k,((A.filter (B k)).card:ℝ)≤C) :
    ((A.filter H).card:ℝ)≤K*C := by
  have hsub : A.filter H⊆(Finset.univ : Finset (Fin K)).biUnion (fun k=>A.filter (B k)) := by
    intro x hx
    obtain ⟨hx',hH⟩ := Finset.mem_filter.mp hx
    obtain ⟨k,hk⟩ := hcover x hx' hH
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx',hk⟩⟩
  calc
    _ ≤ ∑ k : Fin K,((A.filter (B k)).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin K,C := Finset.sum_le_sum fun k _=>hbound k
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 750000 in
/-- Ordinary, past-edge, and fine-pair populations on each full
derivative tube, for the very same retained receiver set. -/
theorem w1_near_full_tube_counts {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S D : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉D) (hPastD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉D)
    (Λ : ℝ) (hΛ : 0≤Λ)
    (hdeg : ∀ i∈S₀,(((S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j))).card:ℝ)≤Λ)
    (κ z y u v w a b C : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hy : scRf N≤y) (hyu : y/scTau N≤u) (hC : 0≤C)
    (hT : Tubes F L back Z (ypos F L back Z) κ Λ S)
    (hcat : ∀ W : arr_Window,W.Valid F N→
      (((Finset.univ\D).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
        C*(1+N*arr_tube_vol N y u) ∧
      ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
        (∀ e,arr_Window.Bounded N (Z (M e 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M e 0)) ∧
          w1NearPast F (L.I.from' back) a b v w (Z (M e 0)) (Z (M e 1)) ∧ ∀ i,M e i∉D)→
        (k:ℝ)≤C*(1+(N:ℝ)^2*arr_tube_vol N y u*(b-a)*v^2*(w*min 1 (w^3))))
    (Q : Fin N→Fin N→Prop) (hQ : ∀ i l,Q i l→Ne F L back Z S₀ i l ∧
      w1NearPast F (L.I.from' back) a b v w (Z i) (Z l))
    (hvv : 0<v) (hww : 0<w) (hab : a≤b)
    (k : Fin N) (hk : k∈S) :
    let lam := (N:ℝ)*(b-a)*v^2*(w*min 1 (w^3))
    let Y := (N:ℝ)*arr_tube_vol N y u
    let m_z := (N:ℝ)*scTau N*z^2
    (((S.filter fun i=>w1NearHit F L back Z y u i k).card:ℝ)≤3*logScale N^2*C*(1+Y)) ∧
    ((((S.product S₀).filter fun e=>w1NearHit F L back Z y u e.1 k ∧ Q e.1 e.2).card:ℝ)≤
      12*logScale N^2*C*Λ*(1+Y*lam)) ∧
    ((((S ×ˢ S).filter fun e=>w1NearHit F L back Z y u e.1 k ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
      3*logScale N^2*Λ*(1+Y*m_z)) := by
  intro lam Y m_z
  obtain ⟨K,hK,W,hW,hcover⟩ := w1_near_windows F (L.I.from' back) P Bs T pad Cf cf hF (Z k) (hBound k hk).2
  let B := fun j : Fin K=>fun i=>Hits F L back Z (Z k) y u (W j).l (W j).r i
  have hB (j : Fin K) (i : Fin N) : B j i↔(W j).Hit F.E (L.I.from' back) y u (Z i) := by
    unfold B Hits arr_Window.Hit
    rw [(hW j).1]
    rfl
  have hcov (i : Fin N) (hi : w1NearHit F L back Z y u i k) : ∃ j,B j i := by
    obtain ⟨t,ht,hx,hv⟩ := hi
    obtain ⟨j,hj⟩ := hcover t ht
    exact ⟨j,t,hj,hx,hv⟩
  have hY : 0≤Y := mul_nonneg (Nat.cast_nonneg _) (arr_tube_vol_nonneg ((Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0≤scRf N).trans hy) u)
  have hlam : 0≤lam := by
    have hab' : 0≤b-a := sub_nonneg.mpr hab
    unfold lam; positivity
  have hmz : 0≤m_z := by unfold m_z scTau powScale; positivity
  have hLog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have h1 (j : Fin K) : ((S.filter (B j)).card:ℝ)≤C*(1+Y) := by
    have hsub : S.filter (B j)⊆(Finset.univ\D).filter fun i=>arr_Window.Bounded N (Z i) ∧ (W j).Hit F.E (L.I.from' back) y u (Z i) := by
      intro i hi
      obtain ⟨hiS,hiB⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hD i hiS⟩,hBound i hiS,(hB j i).mp hiB⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((S.filter (B j)).card:ℝ)≤_).trans (hcat (W j) (hW j).2).1
  have h2 (j : Fin K) :
      ((((S.product S₀).filter fun e=>B j e.1 ∧ Q e.1 e.2).card:ℝ))≤4*C*Λ*(1+Y*lam) := by
    let R := fun i l=>i∈S ∧ l∈S₀ ∧ B j i ∧ Q i l
    have hR (i l : Fin N) (h : R i l) : Ne F L back Z S₀ i l := (hQ i l h.2.2.2).1
    have hm (n : ℕ) (M : Fin n→Fin 2→Fin N) (hI : Function.Injective (Function.uncurry M))
        (hM : ∀ e,R (M e 0) (M e 1)) : (n:ℝ)≤C*(1+Y*lam) := by
      have H := (hcat (W j) (hW j).2).2 n M hI (fun e=>by
        obtain ⟨hi,hl,hb,hq⟩ := hM e
        refine ⟨hBound _ hi,(hB j _).mp hb,(hQ _ _ hq).2,?_⟩
        intro q
        fin_cases q
        · exact hD _ hi
        · exact hPastD _ hi _ (hQ _ _ hq).1)
      unfold Y lam
      convert H using 1 <;> ring
    have H := w1_near_past_pair_count F L back Z S₀ R Λ (C*(1+Y*lam)) hΛ (by positivity) hdeg hR hm
    have he : ((Finset.univ : Finset (Fin N×Fin N)).filter (fun e=>R e.1 e.2))=
        (S.product S₀).filter (fun e=>B j e.1 ∧ Q e.1 e.2) := by ext e; simp [R,Finset.mem_product,and_assoc]
    have H' : (((Finset.univ : Finset (Fin N×Fin N)).filter (fun e=>R e.1 e.2)).card:ℝ)≤4*(C*(1+Y*lam))*Λ := by
      convert H using 2 <;> first | rfl | apply Finset.filter_congr_decidable | congr
    rw [he] at H'
    exact H'.trans_eq (by ring)
  have h3 (j : Fin K) :
      (((S ×ˢ S).filter fun e=>B j e.1 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
        Λ*(1+Y*m_z) := by
    obtain ⟨hw,hl,hlt,hr⟩ := (hW j).2
    have hwindow := hT.weighted z hz (Z k) y u (W j).l (W j).r hw hl hlt (by rw [←(hW j).1]; exact hr) hy hyu
    have H := arr_tube_weights F L back Z S κ z (B j)
    have hEq : (S ×ˢ S).filter (fun e=>B j e.1 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2)=
        ((S.filter (B j)) ×ˢ S).filter (fun e=>Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext ⟨i,l⟩
      simp only [Finset.mem_filter,Finset.mem_product]
      tauto
    rw [hEq]
    have hq : 0<charge N := inv_pos.mpr (by exact_mod_cast (show 0<N by have := hF.two; omega))
    apply le_of_mul_le_mul_right _ (div_pos hq (pow_pos hz₀ 2))
    change ((((S.filter (B j)) ×ˢ S).filter (fun e=>Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2)).card:ℝ)*(charge N/z^2)≤_
    rw [←H]
    refine hwindow.trans_eq ?_
    unfold Y m_z arr_tube_vol charge
    split_ifs <;> field_simp <;> ring
  refine ⟨?_ ,?_ ,?_⟩
  · exact (w1_near_full_count S B (fun i=>w1NearHit F L back Z y u i k) _ (by positivity)
      (fun i _=>hcov i) h1).trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring))
  · let P := (S.product S₀).filter fun e=>Q e.1 e.2
    have Hp := w1_near_full_count P (fun j e=>B j e.1) (fun e=>w1NearHit F L back Z y u e.1 k)
      (4*C*Λ*(1+Y*lam)) (by positivity) (fun e _=>hcov e.1) (fun j=>by
        have he : P.filter (fun e=>B j e.1)=(S.product S₀).filter (fun e=>B j e.1 ∧ Q e.1 e.2) := by
          ext e; simp only [P,Finset.mem_filter]; tauto
        rw [he]; exact h2 j)
    have he : P.filter (fun e=>w1NearHit F L back Z y u e.1 k)=(S.product S₀).filter (fun e=>w1NearHit F L back Z y u e.1 k ∧ Q e.1 e.2) := by
      ext e; simp only [P,Finset.mem_filter]; tauto
    rw [he] at Hp
    exact Hp.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring))
  · let P := (S ×ˢ S).filter fun e=>Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2
    have Hp := w1_near_full_count P (fun j e=>B j e.1) (fun e=>w1NearHit F L back Z y u e.1 k)
      (Λ*(1+Y*m_z)) (by positivity) (fun e _=>hcov e.1) (fun j=>by
        have he : P.filter (fun e=>B j e.1)=(S ×ˢ S).filter (fun e=>B j e.1 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2) := by
          ext e; simp only [P,Finset.mem_filter]; tauto
        rw [he]; exact h3 j)
    have he : P.filter (fun e=>w1NearHit F L back Z y u e.1 k)=(S ×ˢ S).filter (fun e=>w1NearHit F L back Z y u e.1 k ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext e; simp only [P,Finset.mem_filter]; tauto
    rw [he] at Hp
    exact Hp.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring))

end ChaosF.Proofs
