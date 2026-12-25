module

public import ChaosF.Section7.Proofs.HatPropNearDet
public import ChaosF.Section7.Proofs.W1NearTubeApply
public import ChaosF.Section7.Proofs.HatTestsTubeWeight

/-! # Translated tree and window pricing on the same frozen source list -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- All per-class tests on a common retained catalogue. For configurations
outside the exceptional labels the past edge is still on S₀. -/
structure W2NearEvent {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos) (K : ℕ) (s κ A : ℝ) (O : Finset (Fin N)) : Prop where
  cat : ∀ e f : W1NearIndex K,∀ W : arr_Window,W.Valid F N→
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    (((Finset.univ\O).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
      A*(1+N*arr_tube_vol N y u) ∧
    ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
      (∀ j,arr_Window.Bounded N (Z (M j 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M j 0)) ∧
        w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z (M j 0)) (Z (M j 1)) ∧ ∀ i,M j i∉O)→
      (k:ℝ)≤A*(1+(N:ℝ)^2*arr_tube_vol N y u*L.I.h*v^2*(w*min 1 (w^3)))
  tree : ∀ e f : W1NearIndex K,∀ c : Fin 4,c=0∨c=2→
    ∀ z∈shells F.E N,∀ S : Finset (Fin 4→Fin N),
    (∀ x∈S,∀ i,x i∉O)→
    (∀ x∈S,Function.Injective x ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
      w1NearTreeQ F N (L.I.from' back) s (s+L.I.h) (w1NearY N K e) (w1NearU N K e) (w1NearV F L K f) (w1NearW F L K f) c (fun k=>Z (x k)))→
    ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
    (S.card:ℝ)≤A*((N:ℝ)^4*(scTau N*z^2)*
        (scTau N*(w1NearY N K e)^2*(w1NearU N K e*min 1 (w1NearU N K e^3)))*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D
  triple : ∀ f : W1NearIndex K,∀ z∈shells F.E N,∀ S : Finset (Fin 3→Fin N),
    (∀ x∈S,∀ i,x i∉O)→
    (∀ x∈S,Function.Injective x ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
      w1NearTripleQ F N (L.I.from' back) s (s+L.I.h) (w1NearV F L K f) (w1NearW F L K f) (fun k=>Z (x k)))→
    ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
    (S.card:ℝ)≤A*((N:ℝ)^3*(scTau N*z^2)*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D


/-- Applying the common tree event to the actual retained/frozen
quadruples. Every coordinate avoids O because a past edge from a
retained receiver avoids O at its other endpoint. -/
theorem w2_near_tree_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos) (s κ A z : ℝ) (O S S₀ : Finset (Fin N))
    (E : W2NearEvent F L back Z Yhat K s κ A O)
    (hS : S⊆S₀) (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hLen : F.θ-F.α≤scTau N)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (e f : W1NearIndex K) (c : Fin 4) (hc : c=0∨c=2) (hz : z∈shells F.E N)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      w2NearFine F L back Z Yhat κ z S (x 0) (x 1) ∧
      w1NearHit F L back Z (w1NearY N K e) (w1NearU N K e) (x 0) (x 2) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x c) (x 3))
    (D : ℕ) (hdeg : ∀ k,(𝒮.filter fun x=>∃ i,x i=k).card≤D) :
    (𝒮.card:ℝ)≤A*((N:ℝ)^4*(scTau N*z^2)*
        (scTau N*(w1NearY N K e)^2*(w1NearU N K e*min 1 (w1NearU N K e^3)))*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D := by
  refine E.tree e f c hc z hz 𝒮 ?_ ?_ D hdeg
  · intro x hx i
    obtain ⟨hinj,h₀,h₁,h₂,h₃,hf,hH,hQ⟩ := h𝒮 x hx
    have hxc : x c∈S := by rcases hc with rfl|rfl <;> assumption
    fin_cases i
    · exact hD _ h₀
    · exact hD _ h₁
    · exact hD _ h₂
    · exact hPD _ hxc _ hQ.1
  · intro x hx
    obtain ⟨hinj,h₀,h₁,h₂,h₃,hf,hH,hQ⟩ := h𝒮 x hx
    obtain ⟨t,ht,hxpos,hvel⟩ := hH
    refine ⟨hinj,hf.2.2,?_ ,⟨t,⟨ht.1,by linarith [ht.2,hLen]⟩,hxpos,hvel⟩,hQ.2.1⟩
    · intro j
      fin_cases j
      · exact hSpeed _ (hS h₀)
      · exact hSpeed _ (hS h₁)
      · exact hSpeed _ (hS h₂)
      · exact hSpeed _ h₃


/-- Shared receiver triple projected from any quadruple set, also
valid in the far derivative branch where no middle visit is imposed. -/
theorem w2_near_triple_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos) (s κ A z : ℝ) (O S S₀ : Finset (Fin N))
    (E : W2NearEvent F L back Z Yhat K s κ A O)
    (hS : S⊆S₀) (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (hSpeed : ∀ i∈S₀,‖(Z i).2‖≤logScale N^2)
    (f : W1NearIndex K) (hz : z∈shells F.E N)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,Function.Injective x ∧ x 0∈S ∧ x 1∈S ∧ x 3∈S₀ ∧
      w2NearFine F L back Z Yhat κ z S (x 0) (x 1) ∧
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) (x 0) (x 3))
    (D : ℕ) (hdeg : ∀ k,((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).filter fun x=>∃ i,x i=k).card≤D) :
    ((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).card:ℝ)≤A*((N:ℝ)^3*(scTau N*z^2)*
        (L.I.h*(w1NearV F L K f)^2*(w1NearW F L K f*min 1 (w1NearW F L K f^3))))*D := by
  refine E.triple f z hz _ ?_ ?_ D hdeg
  · intro x hx i
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,h₀,h₁,h₃,hf,hQ⟩ := h𝒮 t ht
    fin_cases i
    · exact hD _ h₀
    · exact hD _ h₁
    · exact hPD _ h₀ _ hQ.1
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi,h₀,h₁,h₃,hf,hQ⟩ := h𝒮 t ht
    refine ⟨?_ ,hf.2.2,?_ ,hQ.2.1⟩
    · have hg : Function.Injective (![0,1,3] : Fin 3→Fin 4) := by decide
      have heq : (![t 0,t 1,t 3] : Fin 3→Fin N)=t ∘ (![0,1,3] : Fin 3→Fin 4) := by
        funext i
        fin_cases i <;> rfl
      rw [heq]
      exact hi.comp hg
    · intro i
      fin_cases i
      · exact hSpeed _ (hS h₀)
      · exact hSpeed _ (hS h₁)
      · exact hSpeed _ h₃


theorem w2_near_full_tube_counts {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S D : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉D) (hPastD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉D)
    (Λ : ℝ) (hΛ : 0≤Λ)
    (hdeg : ∀ i∈S₀,(((S₀.erase i).filter (fun j=>L.I.near F.E back (Z i) (Z j))).card:ℝ)≤Λ)
    (κ z y u v w a b C : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hy : scRf N≤y) (hyu : y/scTau N≤u) (hC : 0≤C)
    (hT : w2NearWeighted F L back Z Yhat κ Λ S)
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
    ((((S ×ˢ S).filter fun e=>w1NearHit F L back Z y u e.1 k ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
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
      (((S ×ˢ S).filter fun e=>B j e.1 ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
        Λ*(1+Y*m_z) := by
    obtain ⟨hw,hl,hlt,hr⟩ := (hW j).2
    have hwindow := hT z hz (Z k) y u (W j).l (W j).r hw hl hlt (by rw [←(hW j).1]; exact hr) hy hyu
    have H := hat_tests_tube_weights F L back Z Yhat S κ z (B j)
    have hEq : (S ×ˢ S).filter (fun e=>B j e.1 ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2)=
        ((S.filter (B j)) ×ˢ S).filter (fun e=>Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext ⟨i,l⟩
      simp only [Finset.mem_filter,Finset.mem_product]
      tauto
    rw [hEq]
    have hq : 0<charge N := inv_pos.mpr (by exact_mod_cast (show 0<N by have := hF.two; omega))
    apply le_of_mul_le_mul_right _ (div_pos hq (pow_pos hz₀ 2))
    change ((((S.filter (B j)) ×ˢ S).filter (fun e=>Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2)).card:ℝ)*(charge N/z^2)≤_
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
  · let P := (S ×ˢ S).filter fun e=>Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2
    have Hp := w1_near_full_count P (fun j e=>B j e.1) (fun e=>w1NearHit F L back Z y u e.1 k)
      (Λ*(1+Y*m_z)) (by positivity) (fun e _=>hcov e.1) (fun j=>by
        have he : P.filter (fun e=>B j e.1)=(S ×ˢ S).filter (fun e=>B j e.1 ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2) := by
          ext e; simp only [P,Finset.mem_filter]; tauto
        rw [he]; exact h3 j)
    have he : P.filter (fun e=>w1NearHit F L back Z y u e.1 k)=(S ×ˢ S).filter (fun e=>w1NearHit F L back Z y u e.1 k ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext e; simp only [P,Finset.mem_filter]; tauto
    rw [he] at Hp
    exact Hp.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring))


set_option maxHeartbeats 750000 in
theorem w2_near_tube_apply {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Yhat : Fin N → Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (S₀ S O : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (κ z s A : ℝ) (hA : 0≤A) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz₀ : 0<z)
    (hT : w2NearWeighted F L back Z Yhat κ Λ S)
    (E : W2NearEvent F L back Z Yhat K s κ A O)
    (hτ : 0<scTau N) (hR : 0<scRf N) (hR2 : scRf N≤2)
    (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N)
    (e f : W1NearIndex K) :
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    let H := w1NearHit F L back Z y u
    let R := w2NearFine F L back Z Yhat κ z S
    let Q := w1NearPastRel F L back Z S₀ s v w
    let Y := (N:ℝ)*arr_tube_vol N y u
    let m := (N:ℝ)*scTau N*z^2
    let lam := (N:ℝ)*L.I.h*v^2*(w*min 1 (w^3))
    let C := 12*logScale N^2*(1+A)*(1+Λ)
    (∀ i∈S,((S.filter (H i)).card:ℝ)≤C*(1+Y)) ∧
    (∀ i∈S,(((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2).card:ℝ)≤C*(1+Y*lam)) ∧
    (∀ k∈S,(((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card:ℝ)≤C*(1+Y*m)) := by
  intro y u v w H R Q Y m lam C
  obtain ⟨hy,hy2,hu,hyu,_⟩ := w1_near_yu_valid e hR hR2 hτ
  obtain ⟨hv,hw,_,hvw⟩ := w1_near_vw_valid F L f hε hh hd
  have hY : 0≤Y := mul_nonneg (Nat.cast_nonneg _) (arr_tube_vol_nonneg (hR.le.trans hy) _)
  have hm : 0≤m := by unfold m; positivity
  have hlam : 0≤lam := by unfold lam v w; positivity
  have hcat : ∀ W : arr_Window,W.Valid F N→
      (((Finset.univ\O).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
        A*(1+N*arr_tube_vol N y u) ∧
      ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
        (∀ j,arr_Window.Bounded N (Z (M j 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M j 0)) ∧
          w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z (M j 0)) (Z (M j 1)) ∧ ∀ i,M j i∉O)→
        (k:ℝ)≤A*(1+(N:ℝ)^2*arr_tube_vol N y u*(s+L.I.h-s)*v^2*(w*min 1 (w^3))) := by
    rw [show s+L.I.h-s=L.I.h by ring]
    exact E.cat e f
  have hvw' : v≤(s+L.I.h-s)*w := by rw [show s+L.I.h-s=L.I.h by ring]; exact hvw
  have hcounts (k : Fin N) (hk : k∈S) := w2_near_full_tube_counts F L back Z Yhat P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD
    Λ hΛ hPr.degree κ z y u v w s (s+L.I.h) A hz hz₀ hy ((div_le_iff₀ hτ).mpr (by nlinarith only [hyu])) hA
    hT hcat Q (fun i j h=>⟨h.1,h.2.1⟩) hv hw (by linarith) k hk
  have hsimp : s+L.I.h-s=L.I.h := by ring
  have hsym (i k : Fin N) : H i k↔H k i := ⟨w1_near_hit_symm F L back Z y u i k,w1_near_hit_symm F L back Z y u k i⟩
  have hC₁ : 3*logScale N^2*A≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,
      mul_nonneg (sq_nonneg (logScale N)) (mul_nonneg hA hΛ),sq_nonneg (logScale N)]
  have hC₂ : 12*logScale N^2*A*Λ≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,sq_nonneg (logScale N)]
  have hC₃ : 3*logScale N^2*Λ≤C := by
    unfold C
    nlinarith only [mul_nonneg (sq_nonneg (logScale N)) hA,
      mul_nonneg (sq_nonneg (logScale N)) hΛ,
      mul_nonneg (sq_nonneg (logScale N)) (mul_nonneg hA hΛ),sq_nonneg (logScale N)]
  refine ⟨?_ ,?_ ,?_⟩
  · intro i hi
    have hh := (hcounts i hi).1
    have he : S.filter (H i)=S.filter (fun j=>H j i) := by ext j; simp only [mem_filter]; exact and_congr_right (fun _=>hsym _ _)
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  · intro i hi
    have hh := (hcounts i hi).2.1
    rw [hsimp] at hh
    have he : ((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2)=
        ((S.product S₀).filter fun e=>H e.1 i ∧ Q e.1 e.2) := by
      ext e
      simp only [mem_filter]
      exact and_congr_right (fun _=>and_congr_left' (hsym _ _))
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  · intro k hk
    have hh := (hcounts k hk).2.2
    have he : ((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2)=
        ((S.product S).filter fun e=>H e.1 k ∧ Fine F L back Z Yhat κ z (Icc L.I.b L.T') e.1 e.2) := by
      ext e
      simp [R,w2NearFine]
      tauto
    rw [he]
    exact hh.trans (mul_le_mul_of_nonneg_right hC₃ (by positivity))


end ChaosF.Proofs
