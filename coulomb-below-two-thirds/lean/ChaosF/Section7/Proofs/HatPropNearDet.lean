module

public import ChaosF.Section7.Proofs.W1NearSumAssembly

/-! # Deterministic reduction of the propagation-near sum for the actual translated predictor -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- Only the first visit moment and weighted tube fields enter propagation-near. -/
def w2NearVisit {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (Y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
    Uw F L b Z Y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j) ≤ Λ*(N*scTau N*z)

def w2NearWeighted {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (Y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (q : Phase) (r u t₁ t₂ : ℝ),
    F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂-t₁)*(1+‖q.2‖) ≤ scTau N →
    scRf N ≤ r → r/scTau N ≤ u →
    ∑ i ∈ S.filter (Hits F L b Z q r u t₁ t₂), ∑ j ∈ S.erase i,
      Ww F L b Z Y κ z (Icc L.I.b L.T') i j ≤
      Λ*(charge N/z^2+if r ≤ scTau N then N*scTau N^2*r^2*min 1 (u^4)
        else N*scTau N*r^3)

/-- The fine predicate used in the four-label near estimate. -/
def w2NearFine {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (S : Finset (Fin N)) (i j : Fin N) : Prop :=
  i ∈ S ∧ j ∈ S ∧ Fine F L back Z Y κ z (Icc L.I.b L.T') i j

theorem w2_near_fine_degree {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (κ z Λ : ℝ)
    (S₀ S S' : Finset (Fin N)) (hSS' : S ⊆ S')
    (hCo : F.Coarse (L.I.from' b) Z 20 Λ S')
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j) :
    (∀ i, (mkt_nf (w2NearFine F L b Z Y κ z S) S₀ i).card ≤ ⌈Λ⌉₊) ∧
    (∀ i, (mkt_nb (w2NearFine F L b Z Y κ z S) S₀ i).card ≤ ⌈Λ⌉₊) := by
  obtain ⟨hf,hb⟩ := mkt_R1_bd F (L.I.from' b) Z S' Λ hCo S₀
  refine w1_near_restrict_deg S₀ _ _ ⌈Λ⌉₊ (fun i j h => ?_) hf hb
  have hfine := h.2.2
  exact ⟨hSS' h.1,hAdj i h.1 j h.2.1 hfine⟩

noncomputable def w2NearClassQuad {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (S S₀ : Finset (Fin N)) (s κ z : ℝ) (c : Bool) (e : W1NearSumClass K) : Finset (Fin 4→Fin N) :=
  mkt_quad S S₀ (w2NearFine F L back Z Y κ z S) (fun _ _=>True) (w1NearClassPred F L back Z S₀ s c e)


set_option maxHeartbeats 800000 in
/-- Summing disjoint-vertex weighted terms by the two finite dyadic
indices (plus the deterministic far branch). The past price list
remains frozen throughout. -/
theorem w2_near_one_endpoint_sum {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (s κ z : ℝ) (c : Bool)
    (hR : 0<scRf N) (hR2 : scRf N≤2) (hτ : 0<scTau N) (hh : 0<L.I.h)
    (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N) (hz : 0<z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l)
    (hθ : ∀ i∈S,∀ k∈S,∃ e : Option (W1NearIndex K),
      w1NearMid F L back Z e i k ∧ Tw F L back Z (Icc F.α F.θ) i k≤512*w1NearMidPrice N K e)
    (hp : ∀ i∈S,∀ l∈S₀,Ne F L back Z S₀ i l→∃ f : W1NearIndex K,
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) i l) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L back Z Y κ z (Icc L.I.b L.T') i j*
      ∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
      ∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ (if c then k else i) l ≤
      ∑ e : W1NearSumClass K, (512*32)*(charge N/z^2)*w1NearMidPrice N K e.1*
        (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w2NearClassQuad F L back Z Y S S₀ s κ z c e).card := by
  let A := charge N/z^2
  let w := fun i j k l : Fin N=>A*Tw F L back Z (Icc F.α F.θ) i k*bn F L back Z S₀ (if c then k else i) l
  let W := fun e : W1NearSumClass K=>(512*32)*A*w1NearMidPrice N K e.1*(charge N/(w1NearV F L K e.2*w1NearW F L K e.2))
  have hA : 0≤A := by unfold A charge; positivity
  have hW : ∀ e : W1NearSumClass K,0≤W e := by
    intro e
    have hθ := w1_near_mid_price_nonneg N K e.1 hR hR2 hτ
    obtain ⟨hv,hw,_,_⟩ := w1_near_vw_valid F L e.2 hε hh hd
    unfold W
    have hq : 0≤charge N := by unfold charge; positivity
    positivity
  have hw : ∀ i j k l,0≤w i j k l := by
    intro i j k l
    exact mul_nonneg (mul_nonneg hA (pdo_Tw_nonneg F L back Z _ i k)) (hnon _ _)
  have H := mkt_weighted_quad S S₀ (w2NearFine F L back Z Y κ z S) (fun _ _=>True)
    (Finset.univ : Finset (W1NearSumClass K)) (w1NearClassPred F L back Z S₀ s c) w W (fun e _=>hW e) hw
    (fun i hi j hj k hk l hl _ _ _ _ _ _ hf _ hpos=>by
      have hreceiver : (if c then k else i)∈S := by cases c <;> simp_all
      have hne : Ne F L back Z S₀ (if c then k else i) l := by
        by_contra hn
        have hzero : bn F L back Z S₀ (if c then k else i) l=0 := if_neg hn
        unfold w at hpos
        rw [hzero,mul_zero] at hpos
        exact (lt_irrefl _ hpos)
      obtain ⟨f,hf'⟩ := hp _ hreceiver _ hl hne
      obtain ⟨e,he,hθ'⟩ := hθ i hi k hk
      refine ⟨(e,f),mem_univ _,⟨he,hf'⟩,?_⟩
      have hT := pdo_Tw_nonneg F L back Z (Icc F.α F.θ) i k
      have hM := w1_near_mid_price_nonneg N K e hR hR2 hτ
      have hpb := hnon (if c then k else i) l
      have hB := hf'.2.2.2
      unfold w W
      calc
        _ ≤ A*(512*w1NearMidPrice N K e)*((32*charge N/(w1NearV F L K f*w1NearW F L K f))) := by gcongr
        _ = _ := by ring)
  refine le_trans ?_ H
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_erase.mp hj).2
  unfold Ww w2NearFine
  by_cases hf : Fine F L back Z Y κ z (Icc L.I.b L.T') i j
  · simp only [hf,hi,hj',true_and,ite_true,Finset.filter_true,w,A]
    simp only [Finset.mul_sum,mul_assoc]
  · simp [hf]


noncomputable def w2NearSum {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (S S₀ : Finset (Fin N)) (κ z : ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,Ww F L back Z Y κ z (Icc L.I.b L.T') i j*
      ∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
      ∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l)


set_option maxHeartbeats 750000 in
theorem w2_near_sum_of_classes {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos) (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (s κ z : ℝ) (D : ℕ)
    (hR : 0<scRf N) (hR2 : scRf N≤2) (hτ : 0<scTau N) (hh : 0<L.I.h)
    (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N) (hz : 0<z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l)
    (hθ : ∀ i∈S,∀ k∈S,∃ e : Option (W1NearIndex K),
      w1NearMid F L back Z e i k ∧ Tw F L back Z (Icc F.α F.θ) i k≤512*w1NearMidPrice N K e)
    (hp : ∀ i∈S,∀ l∈S₀,Ne F L back Z S₀ i l→∃ f : W1NearIndex K,
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) i l)
    (hclass : ∀ c : Bool,∀ e : W1NearSumClass K,
      (charge N/z^2)*w1NearMidPrice N K e.1*
        (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w2NearClassQuad F L back Z Y S S₀ s κ z c e).card≤
        32*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq)) :
    w2NearSum F L back Z Y S S₀ κ z≤
      1048576*(Fintype.card (W1NearSumClass K):ℝ)*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  have hbound (c : Bool) := (w2_near_one_endpoint_sum F L back Z Y S S₀ hS s κ z c hR hR2 hτ hh hd hε hz hnon hθ hp).trans
    (Finset.sum_le_sum fun e _=>by
      have H := mul_le_mul_of_nonneg_left (hclass c e) (by norm_num : (0:ℝ)≤512*32)
      convert H using 1 <;> ring)
  have h₀ := hbound false
  have h₂ := hbound true
  simp only [Bool.false_eq_true,if_false,if_true] at h₀ h₂
  unfold w2NearSum
  simp only [Finset.sum_add_distrib,mul_add] 
  refine (add_le_add h₀ h₂).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem w2_near_shell_compare {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (S S₀ : Finset (Fin N)) (κ z z' : ℝ) (hκ : 0≤κ)
    (hz : 0<z) (hzz : z≤z') (hz'z : z'≤2*z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l) :
    w2NearSum F L back Z Y S S₀ κ z≤4*w2NearSum F L back Z Y S S₀ κ z' := by
  let X := fun i j=>∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
        ∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l)
  have hX (i j : Fin N) : 0≤X i j := sum_nonneg fun k _=>
    mul_nonneg (pdo_Tw_nonneg F L back Z _ i k) (sum_nonneg fun l _=>add_nonneg (hnon _ _) (hnon _ _))
  have H := w1_near_shell_sum F L back Z κ hκ Y z z' hz (Icc L.I.b L.T') hzz hz'z S X hX
  refine H.trans_eq ?_
  unfold w2NearSum
  change _=4*∑ i∈S,∑ j∈S.erase i,Ww F L back Z Y κ z' (Icc L.I.b L.T') i j*X i j
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  unfold Ww
  split_ifs <;> ring


/-- The visit theorem controls U/min(1,speed). Converting to W does
not lose the z factor or impose a speed assumption on absent pairs. -/
theorem w2_near_visit_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : w2NearVisit F L b Z Y κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L b Z Y κ z (Icc L.I.b L.T') i j≤
      Λ*((N:ℝ)*scTau N) := by
  have hq : 0≤charge N := by unfold charge; positivity
  have hPt (i j : Fin N) : z*Ww F L b Z Y κ z (Icc L.I.b L.T') i j≤
      Uw F L b Z Y κ z (Icc L.I.b L.T') i j / min 1 (spd F L b Z i j) := by
    unfold Ww Uw
    split_ifs with h
    · have hpos : 0<spd F L b Z i j := (by linarith [h.2.1] : 0<spd F L b Z i j)
      have hmin : 0<min 1 (spd F L b Z i j) := lt_min (by norm_num) hpos
      have he : z*(charge N/z^2)=charge N/z := by field_simp
      rw [he]
      exact (le_div_iff₀ hmin).mpr (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    · simp
  apply le_of_mul_le_mul_left _ hz0
  simp only [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hPt i j).trans
    ((hV z hz).trans_eq (by ring))

/-- Equivalent fine-edge cardinal bound; each ordered edge has the
exact constant weight q/z². -/
theorem w2_near_visit_card {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)
    (κ Λ : ℝ) (S : Finset (Fin N))
    (hV : w2NearVisit F L b Z Y κ Λ S)
    (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (hz0 : 0<z) (hspd : 0<scBf N)
    (hN : 0<N) :
    (((S.product S).filter fun e=>Fine F L b Z Y κ z (Icc L.I.b L.T') e.1 e.2).card:ℝ)≤
      Λ*((N:ℝ)*(N*scTau N*z^2)) := by
  let p := fun i j=>Fine F L b Z Y κ z (Icc L.I.b L.T') i j
  have hdiag i : ¬p i i := fun h=>h.1 rfl
  let w := charge N/z^2
  have hq : 0<charge N := inv_pos.mpr (by exact_mod_cast hN)
  have hw : 0<w := div_pos hq (pow_pos hz0 _)
  have he (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,(if p i j then w else 0) =
      ∑ j∈S,(if p i j then w else 0) := by
    have H := Finset.sum_erase_add S (fun j=>if p i j then w else 0) hi
    simpa only [ite_eq_right (hdiag i),add_zero] using H
  have hEq : ∑ i∈S,∑ j∈S.erase i,Ww F L b Z Y κ z (Icc L.I.b L.T') i j =
      (((S.product S).filter fun e=>p e.1 e.2).card:ℝ)*w := by
    change ∑ i∈S,∑ j∈S.erase i,(if p i j then w else 0)=_
    calc
      _ = ∑ i∈S,∑ j∈S,(if p i j then w else 0) := Finset.sum_congr rfl he
      _ = ∑ e∈S.product S,(if p e.1 e.2 then w else 0) :=
        (Finset.sum_product S S (fun e : Fin N×Fin N=>if p e.1 e.2 then w else 0)).symm
      _ = _ := by rw [←Finset.sum_filter]; simp
  have H := w2_near_visit_sum F L b Z Y κ Λ S hV z hz hz0 hspd
  rw [hEq] at H
  apply le_of_mul_le_mul_right _ hw
  exact H.trans_eq (by unfold w charge; field_simp <;> ring)


end ChaosF.Proofs
