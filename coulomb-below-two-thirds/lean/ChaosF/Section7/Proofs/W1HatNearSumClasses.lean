module
public import ChaosF.Section7.Proofs.W1HatNearRelations
public import ChaosF.Section7.Proofs.W1HatWindowCounts
public import ChaosF.Section7.Proofs.MktFourA
public import ChaosF.Section7.Proofs.PdoA
public import ChaosF.Section7.Proofs.W1NearSumClasses

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical


noncomputable def w1HatNearClassQuad {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (S S₀ : Finset (Fin N)) (s κ z : ℝ) (c : Bool) (e : W1NearSumClass K) : Finset (Fin 4→Fin N) :=
  mkt_quad S S₀ (w1HatNearFine F L back Z PredY κ z S) (fun _ _=>True) (w1NearClassPred F L back Z S₀ s c e)

set_option maxHeartbeats 800000 in
/-- Summing disjoint-vertex weighted terms by the two finite dyadic
indices (plus the deterministic far branch). The past price list
remains frozen throughout. -/
theorem w1_hat_one_endpoint_sum {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (S S₀ : Finset (Fin N)) (hS : S⊆S₀) (s κ z : ℝ) (c : Bool)
    (hR : 0<scRf N) (hR2 : scRf N≤2) (hτ : 0<scTau N) (hh : 0<L.I.h)
    (hd : 0<dPlus L.I.h N) (hε : 0<F.E.ε N) (hz : 0<z)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l)
    (hθ : ∀ i∈S,∀ k∈S,∃ e : Option (W1NearIndex K),
      w1NearMid F L back Z e i k ∧ Tw F L back Z (Icc F.α F.θ) i k≤512*w1NearMidPrice N K e)
    (hp : ∀ i∈S,∀ l∈S₀,Ne F L back Z S₀ i l→∃ f : W1NearIndex K,
      w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) i l) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L back Z PredY κ z (Icc L.I.b L.T') i j*
      ∑ k∈((S.erase i).erase j),Tw F L back Z (Icc F.α F.θ) i k*
      ∑ l∈((S₀.erase i).erase j).erase k,bn F L back Z S₀ (if c then k else i) l ≤
      ∑ e : W1NearSumClass K, (512*32)*(charge N/z^2)*w1NearMidPrice N K e.1*
        (charge N/(w1NearV F L K e.2*w1NearW F L K e.2))*(w1HatNearClassQuad F L back Z PredY S S₀ s κ z c e).card := by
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
  have H := mkt_weighted_quad S S₀ (w1HatNearFine F L back Z PredY κ z S) (fun _ _=>True)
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
  unfold Ww w1HatNearFine
  by_cases hf : Fine F L back Z PredY κ z (Icc L.I.b L.T') i j
  · simp only [hf,hi,hj',true_and,ite_true,Finset.filter_true,w,A]
    simp only [Finset.mul_sum,mul_assoc]
  · simp [hf]

end ChaosF.Proofs
