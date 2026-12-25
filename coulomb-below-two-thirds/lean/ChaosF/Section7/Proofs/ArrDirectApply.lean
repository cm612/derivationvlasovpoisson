module

public import ChaosF.Section7.Proofs.ArrDirectBound
public import ChaosF.Section7.Proofs.ArrDirectClass
public import ChaosF.Section7.Proofs.ArrDirectSpeeds

/-! # Applying the direct classes to a retained list -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

theorem arr_direct_apply {N n : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {Z : Config N} {κ A B C M : ℝ} {O S : Finset (Fin N)}
    {X : (Fin (n+2) → Phase) → ℝ} {K : Finset arr_Scales}
    (hn : 2 ≤ N) (hκ : 0 ≤ κ) (hA : 0 < A) (hB : 0 < B) (hM : 0 ≤ M)
    (hg : arr_DGrid N F.E K) (hcard : (K.card:ℝ) ≤ B*logScale N^4)
    (hc : arr_DCount F L b Z O κ A X M K)
    (hs : ∀ i ∈ S, i ∉ O) (hd : dPlus L.I.h N ≤ (N:ℝ)^6)
    (hv : ∀ i ∈ S, ∀ j ∈ S, ∀ z,
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      spd F L b Z i j ∈ Icc (scBf N/2) (4*logScale N^2) ∧
      spd F L b Z i j ≤ 2*L.I.pu F.E b (Z i) (Z j))
    (hle : 512*A*B*logScale N^8 ≤ C) :
    arr_DBound F L b Z κ C S X M := by
  intro z hz U hu D hdeg
  let u (e : Fin (n+2) → Fin N) := spd F L b Z (e 0) (e 1)
  let r (e : Fin (n+2) → Fin N) := L.I.pr F.E b (Z (e 0)) (Z (e 1))
  let a (e : Fin (n+2) → Fin N) := L.I.pu F.E b (Z (e 0)) (Z (e 1))
  let v (e : Fin (n+2) → Fin N) := X fun i => Z (e i)
  have hspeed (e) (he : e ∈ U) := hv _ ((hu e he).2.1 0) _ ((hu e he).2.1 1)
    z (hu e he).2.2.1
  refine (arr_direct_sum hn hg hz (mul_nonneg hA.le (Nat.cast_nonneg D)) hM U u r v a
    (fun e he => (hspeed e he).1) (fun e he => ⟨(hu e he).2.2.2.1.1,
      (hu e he).2.2.2.1.2.trans hd⟩) (fun e he => (hu e he).2.2.2.2)
    (fun e he => (hspeed e he).2) ?_).trans ?_
  · intro p hp
    let R := U.filter fun i => arr_DBin p z (u i) (r i) (v i)
    have hsub : R ⊆ U := Finset.filter_subset _ _
    rw [mul_right_comm A]
    refine hc p hp R (fun e he i => hs _ ((hu e (hsub he)).2.1 i)) ?_ D
      (fun j => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg j))
    intro e he
    obtain ⟨hi,_,⟨hne,hsp,t,ht,hh⟩,_⟩ := hu e (hsub he)
    obtain ⟨hz',hu',hr',hv'⟩ := (Finset.mem_filter.mp he).2
    exact ⟨hi,⟨hne,hsp,t,ht,hh.trans (mul_le_mul_of_nonneg_left hz'.1 hκ)⟩,
      hu',hr'.1,hv'.1⟩
  calc
    _ ≤ B*logScale N^4 * (512*(A*D)*logScale N^4*M) := by gcongr
    _ = 512*A*B*logScale N^8*M*D := by ring
    _ ≤ _ := by gcongr

theorem arr_direct_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∃ m n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
          ∀ S : Finset (Fin N), (∀ i∈S, i ∉ O) → (∀ i∈S, ‖(Z i).2‖ ≤ logScale N^2) →
            arr_DBound F L b Z κ (A*logScale N^m) S X M := by
  obtain ⟨A,B,hA,hB,m,n₁,hc⟩ := arr_direct_class P hP Bs T pad Cf cf κ a hκ ha n
  obtain ⟨n₂,hspd⟩ := arr_direct_speeds P Bs T pad Cf cf κ
  refine ⟨A+512*A*B,by positivity,m+8,n₁+n₂,?_⟩
  intro F N L b hn h ho X M hx
  obtain ⟨G,hG,hgood⟩ := hc F N L b (by omega) h ho X M hx
  obtain ⟨hd,hv⟩ := hspd F N L b (by omega) h ho
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,K,hg,hcard,hcount⟩ := hgood Z hZ
  have hl := st_logScale_one h.two
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans ?_,?_⟩
  · have ha' : A ≤ A+512*A*B := le_add_of_nonneg_right (by positivity)
    gcongr
    omega
  intro S hs hspeed
  refine arr_direct_apply h.two hκ.le hA hB hx.1 hg hcard hcount hs hd
    (fun i hi j hj => hv Z i j (hspeed i hi) (hspeed j hj)) ?_
  have ha' : 512*A*B ≤ A+512*A*B := le_add_of_nonneg_left hA.le
  gcongr
  omega

end ChaosF.Proofs
