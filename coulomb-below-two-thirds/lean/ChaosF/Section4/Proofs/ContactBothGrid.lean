module
public import ChaosF.Section4.Proofs.FdiffInnerGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Lift any fixed-time test to both endpoints of the possibly shortened
inner steps at all observation times. -/
theorem contact_both_grid (T pad Cf cf a : ℝ) (ha : 0<a)
    (Q : ∀ N : ℕ,Config N→Prop) (n₁ : ℕ)
    (hfixed : ∀ f,ChaosData T pad Cf cf f →∀ N≥n₁,2≤N →∀ t∈Icc 0 T,
      ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw f t N) G ∧ ∀ Z∈G,Q N Z) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      Tested (N:=N) E a 16 fun Z te=>∀ j<nSteps (innerLen T N) te,∀ back : Bool,
        Q N (Z ((fdiffCanon T N te j).from' back)) := by
  by_cases hT : 0<T
  swap
  · exact ⟨0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge T
  obtain ⟨n₄,hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨max 3 (max n₁ (max n₂ (max n₃ n₄))),?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₃.trans (by exact_mod_cast (show n₃≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let K := fdiffInnerGrid T N
  let t := fun k : (ℝ×ℕ)×Bool=>(fdiffCanon T N k.1.1 k.1.2).from' k.2
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : t k∈Icc 0 E.T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    have htime := fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
    unfold t Step.from'
    split
    · exact ⟨htime.start.trans htime.order,htime.stop.trans_eq hET.symm⟩
    · exact ⟨htime.start,(htime.order.trans htime.stop).trans_eq hET.symm⟩
  have htest (k : (ℝ×ℕ)×Bool) (hk : k∈K) := hfixed E.f (hET ▸ hE.data) N (by omega) hN2 (t k) (hET ▸ htK k hk)
  let G := fun k=>if hk : k∈K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G; rw [dif_pos hk]; exact (Classical.choose_spec (htest k hk)).1
  obtain ⟨S,G',hS,hGtest,hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1) (hpow N (by omega) hN2) htK hG
  refine ⟨S,G',hS,hGtest,?_⟩
  intro te hte Z hZ hpass j hj back
  let k := ((te,j),back)
  have hk : k∈K := fdiff_inner_grid_mem T hN2 hT hlen0 te (hET ▸ hte) j hj back
  have hle : t k≤te := by
    unfold t Step.from'
    split
    · exact min_le_right _ _
    · exact ((lt_div_iff₀ hlen0).mp (Nat.lt_ceil.mp hj)).le
  have hz := hall te hte Z hZ hpass k hk hle
  unfold G at hz; rw [dif_pos hk] at hz
  exact (Classical.choose_spec (htest k hk)).2 _ hz
end ChaosF.Proofs
