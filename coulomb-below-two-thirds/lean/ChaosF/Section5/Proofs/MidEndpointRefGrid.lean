module
public import ChaosF.Section5.Proofs.MidEndpointRefRoot
public import ChaosF.Section5.Proofs.FutureEndpointLaw
public import ChaosF.Section4.Proofs.ContactCanonicalGrid

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

/-- The reference tests only see the canonical four step parameters.
The law of the right endpoint is pulled back to the issuing time
before applying the deterministic observation grid. -/
theorem mid_endpoint_ref_grid (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ)
    (ha : 0<a) (hA : 1≤A) (Nb : ℕ)
    (hrecv : ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥Nb,2≤N→∀ I : Step N,I.Inner→I.InTime T→∀ back,IsRecv CM (midRecv I E back)) :
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∀ C' : ℝ,∀ m' : ℕ,∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ Q : Piece,Q.Ok N Bs→
        Tested (N:=N) E a 16 (fun Z te=>∀ j<nSteps (innerLen T N) te,∀ back,
          MidRefCert χ Q (fdiffCanon T N te j) E back (fin (fdiffCanon T N te j) E Z back) A (C*logScale N^m) C' m' d) := by
  obtain ⟨C,hC,m,h⟩ := mid_endpoint_reference χ hχ Bs T pad Cf cf (a+1) A CM (by positivity) hA
  refine ⟨C,hC,m,?_⟩
  intro C' m'
  obtain ⟨d,hd,Nr,hr⟩ := h C' m'
  by_cases hT : 0<T
  swap
  · exact ⟨d,hd,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge T
  obtain ⟨n₄,hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨d,hd,Nb+Nr+n₂+n₃+n₄+3,?_⟩
  intro E hE hET N hNN hN Q hQ
  have hN3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₃.trans (by exact_mod_cast (show n₃≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let K := fdiffInnerGrid T N
  let I := fun k : (ℝ×ℕ)×Bool=>fdiffCanon T N k.1.1 k.1.2
  let t := fun k=>(I k).from' k.2
  have htime (k : (ℝ×ℕ)×Bool) (hk : k∈K) : (I k).InTime T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : t k∈Icc 0 E.T := by
    have ht := htime k hk
    unfold t Step.from'
    split
    · exact ⟨ht.start.trans ht.order,ht.stop.trans_eq hET.symm⟩
    · exact ⟨ht.start,(ht.order.trans ht.stop).trans_eq hET.symm⟩
  have htest (k : (ℝ×ℕ)×Bool) (hk : k∈K) :
      ∃ G : Set (Config N), SampleGood (a+1) 1 (productLaw E.f (t k) N) G ∧
        ∀ w∈G, MidRefCert χ Q (I k) E k.2 (fun i=>(I k).path E k.2 (I k).b (w i)) A (C*logScale N^m) C' m' d := by
    obtain ⟨H,hH,hHw⟩ := hr E hE hET N (by omega) hN (I k) ⟨rfl,rfl⟩ (htime k hk) k.2
      (hrecv E hE hET N (by omega) hN (I k) ⟨rfl,rfl⟩ (htime k hk) k.2) Q hQ
    refine ⟨_,future_endpoint_law hE (I k) (hET.symm ▸ htime k hk) (a+1) H hH k.2,?_⟩
    intro w hw
    exact hHw _ hw
  let G := fun k=>if hk : k∈K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G; rw [dif_pos hk]; exact (Classical.choose_spec (htest k hk)).1
  obtain ⟨S,G',hS,hGtest,hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1) (hpow N (by omega) hN) htK hG
  refine ⟨S,G',hS,hGtest,?_⟩
  intro te hte Z hZ hpass j hj back
  let k := ((te,j),back)
  have hk : k∈K := fdiff_inner_grid_mem T hN hT hlen0 te (hET ▸ hte) j hj back
  have hle : t k≤te := by
    unfold t Step.from'
    split
    · exact min_le_right _ _
    · exact ((lt_div_iff₀ hlen0).mp (Nat.lt_ceil.mp hj)).le
  have hz := hall te hte Z hZ hpass k hk hle
  unfold G at hz; rw [dif_pos hk] at hz
  exact (Classical.choose_spec (htest k hk)).2 _ hz

end ChaosF.Proofs
