module
public import ChaosF.Section4.Proofs.FdiffInnerGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- A test may depend on the observation endpoint and the whole
averaging interval, not just the four parameters of the inner step.
The finite inner grid includes all such endpoints. -/
theorem frame_fine_grid_lift (T a : ℝ) (hT : 0<T) :
    ∃ n₀ : ℕ,∀ E : Env,E.T=T→∀ N≥n₀,2≤N→
      (scH N/2≤ innerLen T N) →
      ∀ t : ℝ→ℕ→ℝ,∀ Q : ℝ→ℕ→Config N→Prop,
      (∀ te∈Icc 0 T,∀ j<nSteps (innerLen T N) te,t te j∈Icc 0 te ∧
        ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f (t te j) N) G ∧ ∀ Z∈G,Q te j Z) →
      Tested (N:=N) E a 16 (fun Z te=>∀ j<nSteps (innerLen T N) te,Q te j (Z (t te j))) := by
  obtain ⟨n₁,hn₁⟩ := exists_nat_ge T
  obtain ⟨n₂,hn₂⟩ := fdiff_poly_times_exp 16
  refine ⟨max 3 (max n₁ n₂),?_⟩
  intro E hET N hN h2 hlen t Q hfixed
  have h3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₁.trans (by exact_mod_cast (show n₁≤N by omega))
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen
  let K := fdiffInnerGrid T N
  let s := fun k : (ℝ×ℕ)×Bool=>t k.1.1 k.1.2
  have hlocal (k : (ℝ×ℕ)×Bool) (hk : k∈K) :
      s k∈Icc 0 k.1.1 ∧ ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f (s k) N) G ∧ ∀ Z∈G,Q k.1.1 k.1.2 Z := by
    have hk' := mem_filter.mp hk
    have ht := fdiff_obs_inTime T h2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact hfixed k.1.1 ht k.1.2 hk'.2
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : s k∈Icc 0 E.T := by
    have hk' := mem_filter.mp hk
    have ht := fdiff_obs_inTime T h2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    have hs := (hlocal k hk).1
    exact ⟨hs.1,hs.2.trans (ht.2.trans_eq hET.symm)⟩
  let G := fun k=>if hk : k∈K then Classical.choose (hlocal k hk).2 else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (s k) N) (G k) := by
    unfold G; rw [dif_pos hk]; exact (Classical.choose_spec (hlocal k hk).2).1
  obtain ⟨𝒯,G',hcard,hGood,hAll⟩ := fdiff_test_lift E a K s G 16
    (fdiff_inner_grid_card T N h3 hT hTN hlen) (hn₂ N (by omega) h2) htK hG
  refine ⟨𝒯,G',hcard,hGood,?_⟩
  intro te hte Z hZ hPass j hj
  let k := ((te,j),false)
  have hk : k∈K := fdiff_inner_grid_mem T h2 hT hl te (hET ▸ hte) j hj false
  have hz := hAll te hte Z hZ hPass k hk (hlocal k hk).1.2
  unfold G at hz; rw [dif_pos hk] at hz
  exact (Classical.choose_spec (hlocal k hk).2).2 _ hz
end ChaosF.Proofs
