module
public import ChaosF.Section4.Proofs.ContactInnerInputs
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.FdiffTestLift
public import ChaosF.Section4.Proofs.CappedKernelRows
public import ChaosF.Section4.Proofs.PriceExteriorRow
public import ChaosF.Section4.Proofs.PointwiseExteriorTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The outputs of the four product tests of the inner lists on one step and one direction, at the marks `z` at the start. -/
def InlData {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (z : Config N)
    (C₁ : ℝ) (k₁ : ℕ) (C₂ : ℝ) (k₂ : ℕ) (C₃ : ℝ) (k₃ : ℕ) (C₄ : ℝ) (k₄ : ℕ) : Prop :=
  (∃ D : Finset (Fin N), (D.card:ℝ)≤C₁*logScale N^k₁*likelihoodScale N ∧ I.Prices E back (C₁*logScale N^k₁) Dᶜ z) ∧
  (∃ D : Finset (Fin N), (D.card:ℝ)≤C₂*logScale N^k₂*likelihoodScale N ∧ I.InnerPrices E back (C₂*logScale N^k₂) Dᶜ z) ∧
  (∃ D : Finset (Fin N), (D.card:ℝ)≤C₃*logScale N^k₃*likelihoodScale N ∧ ∀ i, ∑ l∈Dᶜ.erase i, min 1 (I.Bker E back I.d (z i) (z l))≤C₃*logScale N^k₃) ∧
  ExteriorImpulseBounds (C₄*logScale N^k₄) I.h I.d (I.from' back) (I.to' back)
    (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (fun j => E.φ u (I.from' back) (z j)) univ i)

/-- The tests do not inspect the omitted set or the allowance of a step. -/
theorem inl_data_same {N : ℕ} (I I' : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (z : Config N)
    (C₁ : ℝ) (k₁ : ℕ) (C₂ : ℝ) (k₂ : ℕ) (C₃ : ℝ) (k₃ : ℕ) (C₄ : ℝ) (k₄ : ℕ)
    (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d)
    (H : InlData I E χ back z C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄) : InlData I' E χ back z C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ := by
  cases I with | mk a b h d J P =>
    cases I' with | mk a' b' h' d' J' P' =>
      dsimp only at ha hb hh hd
      subst a' b' h' d'
      obtain ⟨⟨D₁,hD₁,p₁⟩,⟨D₂,hD₂,p₂⟩,h₃,h₄⟩ := H
      exact ⟨⟨D₁,hD₁,⟨p₁.speed,p₁.degree,p₁.sum₁,p₁.sum₂,p₁.max₁,p₁.max₂,p₁.max₃⟩⟩,
        ⟨D₂,hD₂,⟨p₂.sum₂,p₂.max₂,p₂.max₃,p₂.omega⟩⟩,h₃,h₄⟩

set_option maxHeartbeats 600000 in
/-- The four product tests on every inner step and both launch directions, from the two price tests. -/
theorem inl_tests (hNear : ContactNearPricesInput) (hInnerP : ContactInnerPricesInput)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C₁ C₂ C₃ C₄ : ℝ,0<C₁ ∧ 0<C₂ ∧ 0<C₃ ∧ 0<C₄ ∧ ∃ k₁ k₂ k₃ k₄ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀,2≤N → Tested (N:=N) E a 16 fun Z te =>
        ∀ (R : Run N) (j : ℕ),j<nSteps (innerLen T N) te → ∀ back,
          InlData (R.inner E Z te j) E χ back (Z ((R.inner E Z te j).from' back)) C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos,0,0,0,0,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C₁,hC₁,k₁,n₁,h1⟩ := hNear T pad Cf cf (a+3) (by linarith)
  obtain ⟨C₂,hC₂,k₂,n₂,h2⟩ := hInnerP T pad Cf cf (a+3) (by linarith)
  obtain ⟨C₃,hC₃,k₃,n₃,h3⟩ := capped_kernel_rows_proof T pad Cf cf (a+3) (by linarith)
  obtain ⟨ζ,hζ⟩ := exists_cutoff
  obtain ⟨C₄,hC₄,k₄,n₄,h4⟩ := exterior_impulse_proof χ ζ hχ hζ (370559*eta) (260880*eta) exteriorExponents_inner T pad Cf cf (a+3) (by linarith)
  obtain ⟨n₅,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₆,hn₆⟩ := exists_nat_ge T
  obtain ⟨n₇,hpow⟩ := fdiff_poly_times_exp 16
  obtain ⟨n₈,hSmall⟩ := pointwise_smallness 0 0 0 0 (by norm_num) (by norm_num)
  refine ⟨C₁,C₂,C₃,C₄,hC₁,hC₂,hC₃,hC₄,k₁,k₂,k₃,k₄,
    max 3 (max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ (max n₇ n₈))))))),?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₆.trans (by exact_mod_cast (show n₆≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  obtain ⟨hε,hed,hh,hd,_,_,_⟩ := hSmall N (by omega) hN2 E.β hE.beta
  change E.ε N≤scd N/16 at hed
  change 0<E.ε N at hε
  have hEq := pointwise_out_profile_eq hχ hE.cut hζ hε hd (by linarith : E.ε N≤scd N/4)
  let K := fdiffInnerGrid T N
  let J := fun k : (ℝ×ℕ)×Bool=>fdiffCanon T N k.1.1 k.1.2
  let t := fun k : (ℝ×ℕ)×Bool=>(J k).from' k.2
  have hJ (k : (ℝ×ℕ)×Bool) (hk : k∈K) : (J k).InTime T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
  have hInner (k : (ℝ×ℕ)×Bool) : (J k).Inner := ⟨rfl,rfl⟩
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have htest (k : (ℝ×ℕ)×Bool) (hk : k∈K) : ∃ G : Set (Config N),
      SampleGood (a+1) 1 (productLaw E.f (t k) N) G ∧
      ∀ z∈G,InlData (J k) E χ k.2 z C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ := by
    have hI := hInner k
    obtain ⟨G₁,hG₁,t₁⟩ := h1 E hE hET N (by omega) hN2 (J k) (Or.inl hI) (hJ k hk) k.2
    obtain ⟨G₂,hG₂,t₂⟩ := h2 E hE hET N (by omega) hN2 (J k) hI (hJ k hk) k.2
    obtain ⟨G₃,hG₃,t₃⟩ := h3 E hE hET N (by omega) hN2 (J k) (Or.inl hI) (hJ k hk) k.2
    have he := price_step_ends (hJ k hk) k.2
    have hdEq : (N:ℝ)^(-(370559*eta))=scd N := by unfold scd powScale; congr 1; norm_num
    have hhEq : (N:ℝ)^(-(260880*eta))=(J k).h := by change _=scH N; unfold scH powScale; congr 1; norm_num
    obtain ⟨G₄,hG₄,t₄⟩ := h4 E.β hE.beta E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow) N (by omega) hN2
      (t k) he.1 ((J k).to' k.2) he.2.1 (hhEq.symm ▸ he.2.2.2) univ
    have inter (G G' : Set (Config N)) (b b' : ℝ) (hb : b+1≤b') (hG : SampleGood b' 1 (productLaw E.f (t k) N) G)
        (hG' : SampleGood b' 1 (productLaw E.f (t k) N) G') : SampleGood b 1 (productLaw E.f (t k) N) (G∩G') := by
      refine ⟨hG.1.inter hG'.1,?_⟩
      rw [Set.compl_inter]
      refine (measure_union_le _ _).trans ((add_le_add hG.2 hG'.2).trans ?_)
      simpa only [one_mul] using confidence_two (a:=b) (a':=b') hb hp
    refine ⟨(G₁∩G₂)∩(G₃∩G₄),inter _ _ (a+1) (a+2) (by linarith) (inter _ _ (a+2) (a+3) (by linarith) hG₁ hG₂)
      (inter _ _ (a+2) (a+3) (by linarith) hG₃ hG₄),fun z hz=>?_⟩
    have h1h : (J k).h/scH N=1 := by
      change scH N/scH N=1
      exact div_self (by unfold scH powScale; positivity : 0<scH N).ne'
    refine ⟨by simpa only [h1h,mul_one] using t₁ z hz.1.1,t₂ z hz.1.2,t₃ z hz.2.1,?_⟩
    have hb := (t₄ z hz.2.2).1
    change ExteriorImpulseBounds (C₄*logScale N^k₄) (J k).h (scd N) (t k) ((J k).to' k.2)
      (fun u i => outRow (outForce χ E.ζ (E.ε N) (scd N)) E.f u (fun j => E.φ u (t k) (z j)) univ i)
    rw [hEq]
    simpa only [hdEq,hhEq,Env.ε] using hb
  let G := fun k=>if hk : k∈K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G
    rw [dif_pos hk]
    exact (Classical.choose_spec (htest k hk)).1
  have hG' (k : (ℝ×ℕ)×Bool) (hk : k∈K) (z : Config N) (hz : z∈G k) :
      InlData (J k) E χ k.2 z C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ := by
    unfold G at hz
    rw [dif_pos hk] at hz
    exact (Classical.choose_spec (htest k hk)).2 z hz
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : t k∈Icc 0 E.T :=
    hET.symm ▸ (price_step_ends (hJ k hk) k.2).1
  obtain ⟨S,G',hS,hGtest,hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1)
    (hpow N (by omega) hN2) htK hG
  refine ⟨S,G',hS,hGtest,?_⟩
  intro te hte Z hZ hpass R j hj back
  have hte' : te∈obsMesh T N := hET ▸ hte
  let k := ((te,j),back)
  have hk : k∈K := fdiff_inner_grid_mem T hN2 hT hlen0 te hte' j hj back
  have ht' : t k≤te := by
    have hb : (J k).b≤te := min_le_right _ _
    have ha : (J k).a≤(J k).b := (hJ k hk).order
    cases back <;> simp [t,k,Step.from'] <;> linarith
  have hpass' := hall te hte Z hZ hpass k hk ht'
  have hgood := hG' k hk (Z (t k)) hpass'
  have heq : t k=(R.inner E Z te j).from' back := by
    unfold t J k
    rw [←hET]
    rfl
  rw [heq] at hgood
  exact inl_data_same (J k) (R.inner E Z te j) E χ back _ C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄
    (by unfold J k; rw [←hET]; rfl) (by unfold J k; rw [←hET]; rfl) rfl rfl hgood
end ChaosF.Proofs
