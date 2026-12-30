module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMatrixConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Common product-law event: the visit-row omission and both tuple
budgets hold simultaneously. Matrix rows are those of the actual
matrix, not of the longer kernel used for testing. -/
theorem future_matrix_event_rows (T pad Cf cf A a : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) (hA : 1≤A) (ha : 0<a) :
    ∃ D C : ℝ,1≤D ∧ 0<C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ t₀∈Icc 0 T,∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
      let h := scH N
      let τ := scTau N
      let d := scd N
      let q := charge N
      let U := 20*logScale N^2
      let m := (N:ℝ)*τ*r^2
      let B₀ := q/(h*d^2)
      let J := futureVisitMask E t₀ (2*τ) (A*r) U (d/h) U
      let B := futureMatrixKernel E t₀ h d q
      let L := D*logScale N^10
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t₀ N) G ∧ ∀ Z∈G,
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*likelihoodScale N*logScale N^k ∧
        (∀ i,∑ j∈Oᶜ.erase i,J (Z i) (Z j)≤C*logScale N^k) ∧
        ∀ J' B' : Fin N→Fin N→ℝ,
          (∀ i j,0≤J' i j ∧ J' i j≤J (Z i) (Z j)) → (∀ i j,0≤B' i j ∧ B' i j≤B (Z i) (Z j)) →
          (∀ i,J' i i=0) → (∀ i,B' i i=0) → (∀ i j,J' i j=J' j i) → (∀ i j,B' i j=B' j i) →
          (∀ i j,j∈O → J' i j=0) →
          ∀ M : ℝ,0≤M → (∀ i,∑ j,B' i j≤M) →
          (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
            20*Real.exp 1*L^3*((N:ℝ)*m)*B₀^2+64*(a+3)*likelihoodScale N*(C*logScale N^k)*M^2 := by
  obtain ⟨D,hD,Nd,hData⟩ := future_matrix_uniform_data T pad Cf cf A hp hT hcf hA
  obtain ⟨C,hC,k,No,hOmit⟩ := RepulsiveChaos.omit_rows (α:=Phase) (100315*eta) (a+2) D 10 (by norm_num [eta]) (by linarith) (zero_lt_one.trans_le hD)
  refine ⟨D,C,hD,hC,k,max Nd No,?_⟩
  intro E hE hET N hN h2 t₀ ht₀ r hr hm
  let h := scH N
  let τ := scTau N
  let d := scd N
  let q := charge N
  let U := 20*logScale N^2
  let m := (N:ℝ)*τ*r^2
  let B₀ := q/(h*d^2)
  let J := futureVisitMask E t₀ (2*τ) (A*r) U (d/h) U
  let B := futureMatrixKernel E t₀ h d q
  let L := D*logScale N^10
  let μ := markLaw E.f t₀
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  have hdata : FutureMatrixData μ J B (q/d^3) (L*m/N) (L/N) (L*B₀/N) (L*m*B₀/N) (L*m*B₀^2/N) :=
    hData E hE hET N (by omega) h2 t₀ ht₀ r hr hm
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl := mid_logScale_one_le N h2
  have hL : 1≤L := by unfold L; exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hl)
  have hm0 : 0≤m := by unfold m τ scTau powScale; positivity
  have hB0 : 1≤B₀ := (future_step_scales N h2).2.2.2.2.2.2.2.2.2.2.2.1
  have hJr (x : Phase) : (N:ℝ)*(∫ y,J x y ∂μ)≤D*RepulsiveChaos.logScale N^10 := by
    calc
      _ ≤ (N:ℝ)*(L*m/N) := mul_le_mul_of_nonneg_left (hdata.Jmean x) hn.le
      _ = L*m := by field_simp
      _ ≤ L := mul_le_of_le_one_right (zero_le_one.trans hL) hm
  obtain ⟨O,_,G,hGm,hGp,hGO⟩ := hOmit N (by omega) h2 μ J hdata.Jmeas hdata.Jbound hJr
  obtain ⟨n,hn1,_,hnp,hconf⟩ := future_matrix_confidence N h2 a ha
  obtain ⟨H,hHm,hHp,hHT⟩ := future_matrix_tuple_test μ J B _ _ _ _ _ _ hdata N n hn1
  have hmean := future_matrix_expect_scales N (by omega) L m B₀ _ _ _ _ _ hL hm0 hB0
    ⟨hdata.jpos,le_rfl⟩ ⟨hdata.b₁pos,le_rfl⟩ ⟨hdata.b₂pos,le_rfl⟩ ⟨hdata.m₁pos,le_rfl⟩ ⟨hdata.m₂pos,le_rfl⟩
  refine ⟨H∩G,⟨hHm.inter hGm,?_⟩,?_⟩
  · rw [compl_inter]
    simpa only [RepulsiveChaos.productLaw,CoulombCutoff.productLaw,RepulsiveChaos.markLaw,CoulombCutoff.initialMeasure,μ,one_mul] using
      (measure_union_le Hᶜ Gᶜ).trans ((add_le_add hHp hGp).trans hconf)
  · intro Z hZ
    obtain ⟨hcard,hrow⟩ := hGO Z hZ.2
    have hr (i : Fin N) : ∑ j∈(O Z)ᶜ.erase i,J (Z i) (Z j)≤C*logScale N^k := by
      have he : (O Z)ᶜ.erase i=univ.filter (fun j=>j≠i ∧ j∉O Z) := by ext j; simp
      rw [he]; exact hrow i
    refine ⟨O Z,hcard,hr,?_⟩
    intro J' B' hJ hB hJd hBd hJs hBs hO M hM hBr
    have hR (i : Fin N) : ∑ j,J' i j≤C*logScale N^k := by
      have he : (∑ j,J' i j)=∑ j∈univ.filter (fun j=>j≠i ∧ j∉O Z),J' i j := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hji : j=i
        · subst j; simp [hJd]
        · by_cases hj : j∈O Z
          · simp [hji,hj,hO i j hj]
          · simp [hji,hj]
      rw [he]
      exact (sum_le_sum fun j _=>(hJ i j).2).trans (hrow i)
    have hrow0 : 0≤C*logScale N^k := by positivity
    have ht (w : FutureQuad N→ℝ) (hw : ∀ p,0≤w p ∧ w p≤1) (R : ℝ) (hR : 0≤R) := hHT Z hZ.1 w hw R hR
    have hs := future_matrix_energy_dominated J B Z J' B' hJ hB hJd hBd hJs hBs
      (C*logScale N^k) M _ _ n hrow0 hM hR hBr (fun w hw R hR=> (ht w hw R hR).1) (fun w hw R hR=> (ht w hw R hR).2)
    refine hs.trans ?_
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hmean.1 hmean.2) (show 0≤2*Real.exp 1 by positivity)
    have hrest := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnp (by norm_num : (0:ℝ)≤64)) hrow0) (sq_nonneg M)
    exact (add_le_add hsum hrest).trans_eq (by ring)
/-- Original energy-only interface, obtained by forgetting the
simultaneous visit row of the stronger event. -/
theorem future_matrix_event (T pad Cf cf A a : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) (hA : 1≤A) (ha : 0<a) :
    ∃ D C : ℝ,1≤D ∧ 0<C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ t₀∈Icc 0 T,∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
      let h := scH N
      let τ := scTau N
      let d := scd N
      let q := charge N
      let U := 20*logScale N^2
      let m := (N:ℝ)*τ*r^2
      let B₀ := q/(h*d^2)
      let J := futureVisitMask E t₀ (2*τ) (A*r) U (d/h) U
      let B := futureMatrixKernel E t₀ h d q
      let L := D*logScale N^10
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t₀ N) G ∧ ∀ Z∈G,
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*likelihoodScale N*logScale N^k ∧
        ∀ J' B' : Fin N→Fin N→ℝ,
          (∀ i j,0≤J' i j ∧ J' i j≤J (Z i) (Z j)) → (∀ i j,0≤B' i j ∧ B' i j≤B (Z i) (Z j)) →
          (∀ i,J' i i=0) → (∀ i,B' i i=0) → (∀ i j,J' i j=J' j i) → (∀ i j,B' i j=B' j i) →
          (∀ i j,j∈O → J' i j=0) →
          ∀ M : ℝ,0≤M → (∀ i,∑ j,B' i j≤M) →
          (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
            20*Real.exp 1*L^3*((N:ℝ)*m)*B₀^2+64*(a+3)*likelihoodScale N*(C*logScale N^k)*M^2 := by
  obtain ⟨D,C,hD,hC,k,N₀,hG⟩ := future_matrix_event_rows T pad Cf cf A a hp hT hcf hA ha
  refine ⟨D,C,hD,hC,k,N₀,?_⟩
  intro E hE hET N hN h2 t₀ ht₀ r hr hm
  obtain ⟨G,hG',hGO⟩ := hG E hE hET N hN h2 t₀ ht₀ r hr hm
  refine ⟨G,hG',?_⟩
  intro Z hZ
  obtain ⟨O,hcard,_,henergy⟩ := hGO Z hZ
  exact ⟨O,hcard,henergy⟩
end ChaosF.Proofs
