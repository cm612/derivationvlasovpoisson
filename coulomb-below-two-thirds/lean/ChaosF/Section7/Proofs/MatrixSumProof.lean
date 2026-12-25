module
public import ChaosF.Section7.Proofs.MatrixMasterConstants
public import ChaosF.Section7.Proofs.MatrixEventCombine

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- Exact array assembly for the frozen matrix_sum node. The two
still independent exterior and near nodes are supplied only with
their existing statements, and the repeated node is checked. -/
theorem matrix_sum_proof (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ→ℝ) (hκ : 1≤κ) (ha : 0<a)
    (hext : ∀ a>0,OnArray P Bs T pad Cf cf a (matrixExtQuery χ κ))
    (hnear : ∀ a>0,OnArray P Bs T pad Cf cf a (matrixNearQuery κ)) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S=>
      PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ) := by
  have hκ₀ : 0<κ := by linarith
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha (fun F L back Z Λ Λ₁ c S₀ S=>
    PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ)) ?_
  intro Cl ml Ct mt C₀ m₀ hC₀
  let ag := a+3
  have hag : 0<ag := by unfold ag; linarith
  obtain ⟨Cp,cp,hCp,_,mp,Np,hPrev⟩ := (arr_collect (a:=ag) (Q:=matrixOldQuery χ κ)
    (R:=fun F L b Z _ A _ _ S=>Tubes F L b Z (ypos F L b Z) κ A S)
    (matrix_old_test P hP Bs T pad Cf cf κ (ag+1) χ hκ (by linarith) hext hnear)
    (arr_tubes_test P hP Bs T pad Cf cf κ (ag+1) hκ (by linarith))) Cl ml Ct mt
  obtain ⟨Cb,hCb,mb,Nb,hBdy⟩ := stg_boundary P hP Bs T pad Cf cf κ hκ₀ ag hag
  obtain ⟨Cg,hCg,mg,Ng,hGrid⟩ := matrix_grid_select_event P Bs T pad Cf cf κ ag hκ₀ hag
  obtain ⟨Ns,hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  let K₀ := 1+C₀+Cp+Cb+Cg+|Cl|+|Ct|
  let mK := m₀+mp+mb+mg+ml+mt
  have hK₀ : 1≤K₀ := by unfold K₀; linarith only [hC₀,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct]
  have hK₀₀ : 0<K₀ := zero_lt_one.trans_le hK₀
  let Cbudget := 400*matrixBigK ag*K₀^6
  have hCbudget : 0<Cbudget := by unfold Cbudget; positivity [matrix_bigk_pos ag hag]
  let Cd := (2+36*(ag+31)*matrixDelK)*K₀^2
  have hCd : 0<Cd := by unfold Cd matrixDelK; positivity
  let C := K₀+Cbudget+Cd
  let m := 6*mK+7
  have hC : 0<C := by unfold C; positivity
  obtain ⟨Nlog,hlogpay⟩ := tasm_log_le Cbudget hCbudget m (1/10000) (by norm_num)
  refine ⟨C,1/10000,hC,by norm_num,m,Np+Nb+Ng+Ns+Nlog+3,?_⟩
  intro F N L back hN hF hL
  have h3 : 3≤N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlog₁ := prc_logScale_ge_one hF.two
  have hp₁ : 1≤likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp₀ : 0≤likelihoodScale N := zero_le_one.trans hp₁
  let ℓ := logScale N
  let K := K₀*ℓ^mK
  obtain ⟨hK,hCcoK,hCpK,hCbK,hCbK',hCgK,hΛ₀K,hΛK,hKCoef,hBudEq,hBud⟩ :=
    matrix_master_bounds ag Cl Ct C₀ Cp Cb Cg ℓ m₀ mp mb mg ml mt hag hC₀ hCp hCb hCg hlog₁
  have hK₀' : 0≤K := zero_le_one.trans hK
  let Λ₀ := Cl*ℓ^ml
  let Λ := Ct*ℓ^mt
  have hBud' : 400*matrixBigK ag*K^6*ℓ^7≤(N:ℝ)^(1/10000:ℝ) := by
    calc
      _=Cbudget*ℓ^m := hBudEq
      _≤_ := hlogpay N (by omega)
  have hNs : Ns≤N := by omega
  have hNp : Np≤N := by omega
  have hNb : Nb≤N := by omega
  have hNg : Ng≤N := by omega
  obtain ⟨hpad,hsm,hlog,hκρ⟩ := hsc F N (L.I.from' back) hNs hF
  obtain ⟨Gprev,hGprev,hRetprev⟩ := hPrev F N L back hNp hF hL
  have hab := hL.order
  have ha1 : L.I.a∈Icc F.α F.θ := ⟨hL.start,(hab.trans hL.suffix).trans hL.stop⟩
  obtain ⟨Gb,hGb,hRetb⟩ := hBdy F N L back hNb hF ⟨_,hL⟩ ha1 hab hL.suffix hL.stop
  obtain ⟨Gg,hGg,hRetg⟩ := hGrid F N L back Λ₀ hNg hF hL hpad
  let μ := productLaw F.E.f (L.I.from' back) N
  have hG : SampleGood (a+1) 1 μ ((Gprev∩Gb)∩Gg) :=
    matrix_three_events a hp₁ μ Gprev Gb Gg hGprev hGb hGg
  refine ⟨(Gprev∩Gb)∩Gg,hG,?_⟩
  intro Z hZ S₀ hprice hcap
  have hΛ₀ : 0≤Λ₀ := by
    rcases Finset.eq_empty_or_nonempty S₀ with h|⟨i,hi⟩
    · have H := hcap ⟨0,by omega⟩
      rw [h] at H
      simpa using H
    · exact (Nat.cast_nonneg _).trans (hprice.degree i hi)
  obtain ⟨Op,hOp,hRetp⟩ := hRetprev Z hZ.1.1 S₀ hprice hcap
  obtain ⟨Ob,hOb,hcount⟩ := hRetb Z hZ.1.2
  obtain ⟨Og,hOg,hRetg'⟩ := hRetg Z hZ.2 S₀ Λ₀ hΛ₀ hprice hcap
  let O := Op∪Ob∪Og
  have hOp' : (Op.card:ℝ)≤K*likelihoodScale N := hOp.trans (mul_le_mul_of_nonneg_right hCpK hp₀)
  obtain ⟨_,hlg,_⟩ := tasm_logScale N h3
  have hOb' : (Ob.card:ℝ)≤K*likelihoodScale N := hOb.trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlog]) hlg _) hCb.le).trans hCbK) hp₀)
  have hsum := matrix_union_delete Op Ob Og K ℓ (likelihoodScale N) ag Λ₀ hK hlog₁ hp₀ hag hΛ₀ hΛ₀K hOp' hOb' hOg
  refine ⟨O,?_,?_⟩
  · have he : (2+36*(ag+31)*matrixDelK)*K^2*ℓ^2=Cd*ℓ^(2*mK+2) :=
      matrix_delete_eq (2+36*(ag+31)*matrixDelK) K₀ ℓ mK
    have hc : Cd≤C := le_add_of_nonneg_left (add_nonneg hK₀₀.le hCbudget.le)
    have H := matrix_poly_bound Cd C ℓ (2*mK+2) m hc hC.le hlog₁ (by unfold m; omega)
    calc
      _≤((2+36*(ag+31)*matrixDelK)*K^2*ℓ^2)*likelihoodScale N := hsum
      _=(Cd*ℓ^(2*mK+2))*likelihoodScale N := congrArg (fun x:ℝ=>x*likelihoodScale N) he
      _≤_ := mul_le_mul_of_nonneg_right H hp₀
  intro S S' hS hSO hSS hCo Λ₁ hΛ₁
  have hSp : S⊆S₀\Op := fun i hi=>Finset.mem_sdiff.mpr ⟨hS hi,fun h=>hSO i hi
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
  have hSb : ∀ i∈S,i∉Ob := fun i hi h=>hSO i hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hSg : S⊆S₀\Og := fun i hi=>Finset.mem_sdiff.mpr ⟨hS hi,fun h=>hSO i hi (Finset.mem_union_right _ h)⟩
  obtain ⟨⟨A₁,hA₁,c₁,hc₁,hOld⟩,⟨B₁,hB₁,c₂,hc₂,hTubes⟩⟩ := hRetp S hSp
  have hA₁K : A₁≤K := hA₁.2.trans hCpK
  have hB₁K : B₁≤K := hB₁.2.trans hCpK
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  exact matrix_local_data F L back Z P Bs T pad Cf cf κ ag χ hF hL h3 hpad hsm hlog hκ₀.le hκρ hag
    K Λ Λ₀ (Cg*ℓ^mg) C₀ Cb Λ₁ m₀ hK hΛ₀ hΛ₀K (by positivity) hCgK hCcoK hCb.le hCbK'
    S₀ S S' Ob hS hSS hSb hprice hCo
    (fun i hi=>(hTubes.row i hi).trans hB₁K)
    (matrix_old_mono χ κ F L back Z Λ A₁ K c₁ 0 S₀ S (ht.trans_le hth).le hA₁K hOld)
    (hRetg' S hSg K hK₀') hcount hcap hΛK (hBud.trans hΛ₁) hBud' (hKCoef.trans hΛ₁)

end ChaosF.Proofs
