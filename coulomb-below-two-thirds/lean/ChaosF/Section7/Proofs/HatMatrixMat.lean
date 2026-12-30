module
public import ChaosF.Section7.Proofs.HatMatrixCoarseDegree
public import ChaosF.Section7.Proofs.HatTestsOrdinary
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.MatrixMasterConstants
public import ChaosF.Section7.Proofs.MatrixEventCombine
public import ChaosF.Section7.Proofs.StgBoundary

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000 in
/-- All translated mat-specific probability and deterministic work is
closed. The previous three fields are invoked only on the final
survivor, so their own deletions may be united by the caller without
changing the frozen source list S₀. -/
theorem hat_matrix_mat_with_prior (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl Ct Cp : ℝ) (ml mt mp : ℕ) (hκ : 1≤κ) (ha : 0<a) (hCp : 0<Cp)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N), N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      F.OffGood N L.I.a a fun Zh ξ=>
        let Z := shift Zh ξ
        let y := hatMatrixY F L χ (Zh,ξ)
        ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z→
          (∀ i,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l))≤Cl*logScale N^ml)→
          RList F L false Z (Cl*logScale N^ml) S₀→
          ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ S⊆S₀\O,HatMatrixPrior F L Z y κ (Cp*logScale N^mp) S₀ S→
            ∀ z∈Icc (F.E.ε N) (scRho N),∀ sl : Fin N→ℝ,DevBound F L false Z (Ct*logScale N^mt) S₀ sl→
            ∑ i∈S,∑ j∈S.erase i,Ww F L false Z y κ z (Icc L.I.b L.T') i j*
              ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*(matT F L false Z L.I.d S₀ sl i+matT F L false Z L.I.d S₀ sl k)≤
              (C*logScale N^m)*(N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)))+tiny L (1/10000)/scTau N := by
  have hκ₀ : 0<κ := by linarith
  let ag := 2*(a+1)+3
  have hag : 0<ag := by unfold ag; linarith
  obtain ⟨Cc,hCc,mc,Nc,hCoarse⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl ag hag
  obtain ⟨Co,hCo,mo,No,hOrd⟩ := hat_tests_ordinary_witness P hP Bs T pad Cf cf κ (a+1) hκ (by linarith) Cl ml Ct mt
  obtain ⟨Cb,hCb,mb,Nb,hBdy⟩ := stg_boundary P hP Bs T pad Cf cf (κ+1) (by positivity) ag hag
  obtain ⟨Cg,hCg,mg,Ng,hGrid⟩ := hat_matrix_grid_select_event P hP Bs T pad Cf cf κ ag Cc Cl mc ml hκ₀ hag χ hχ
  obtain ⟨Ns,hsc⟩ := stg_pair_scales P Bs T pad Cf cf (κ+1)
  obtain ⟨Nf,hSmall⟩ := hat_matrix_small_fine_eventual P hP Bs T pad Cf cf κ Cc Cl mc ml hκ₀.le χ hχ
  obtain ⟨Nm,hMask⟩ := hat_matrix_coarse_mask_degree P hP Bs T pad Cf cf κ Cc Cl mc ml hκ₀ χ
  obtain ⟨_,_,_,_,Nd,hDen⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  let K₀ := 1+(Co+Cc)+Cp+Cb+Cg+|Cl|+|Ct|
  let mK := (mo+mc)+mp+mb+mg+ml+mt
  have hK₀ : 1≤K₀ := by unfold K₀; linarith only [hCo,hCc,hCp,hCb,hCg,abs_nonneg Cl,abs_nonneg Ct]
  have hK₀₀ : 0<K₀ := zero_lt_one.trans_le hK₀
  let Cbudget := 400*matrixBigK ag*K₀^6
  have hCbudget : 0<Cbudget := by unfold Cbudget; positivity [matrix_bigk_pos ag hag]
  let Cd := (2+36*(ag+31)*matrixDelK)*K₀^2
  have hCd : 0<Cd := by unfold Cd matrixDelK; positivity
  let C := K₀+Cbudget+Cd
  let m := 6*mK+7
  have hC : 0<C := by unfold C; positivity
  obtain ⟨Nlog,hlogpay⟩ := tasm_log_le Cbudget hCbudget m (1/10000) (by norm_num)
  refine ⟨C,hC,m,Nc+No+Nb+Ng+Ns+Nf+Nm+Nd+Nlog+3,?_⟩
  intro F N L hN hF hOut
  have hL := hOut.1
  have h3 : 3≤N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlog₁ := prc_logScale_ge_one hF.two
  have hp₁ : 1≤likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp₀ : 0≤likelihoodScale N := zero_le_one.trans hp₁
  let ℓ := logScale N
  let K := K₀*ℓ^mK
  obtain ⟨hK,hCcoK,hCpK,hCbK,hCbK',hCgK,hΛ₀K,hΛK,hKCoef,hBudEq,hBud⟩ :=
    matrix_master_bounds ag Cl Ct (Co+Cc) Cp Cb Cg ℓ (mo+mc) mp mb mg ml mt hag (by positivity) hCp hCb hCg hlog₁
  have hK₀' : 0≤K := zero_le_one.trans hK
  let Λ₀ := Cl*ℓ^ml
  let Λ := Ct*ℓ^mt
  have hBud' : 400*matrixBigK ag*K^6*ℓ^7≤(N:ℝ)^(1/10000:ℝ) := hBudEq.le.trans (hlogpay N (by omega))
  have hCoCc : Co*ℓ^mo+Cc*ℓ^mc≤K := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog₁ (by omega : mo≤mo+mc)) hCo.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog₁ (by omega : mc≤mo+mc)) hCc.le)).trans ?_
    rw [←add_mul]
    exact hCcoK
  obtain ⟨hpad,hsm,hlog,hκ'ρ⟩ := hsc F N L.I.a (by omega) hF
  have hκρ : κ*scRho N≤scRf N := (mul_le_mul_of_nonneg_right (by linarith : κ≤κ+1)
    (Real.rpow_nonneg hn.le _)).trans hκ'ρ
  obtain ⟨Gc,hGc,hRetc⟩ := hCoarse F N L.I.a (by omega) hF
  obtain ⟨Gg,hGgm,hGgp,hRetg⟩ := hGrid F N L (by omega) hF hOut hpad
  have ha1 : L.I.a∈Icc F.α F.θ := ⟨hL.start,(hL.order.trans hL.suffix).trans hL.stop⟩
  obtain ⟨Gb,hGb,hRetb⟩ := hBdy F N L false (by omega) hF ⟨_,hL⟩ ha1 hL.order hL.suffix hL.stop
  obtain ⟨hhat,hprob,hdenpos,_,_,_,hunit⟩ := hDen F N L.I.a (by omega) hF
  let Ω := Config N×(Fin N→Pos)
  let Y : Ω→Config N := fun p=>shift p.1 p.2
  have hYm : Measurable Y := by
    change Measurable (fun p : Config N×(Fin N→Pos)=>shift p.1 p.2)
    unfold shift
    fun_prop
  let U := {p : Ω|∀ i,‖p.2 i‖≤1}
  have hUm : MeasurableSet U := by
    rw [show U=⋂ i : Fin N,{p : Ω|‖p.2 i‖≤1} by ext; simp [U]]
    exact MeasurableSet.iInter fun i=>measurableSet_le ((measurable_pi_apply i).comp measurable_snd).norm measurable_const
  let B := ((Prod.fst ⁻¹' Gcᶜ ∪ Ggᶜ) ∪ Y ⁻¹' Gbᶜ) ∪ Uᶜ
  have hBm : MeasurableSet B := (((measurable_fst hGc.1.compl).union hGgm.compl).union (hYm hGb.1.compl)).union hUm.compl
  have hmc : curJointLaw F N L.I.a (Prod.fst ⁻¹' Gcᶜ)≤ENNReal.ofReal (Real.exp (-ag*likelihoodScale N)) := by
    rw [←Measure.map_apply measurable_fst hGc.1.compl,(cur_joint_array_maps L.I.a P hP Bs T pad Cf cf hF hhat hprob hdenpos).1]
    simpa only [one_mul] using hGc.2
  have hmb : curJointLaw F N L.I.a (Y ⁻¹' Gbᶜ)≤ENNReal.ofReal (Real.exp (-ag*likelihoodScale N)) := by
    rw [←Measure.map_apply hYm hGb.1.compl]
    change (curJointLaw F N L.I.a).map (fun p : Ω=>shift p.1 p.2) Gbᶜ≤_
    rw [(cur_joint_array_maps L.I.a P hP Bs T pad Cf cf hF hhat hprob hdenpos).2]
    simpa only [one_mul,Step.from',Bool.false_eq_true,if_false] using hGb.2
  have hmu : curJointLaw F N L.I.a Uᶜ=0 := cur_joint_unit L.I.a P hP Bs T pad Cf cf hF hhat hprob hunit
  have hmass : curJointLaw F N L.I.a B≤ENNReal.ofReal (Real.exp (-2*(a+1)*likelihoodScale N)) := by
    unfold B
    refine (measure_union_le _ _).trans ?_
    rw [hmu,add_zero]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add hmc hGgp)) hmb).trans ?_)
    have H := confidence_two (a:=2*(a+1)+1) (a':=ag) (by unfold ag; linarith) hp₁
    have H' : ENNReal.ofReal (Real.exp (-ag*likelihoodScale N))≤
        ENNReal.ofReal (Real.exp (-(2*(a+1)+1)*likelihoodScale N)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have HH : 2*(a+1)+1≤ag := by unfold ag; linarith
      exact mul_le_mul_of_nonneg_right (neg_le_neg HH) hp₀
    refine (add_le_add H H').trans ?_
    simpa only [neg_mul] using (confidence_two (a:=2*(a+1)) (a':=2*(a+1)+1) le_rfl hp₁)
  have hJoint := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hF hhat hprob B hBm
    (fun Zh ξ=>(Zh,ξ)∉B) (fun Zh ξ h=>h) hmass
  have hOrd' := hOrd F N L (by omega) hF hL
  refine arr_hat_mono (arr_hat_inter hp₁ hJoint hOrd') ?_
  intro Zh ξ hg
  intro Z Yt
  have hZh : Zh∈Gc := by by_contra h; exact hg.1 (Or.inl (Or.inl (Or.inl h)))
  have hpg : (Zh,ξ)∈Gg := by by_contra h; exact hg.1 (Or.inl (Or.inl (Or.inr h)))
  have hZb : Z∈Gb := by by_contra h; exact hg.1 (Or.inl (Or.inr h))
  have hξ : ∀ i,‖ξ i‖≤1 := by
    by_contra h
    exact hg.1 (Or.inr h)
  obtain ⟨Sh,hSh⟩ := hRetc Zh hZh
  intro S₀ hprice hcap hRList
  have hΛ₀ : 0≤Λ₀ := by
    rcases Finset.eq_empty_or_nonempty S₀ with h|⟨i,hi⟩
    · have H := hcap ⟨0,by omega⟩
      rw [h] at H
      simpa using H
    · exact (Nat.cast_nonneg _).trans (hprice.degree i hi)
  obtain ⟨Oo,hOo,hRetO⟩ := hg.2 S₀ hprice hcap
  obtain ⟨Ob,hOb,hcount⟩ := hRetb Z hZb
  obtain ⟨Og,hOg,hRetg'⟩ := hRetg (Zh,ξ) hpg hξ S₀ Λ₀ hΛ₀ hprice hcap
  let Op := Oo∪Shᶜ
  let O := (Op∪Ob)∪Og
  have hOp : (Op.card:ℝ)≤K*likelihoodScale N := by
    have hcard : (Op.card:ℝ)≤(Oo.card:ℝ)+Shᶜ.card := by exact_mod_cast Finset.card_union_le _ _
    exact hcard.trans ((add_le_add hOo hSh.missing).trans (by rw [←add_mul]; exact mul_le_mul_of_nonneg_right hCoCc hp₀))
  obtain ⟨_,hlg,_⟩ := tasm_logScale N h3
  have hOb' : (Ob.card:ℝ)≤K*likelihoodScale N := hOb.trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlog]) hlg _) hCb.le).trans hCbK) hp₀)
  have hsum := matrix_union_delete Op Ob Og K ℓ (likelihoodScale N) ag Λ₀ hK hlog₁ hp₀ hag hΛ₀ hΛ₀K hOp hOb' hOg
  refine ⟨O,?_,?_⟩
  · have he : (2+36*(ag+31)*matrixDelK)*K^2*ℓ^2=Cd*ℓ^(2*mK+2) :=
      matrix_delete_eq (2+36*(ag+31)*matrixDelK) K₀ ℓ mK
    have hc : Cd≤C := le_add_of_nonneg_left (add_nonneg hK₀₀.le hCbudget.le)
    have H := matrix_poly_bound Cd C ℓ (2*mK+2) m hc hC.le hlog₁ (by unfold m; omega)
    calc
      _≤((2+36*(ag+31)*matrixDelK)*K^2*ℓ^2)*likelihoodScale N := hsum
      _=(Cd*ℓ^(2*mK+2))*likelihoodScale N := congrArg (fun x:ℝ=>x*likelihoodScale N) he
      _≤_ := mul_le_mul_of_nonneg_right H hp₀
  intro S hS hPrior
  have hS₀ : S⊆S₀ := fun i hi=>(Finset.mem_sdiff.mp (hS hi)).1
  have hSO : ∀ i∈S,i∉O := fun i hi=>(Finset.mem_sdiff.mp (hS hi)).2
  have hSo : S⊆S₀\Oo := fun i hi=>Finset.mem_sdiff.mpr ⟨hS₀ hi,fun h=>hSO i hi
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))⟩
  have hShS : S⊆Sh := fun i hi=>by
    by_contra h
    exact hSO i hi (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_compl.mpr h))))
  have hSb : ∀ i∈S,i∉Ob := fun i hi h=>hSO i hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hSg : S⊆S₀\Og := fun i hi=>Finset.mem_sdiff.mpr ⟨hS₀ hi,fun h=>hSO i hi (Finset.mem_union_right _ h)⟩
  have hRet := hRetO S hSo
  obtain ⟨S',hSS,hCo'⟩ := hRet.coarse
  have hCoK : Co*ℓ^mo≤K := (le_add_of_nonneg_right (by positivity : 0≤Cc*ℓ^mc)).trans hCoCc
  have hCcK : Cc*ℓ^mc≤K := (le_add_of_nonneg_left (by positivity : 0≤Co*ℓ^mo)).trans hCoCc
  have hmask (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) :=
    hMask F N L (by omega) hF hOut Zh ξ hξ Sh hSh S hShS z hz
  have hFine (z : ℝ) (hz : z∈Icc (F.E.ε N) (scRho N)) (i : Fin N) (hi : i∈S) :=
    ((hmask z hz).1 i hi).trans hCcK
  obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  exact hat_matrix_local_data F L Z Yt P Bs T pad Cf cf κ ag hF hL h3 hpad hsm hlog hκ₀.le hκρ hag
    K Λ Λ₀ (Cg*ℓ^mg) Co Cb (C*ℓ^m) mo hK hΛ₀ hΛ₀K (by positivity) hCgK hCoK hCb.le hCbK'
    S₀ S S' Ob hS₀ hSS hSb hprice hCo'
    (fun i hi=>(hRet.row i hi).trans hCoK)
    (hat_matrix_prior_mono F L Z Yt κ _ K S₀ S hCpK (ht.trans_le hth).le hPrior)
    (fun hf ht z hz=>hRetg' S hSg K hK₀' hf ht (fun z hz=> (hmask z hz).2) z hz)
    hFine (fun z hz i hi j hj=>hSmall F N L (by omega) hF hOut Zh ξ hξ Sh hSh i (hShS hi) j (hShS hj) z hz)
    hκ'ρ hcount hcap hΛK hBud hBud' hKCoef

end ChaosF.Proofs
