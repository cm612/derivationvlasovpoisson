module
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterKernel
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterProduct

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical StepRest
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- CC4: both directions of the reference pair impulse are dominated by
the same dyadic encounter price. All local sources of surviving centres
are included, independently of which centres have been omitted. -/
theorem encounter_prices (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∑ i ∈ S, ∑ k ∈ localSet (stepSide tuning N) φ a b Z i,
          (min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖ (1+2*B*(spacingD N)^2))^2) ≤
            C*logScale N^K*spacingD N := by
  by_cases hCd : 0<Cdata
  swap
  · exact ⟨1,one_pos,0,0,fun N hN hN2 f hf => (hCd hf.C_pos).elim⟩
  obtain ⟨Cg,hCg,Kg,Ng,hG⟩ := local_degree_base δ σ T pad Cdata cdata (a₀+1) tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨M,hM,Nm,hMker⟩ := encounter_kernel δ σ T pad Cdata cdata Cg hδ hδ' hσ (by linarith) hCg hCd
  let C := Cg+4*Real.exp 1*M+16*(a₀+3)*Cg+1
  let K := max Kg 4
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,K,max Ng Nm,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen back
  let D := spacingD N
  let L := logScale N
  let p := likelihoodScale δ N
  let q := charge N
  let n := ⌈(a₀+2)*p⌉₊
  let θ := D/p
  let m := M*q^2*D*L^4
  have hD : 0<D := spacingD_pos (by omega)
  have hL : 1≤L := step_logScale_one_le hN2
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hθ : 0<θ := div_pos hD (by linarith)
  have hm : 0≤m := by unfold m;positivity
  have hq : 0≤q := by unfold q charge;positivity
  have hnN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hnlo : (a₀+2)*p≤(n:ℝ) := Nat.le_ceil _
  have hnup : (n:ℝ)≤(a₀+3)*p := by
    have h := Nat.ceil_lt_add_one (show 0≤(a₀+2)*p by positivity)
    change (n:ℝ)<(a₀+2)*p+1 at h
    linarith
  have hn : 1≤n := by
    have h : 1≤(n:ℝ) := by nlinarith only [hnlo,ha₀,hp,mul_nonneg ha₀.le (by linarith : 0≤p)]
    exact_mod_cast h
  have hlenD : b-a≤D := hlen.trans ((mul_le_of_le_one_left (mul_nonneg ht.1.le hD.le) ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hdD : stepSide tuning N≤D := mul_le_of_le_one_left hD.le ht.2.1
  have hb' : b∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b (stop_padded hf hb')).1
  obtain ⟨Gd,hGd,hDeg⟩ := hG N (by omega) hN2 f hf φ hφ a b ha hb hlen
  obtain ⟨V,hVm,hVs,⟨BV,hBV,hV⟩,hmean,hdom⟩ := hMker N (by omega) hN2 f hf φ hφ a b ha hb hlenD
  obtain ⟨Gv,hGvm,hGvp,hVal⟩ := encounter_product_budget (markLaw f b) hn V hVm BV m hBV hm hV hmean
  let F := fun z z' : Phase=>if θ<V z z' then (1:ℝ) else 0
  have hFm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_const hVm) measurable_const measurable_const
  have hF (z z' : Phase) : 0≤F z z' ∧ F z z'≤1 := by unfold F;split_ifs <;> norm_num
  obtain ⟨Gb,hGbm,hGbp,hFlag⟩ := encounter_product_budget (markLaw f b) hn F hFm 1 (m/θ) (by norm_num)
    (div_nonneg hm hθ.le) hF (encounter_flag_mean (markLaw f b) V hVm BV m θ hθ hV hmean)
  have hconf (G : Set (Config N)) (hGm : MeasurableSet G)
      (hGp : (Measure.pi fun _ : Fin N=>markLaw f b) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ)))) :
      SampleGood δ (a₀+1+1) 1 (productLaw f b N) G := by
    refine ⟨hGm,?_⟩
    rw [(markLaw_facts hf b (stop_padded hf hb')).2 N]
    exact hGp.trans (ENNReal.ofReal_le_ofReal (by rw [one_mul];exact Real.exp_le_exp.mpr (by linarith)))
  have hGbv := sampleGood_two_confidence δ (a₀+1) hδ' hN2 _ _ _
    (hconf Gv hGvm hGvp) (hconf Gb hGbm hGbp)
  refine ⟨Gd∩(Gv∩Gb),sampleGood_two_confidence δ a₀ hδ' hN2 _ _ _ hGd hGbv,?_⟩
  intro Z hZ
  obtain ⟨R,S,hSc,hclean,hspeed,hdeg⟩ := hDeg Z hZ.1
  let v := fun e : Fin N × Fin N => encounterPairValue V e Z
  have hv (e : Fin N × Fin N) : 0≤v e := by unfold v encounterPairValue;split_ifs <;> first | exact le_rfl | exact (hV _ _).1
  have hqN : (N:ℝ)^2*q^2=1 := by unfold q charge;field_simp
  have hmV : (N:ℝ)^2*m=M*D*L^4 := by
    unfold m
    rw [show (N:ℝ)^2*(M*q^2*D*L^4)=(N:ℝ)^2*q^2*(M*D*L^4) by ring,hqN,one_mul]
  have hmB : (N:ℝ)^2*(m/θ)=M*L^4*p := by
    rw [← mul_div_assoc,hmV]
    unfold θ
    field_simp [hD.ne',show p≠0 by linarith]
  have hflagEq (e : Fin N × Fin N) : encounterPairValue F e Z=(if θ<v e then 1 else 0) := by
    by_cases he : e.1=e.2 <;> simp [v,encounterPairValue,F,he,hθ.not_gt]
  have hVal' := hVal Z hZ.2.1
  have hFlag' := hFlag Z hZ.2.2
  rw [hmV] at hVal'
  rw [hmB] at hFlag'
  simp_rw [hflagEq] at hFlag'
  obtain ⟨S',hSsub,hS',hprice⟩ := encounter_price_selection φ a b (stepSide tuning N) Z R S (Cg*L^Kg) (by positivity)
    hclean hdeg v hv θ hθ.le (M*D*L^4) (M*L^4*p) n hVal' hFlag'
  have hpow1 : L^Kg≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpow2 : L^4≤L^K := pow_le_pow_right₀ hL (le_max_right _ _)
  have hpow1' := mul_le_mul_of_nonneg_left hpow1 hCg.le
  have hpow2' := mul_le_mul_of_nonneg_left hpow2 hM.le
  have hn' := mul_le_mul hnup hpow1' (by positivity) (by positivity : 0≤(a₀+3)*p)
  refine ⟨S',?_,?_⟩
  · change ((N-S'.card:ℕ):ℝ)≤C*L^K*p
    unfold C
    nlinarith only [hSc,hS',hn',mul_le_mul_of_nonneg_right hpow1' (by positivity : 0≤p),
      mul_le_mul_of_nonneg_right hpow2' (show 0≤4*Real.exp 1*p by positivity),show 0≤L^K*p by positivity]
  · have hsum : (∑ i∈S',∑ j∈localSet (stepSide tuning N) φ a b Z i,
        (min ‖impulseAtEnd δ σ N back f φ a b (Z i) (Z j)‖ (1+2*B*D^2))^2)≤
          ∑ i∈S',∑ j∈localSet (stepSide tuning N) φ a b Z i,v (i,j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hclean' := hclean i (hSsub hi)
      have hloc := (Finset.mem_filter.mp hj).2
      have hc : contactPair φ a b D (Z i) (Z j) := by
        obtain ⟨t,ht,hd⟩ := hloc.2
        exact ⟨t,ht,hd.trans_le hdD⟩
      have hV' := hdom (Z i) (Z j) (hspeed i hclean'.1) (hspeed j (hclean'.2 j hj)) hc back
      apply (pow_le_pow_left₀ (le_min (norm_nonneg _) (by positivity)) (min_le_left _ _) 2).trans
      simpa [v,encounterPairValue,hloc.1.symm] using hV'
    refine hsum.trans (hprice.trans ?_)
    have he : (n:ℝ)*(Cg*L^Kg)*θ≤(a₀+3)*Cg*L^K*D := by
      have h := mul_le_mul_of_nonneg_right hn' hθ.le
      have he : (a₀+3)*p*(Cg*L^K)*θ=(a₀+3)*Cg*L^K*D := by unfold θ;field_simp [show p≠0 by linarith]
      rwa [he] at h
    change _≤C*L^K*D
    unfold C
    nlinarith only [he,mul_le_mul_of_nonneg_right hpow2' (show 0≤2*Real.exp 1*D by positivity),
      show 0≤(Cg+2*Real.exp 1*M+8*(a₀+3)*Cg+1)*L^K*D by positivity]

end RepulsiveChaos.RestartRest
