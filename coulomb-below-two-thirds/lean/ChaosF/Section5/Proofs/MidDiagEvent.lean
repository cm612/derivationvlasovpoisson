module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidDiagWeight

@[expose] public section
namespace ChaosF.Proofs
open S5 Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The diagonal test is on the bounded capped kernel (not the
uncapped absolute impulse). The event can be used for every sublist
of the resulting retained receiver list. -/
theorem mid_diag_event (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0<a) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ t∈Icc 0 T,
      ∀ Q : Piece,Q.Ok N Bs→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
          ∀ w∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
            (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,midDiagWeight Q E N A Cf CM t (w i) (w j))≤
              (N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  obtain ⟨Cd,Cw,hCd,hCw,Nw,hw⟩ := mid_diag_weight Bs T pad Cf cf A CM hA
  obtain ⟨Co,hCo,k,No,ho⟩ := visit_gram_omit (α:=Phase) (a+1) Cw (by positivity) hCw
  let d := eta/200
  have hd : 0<d := by norm_num [d,eta]
  let C := 2*Real.exp 1*Cd+320*(a+2)*Co
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C d 1 (k+2) hd one_pos)
  refine ⟨Co,hCo,k,d,hd,Nw+No+Na,?_⟩
  intro E hE hET N hNN hN t ht Q hQ
  let p := likelihoodScale N
  let L := logScale N
  let h := scH N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hL : 1≤L := mid_logScale_one_le N hN
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have hU : 0<Q.U N := by unfold Piece.U charge; positivity
  have hq : 0<charge N := by unfold charge; positivity
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1,hET,hE.data.pad_pos],by linarith [ht.2,hET,hE.data.pad_pos]⟩
  let μ := markLaw E.f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let W := Q.I E N A t
  let K := midDiagWeight Q E N A Cf CM t
  obtain ⟨_,_,hv,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  let b := Real.sqrt (scH N/likelihoodScale N)
  have hb : 0≤b := Real.sqrt_nonneg _
  have hts : 0≤tStar N := (coef_large_scales N hN).1.le
  let b' := min b (2*(Q.ell+tStar N))
  let B := Q.U N/Q.ell*b'
  have hB : 0≤B := mul_nonneg (div_nonneg hU.le hell.le) (le_min hb (by positivity))
  obtain ⟨hWm,hWb,hWs,hWr,hKm,hKb,hKs,hKr⟩ := hw E hE hET N (by omega) hN t ht Q hQ
  obtain ⟨Go,hGom,hGop,hGo⟩ := ho N (by omega) hN μ W (Q.m N) hm hWm hWs hWb hWr
  let n := ⌈(a+1)*p⌉₊
  have hn1' : 1≤n := by
    have hh : (1:ℝ)≤n := (show (1:ℝ)≤(a+1)*p by nlinarith [mul_nonneg ha.le (zero_le_one.trans hp)]).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hnB : (n:ℝ)≤(a+2)*p := by
    have hh := Nat.ceil_lt_add_one (show 0≤(a+1)*p by positivity)
    nlinarith only [hh,hp]
  have hnA : (a+1)*p≤(n:ℝ) := Nat.le_ceil _
  let M := Cd*L^2*h/(N:ℝ)^2
  obtain ⟨Gt,hGtm,hGtp,hGt⟩ := coef_pair_budget μ K (B*Cw) M (by positivity) (by positivity)
    hKm (fun x y=>⟨(hKb x y).1,(hKb x y).2.trans (mul_le_mul_of_nonneg_left (hWb x y).2 hB)⟩)
    hKr N n hn1'
  have hGtp' : productLaw E.f t N Gtᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) :=
    hGtp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hnA])))
  refine ⟨Go∩Gt,⟨hGom.inter hGtm,?_⟩,?_⟩
  · rw [compl_inter]
    change (Measure.pi (fun _ : Fin N=>μ)) (Goᶜ∪Gtᶜ)≤_
    simpa only [one_mul] using (measure_union_le Goᶜ Gtᶜ).trans ((add_le_add hGop hGtp').trans (confidence_two le_rfl hp))
  · intro w hw
    obtain ⟨D,hD,hrow,_⟩ := hGo w hw.1
    refine ⟨D,hD,?_⟩
    let J := B*(Co*L^k*(1+Q.m N))
    have hrow' (i : Fin N) : ∑ j∈Dᶜ.erase i,B*W (w i) (w j)≤J := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i) hB
    have htest := central_diag_pair_apply w (fun x y=>B*W x y) K hKb hKs Dᶜ
      (show 0≤J by dsimp [J]; positivity) hrow' ((N:ℝ)^2*M) n (hGt w hw.2)
    have hes : 0≤eStar N := by unfold eStar a0 charge scD scd powScale; positivity
    have hcap : b'≤2*min (Q.ell+tStar N+eStar N) (b+tStar N+eStar N) := by
      unfold b'
      rw [mul_min_of_nonneg _ _ (by norm_num : 0≤(2:ℝ))]
      exact le_min ((min_le_right _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
    have hscale : B*(1+Q.m N)≤40*h*(N:ℝ)^(-(eta/100)) := by
      calc
        _ = Q.U N/Q.ell*(1+Q.m N)*b' := by unfold B; ring
        _ ≤ Q.U N/Q.ell*(1+Q.m N)*(2*min (Q.ell+tStar N+eStar N) (b+tStar N+eStar N)) :=
          mul_le_mul_of_nonneg_left hcap (by positivity)
        _ = 2*(Q.U N/Q.ell*(1+Q.m N)*min (Q.ell+tStar N+eStar N) (b+tStar N+eStar N)) := by ring
        _ ≤ _ := ((mul_le_mul_of_nonneg_left (mid_linear_cap_scale hN hQ) (by norm_num)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])) (by positivity))
    have hJ : J≤40*Co*L^k*h*(N:ℝ)^(-(eta/100)) := by
      have ht := mul_le_mul_of_nonneg_left hscale (show 0≤Co*L^k by positivity)
      dsimp [J]
      nlinarith only [ht]
    have hM : (N:ℝ)^2*M=Cd*L^2*h := by dsimp [M]; field_simp
    rw [hM] at htest
    have hneg : (N:ℝ)^(-(eta/100))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    have hpf : 1≤p*(N:ℝ)^(-(eta/100)) := by
      unfold p likelihoodScale
      rw [←Real.rpow_add hn]
      exact Real.one_le_rpow hn1 (by norm_num [eta])
    have hterm₁ : 2*Real.exp 1*(Cd*L^2*h)≤2*Real.exp 1*Cd*L^(k+2)*(p*h)*(N:ℝ)^(-(eta/100)) := by
      calc
        _ ≤ 2*Real.exp 1*Cd*L^(k+2)*h := by
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : 2≤k+2)) (show 0≤2*Real.exp 1*Cd by positivity)) hh.le
          nlinarith only [hh]
        _ ≤ _ := by have hh := le_mul_of_one_le_right (show 0≤2*Real.exp 1*Cd*L^(k+2)*h by positivity) hpf; nlinarith only [hh]
    have hterm₂ : 8*(n:ℝ)*J≤320*(a+2)*Co*L^(k+2)*(p*h)*(N:ℝ)^(-(eta/100)) := by
      calc
        _ ≤ 8*((a+2)*p)*(40*Co*L^k*h*(N:ℝ)^(-(eta/100))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnB (by norm_num)) hJ (by dsimp [J]; positivity) (by positivity)
        _ ≤ _ := by
          have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : k≤k+2))
            (show 0≤320*(a+2)*Co*(p*h)*(N:ℝ)^(-(eta/100)) by positivity)
          nlinarith only [ht]
    have habs := hNa N (by omega)
    have hpower : (N:ℝ)^(-d)*(N:ℝ)^(-d)=(N:ℝ)^(-(eta/100)) := by
      rw [←Real.rpow_add hn]
      congr 1
      dsimp [d]
      ring
    have hA' : C*L^(k+2)*(N:ℝ)^(-d)≤1 := by exact habs
    refine htest.trans ((add_le_add hterm₁ hterm₂).trans ?_)
    calc
      _ = (C*L^(k+2)*(N:ℝ)^(-d))*((N:ℝ)^(-d)*(p*h)) := by rw [←hpower]; dsimp [C]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hA'

end ChaosF.Proofs
