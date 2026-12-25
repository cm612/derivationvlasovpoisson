module
public import ChaosF.Section5.Proofs.LightFinalRates
public import ChaosF.Section5.Proofs.LightNearFullCover

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem light_rows_proof (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let Λ := C * logScale N ^ m
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ Λ * likelihoodScale N ∧
        ∃ Cs₀ : Finset Pos, (Cs₀ : Set Pos) ⊆ posGrid N ∧ (Cs₀.card : ℝ) ≤ Λ * likelihoodScale N ∧
        ∃ (n : ℕ) (y Bv : Fin n → ℝ) (Cs : Fin n → Finset Pos), (n : ℝ) ≤ Λ ∧
          (∀ l, y l ∈ Icc (scH N) 1 ∧ (∃ k : ℕ, y l = 2⁻¹ ^ k) ∧ aTh N ≤ Bv l ∧ Bv l ≤ Λ * bStar' N ∧ (Cs l : Set Pos) ⊆ posGrid N ∧
            ((Cs l).card : ℝ) ≤ Λ * (likelihoodScale N / (N * y l * Bv l ^ 2) + likelihoodScale N / (N * y l ^ 2 * Bv l))) ∧
          ∀ i ∈ Dᶜ, ¬ InBalls (Λ * scH N) Cs₀ (w i).1 →
            ‖∑ k ∈ (Finset.univ.erase i).filter (fun k => ‖coefA I E back M w i k‖ ≤ tStar N), coefA I E back M w i k‖ ≤
              Λ * (tStar N + ∑ l, if InBalls (Λ * y l) (Cs l) (w i).1 then scH N * Bv l else 0) := by
  by_cases hp : 0<pad
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hp hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0<cf
  swap
  · exact ⟨1,one_pos,0,2,fun E hE=>(hcf hE.data.c_pos).elim⟩
  obtain ⟨χ,hχ⟩ := RepulsiveChaos.radialCutoff_exists
  let a' := a+4
  have ha' : 0<a' := by unfold a'; linarith
  obtain ⟨Cn,hCn,Nn,hNear⟩ := light_near_full_cover χ hχ T pad Cf cf a' CM hp hCf ha' hcf
  obtain ⟨Cp,hCp,mp,Np,hCoef⟩ := coef_lists_proof T pad Cf cf a' CM ha'
  obtain ⟨Cf',hCf',Nf,hFar⟩ := light_far_catalogue χ hχ T pad Cf cf a' ha' hCf hcf
  obtain ⟨Nt,hTail⟩ := light_tail_event χ hχ T pad Cf cf a' ha'
  obtain ⟨Cb,hCb,Nb,hClip⟩ := light_near_mean_bias χ hχ T pad Cf cf CM hp hCf hcf
  obtain ⟨Cm,hCm,hMean⟩ := light_full_mean_bias Cf cf hCf
  let c := max 1 CM
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Na,hAbs⟩ := coef_large_absorb 0 (c*(1+2*Cf)) (by norm_num) (by positivity)
  obtain ⟨Nh,hNh⟩ := visit_tau_small (pad/2) (by positivity)
  let P := 12*(a'+13)+1
  let Rn := 9*(1+Cf)+1
  let Rf := 14+4*Cf
  let C := 1+Cn+Cp+Cf'+55+Rn+Rf+P+23*c+8*c+Cb+2*c*Cm+3*Cp
  have hRn0 : 0≤Rn := by unfold Rn; positivity
  have hRf0 : 0≤Rf := by unfold Rf; positivity
  have hP0 : 0≤P := by unfold P; positivity
  have hcm0 : 0≤2*c*Cm := by positivity
  have hC : 0<C := by unfold C Rn Rf P; positivity
  let m := max 3 mp
  refine ⟨C,hC,m,max Nn (max Np (max Nf (max Nt (max Nb (max Na Nh))))),?_⟩
  intro E hE hET N hN h2 I hI ht back M hM
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hh,_,_,hq,hp0,hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hh' : 0<I.h := hI.1.symm ▸ hh
  have hh1' : I.h≤1 := hI.1.symm ▸ hh1
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hε1 : E.ε N≤1 := by unfold Env.ε coreRadius; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by linarith [hE.beta.1])
  have hpad : I.h<pad := by have he := hhτ.trans (hNh N (by omega)); rw [hI.1]; linarith
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have hcW : I.b-scH N∈paddedWindow E.T pad := by rw [←hI.1]; exact
    ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  obtain ⟨Gn,hGn,hNear'⟩ := hNear E hE hET N (by omega) h2 I hI ht back M hM
  obtain ⟨Gp,hGp,hCoef'⟩ := hCoef E hE hET N (by omega) h2 I hI ht back M hM
  obtain ⟨Gf,hGf,hFar'⟩ := hFar E hE hET N (by omega) h2 I.b hb hcW
  obtain ⟨Gt,hGt,hTail'⟩ := hTail E hE hET N (by omega) h2 I hI ht hpad back
  refine ⟨(Gn∩Gp)∩(Gf∩Gt),light_four_events a h2 hGn hGp hGf hGt,?_⟩
  intro w hw Λ
  obtain ⟨Dn,hDn,Cs₀,hCs₀,hCs₀c,hSlow,hNearRows⟩ := hNear' w hw.1.1
  obtain ⟨Dp,hDp,_,hDegree,_,_,_⟩ := hCoef' w hw.1.2
  obtain ⟨J,jm,hJ,hJ1,hJend,hjm,hJy,hBdy,Cs,hCs,hRows⟩ := hFar' w hw.2.1
  have hL := mid_logScale_one_le N h2
  have hLm : 1≤logScale N^m := one_le_pow₀ hL
  have hL1m : logScale N≤logScale N^m := by
    have he := pow_le_pow_right₀ hL (show 1≤m by unfold m; omega)
    simpa using he
  have hL2m : logScale N^2≤logScale N^m := pow_le_pow_right₀ hL (show 2≤m by unfold m; omega)
  have hL3m : logScale N^3≤logScale N^m := pow_le_pow_right₀ hL (show 3≤m by unfold m; omega)
  have hLpm : logScale N^mp≤logScale N^m := pow_le_pow_right₀ hL (le_max_right _ _)
  have hΛ : C≤Λ := by unfold Λ; exact le_mul_of_one_le_right hC.le hLm
  have hΛrad : Rn*logScale N^2≤Λ := by
    unfold Λ
    exact mul_le_mul (by unfold C; linarith [hCn,hCp,hCf',hCb,hCm,hc,hRf0,hP0,hcm0]) hL2m (by positivity) hC.le
  have hΛfar : (10+4*logScale N^2+4*Cf)≤Λ := by
    have he : (10+4*logScale N^2+4*Cf)≤Rf*logScale N^2 := by
      unfold Rf
      nlinarith [mul_nonneg (show 0≤10+4*Cf by positivity) (sub_nonneg.mpr (one_le_pow₀ hL : 1≤logScale N^2))]
    refine he.trans ?_
    unfold Λ
    exact mul_le_mul (by unfold C; linarith [hCn,hCp,hCf',hCb,hCm,hc,hRn0,hP0,hcm0]) hL2m (by positivity) hC.le
  have hCfC : Cf'≤C := by unfold C; linarith [hCn,hCp,hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]
  have hCfΛ : Cf'≤Λ := hCfC.trans hΛ
  let D := Dn∪Dp
  let n := Fintype.card (Fin J × Fin jm)
  let e : Fin n ≃ Fin J × Fin jm := (Fintype.equivFin _).symm
  let y : Fin n→ℝ := fun l=>lightFarRadius (e l).1.val
  let Bv : Fin n→ℝ := fun l=>aTh N*2^(e l).2.val
  let Cs' : Fin n→Finset Pos := fun l=>Cs (e l).1 (e l).2
  refine ⟨D,?_,Cs₀,hCs₀,?_,n,y,Bv,Cs',?_,?_,?_⟩
  · have hd : (D.card:ℝ)≤(Dn.card:ℝ)+(Dp.card:ℝ) := by unfold D; exact_mod_cast card_union_le Dn Dp
    refine hd.trans ((add_le_add hDn hDp).trans ?_)
    have he1 := mul_le_mul_of_nonneg_left hLm hCn.le
    have he2 := mul_le_mul_of_nonneg_left hLpm hCp.le
    have he3 : Cn+Cp≤C := by unfold C; linarith [hCf',hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]
    unfold Λ
    exact (by nlinarith only [mul_le_mul_of_nonneg_right he1 hp0.le,mul_le_mul_of_nonneg_right he2 hp0.le] :
      Cn*likelihoodScale N+Cp*logScale N^mp*likelihoodScale N≤(Cn+Cp)*logScale N^m*likelihoodScale N).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he3 (by positivity)) hp0.le)
  · have he : Cn≤C := by unfold C; linarith [hCp,hCf',hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]
    exact hCs₀c.trans (mul_le_mul_of_nonneg_right (he.trans hΛ) hp0.le)
  · have hncard : (n:ℝ)≤55*logScale N^2 := by
      simp only [n,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      exact (mul_le_mul hJ hjm (by positivity) (by positivity)).trans_eq (by ring)
    exact hncard.trans (by unfold Λ; exact mul_le_mul (by unfold C; linarith [hCn,hCp,hCf',hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]) hL2m (by positivity) hC.le)
  · intro l
    have hy := hJy (e l).1
    have hB0 : 0<aTh N := (inv_pos.mpr hn).trans_le (light_far_scale_floor N h2).2
    have hBv : aTh N≤Bv l := by unfold Bv; exact le_mul_of_one_le_right hB0.le (one_le_pow₀ (by norm_num))
    have hbs : 0≤bStar' N := by unfold bStar'; positivity
    refine ⟨hy,⟨(e l).1.val,rfl⟩,hBv,(hBdy _).trans (mul_le_mul_of_nonneg_right hCfΛ hbs),(hCs _ _).1,?_⟩
    have hyl : 0<y l := hh.trans_le hy.1
    have hBl : 0<Bv l := hB0.trans_le hBv
    have hcc := (hCs (e l).1 (e l).2).2
    change ((Cs' l).card:ℝ)≤_
    refine hcc.trans ?_
    change Cf'*likelihoodScale N*(1/((N:ℝ)*y l*(Bv l)^2)+1/((N:ℝ)*(y l)^2*Bv l))≤_
    calc
      _ = Cf'*(likelihoodScale N/((N:ℝ)*y l*(Bv l)^2)+likelihoodScale N/((N:ℝ)*(y l)^2*Bv l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCfΛ (by positivity)
  intro i hi hno
  have hnot : i∉D := mem_compl.mp hi
  have hin : i∉Dn := fun hi'=>hnot (mem_union_left _ hi')
  have hip : i∉Dp := fun hi'=>hnot (mem_union_right _ hi')
  have hnearfar : ¬InBalls (Rn*logScale N^2*I.h) Cs₀ (w i).1 := by
    intro ⟨x,hx,hd⟩
    exact hno ⟨x,hx,hd.trans (by rw [hI.1]; exact mul_le_mul_of_nonneg_right hΛrad hh.le)⟩
  obtain ⟨hfast,hnear⟩ := hNearRows i hin hnearfar
  obtain ⟨hxi,hvi⟩ := hSlow i hin
  let W := fun k : Fin J=>∑ j : Fin jm,if InBalls ((10+4*logScale N^2+4*Cf)*lightFarRadius k.val) (Cs k j) (w i).1 then aTh N*2^j.val else 0
  let S := ∑ l : Fin n,if InBalls (Λ*y l) (Cs' l) (w i).1 then scH N*Bv l else 0
  have hA0 : 0<aTh N := (inv_pos.mpr hn).trans_le (light_far_scale_floor N h2).2
  have ht0 := (coef_large_scales N h2).1
  have hS0 : 0≤S := by unfold S Bv; apply sum_nonneg; intro l _; split_ifs <;> positivity
  have hW : I.h*(∑ k,W k)≤S := by
    have he : S=∑ k : Fin J,∑ j : Fin jm,if InBalls (Λ*lightFarRadius k.val) (Cs k j) (w i).1 then scH N*(aTh N*2^j.val) else 0 := by
      unfold S
      rw [Fintype.sum_equiv e _ (fun γ : Fin J×Fin jm=>if InBalls (Λ*lightFarRadius γ.1.val) (Cs γ.1 γ.2) (w i).1 then scH N*(aTh N*2^γ.2.val) else 0) (fun l=>rfl),Fintype.sum_prod_type]
    rw [he,hI.1,mul_sum]
    apply sum_le_sum
    intro k _
    unfold W
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hmem : InBalls ((10+4*logScale N^2+4*Cf)*lightFarRadius k.val) (Cs k j) (w i).1
    · have hmem' : InBalls (Λ*lightFarRadius k.val) (Cs k j) (w i).1 := by
        obtain ⟨x,hx,hd⟩ := hmem
        exact ⟨x,hx,hd.trans (mul_le_mul_of_nonneg_right hΛfar (light_far_radius_pos _).le)⟩
      simp [hmem,hmem']
    · rw [if_neg hmem,mul_zero]
      split_ifs
      · positivity
      · rfl
  have hcomp := light_compact_impulse_rows hχ hE h2 I hI ht' hε hh' hh1' back J jm
    (hI.1.symm ▸ hJend) (fun k hk=>hI.1.symm ▸ (hJy ⟨k,hk⟩).1) Cs w i
    (fun u hu k=>by
      have hu' : u∈Icc (I.b-scH N) I.b := ⟨by linarith [ht.length,hI.1,hu.1],hu.2⟩
      rw [hI.1]
      exact hRows i hxi hvi u hu' k)
  have htail := hTail' w hw.2.2 i
  have hAbs' := (hAbs N (by omega) h2).2
  have hqsmall : charge N/scH N≤tStar N := by
    have hcc : 1≤c*(1+2*Cf) := by unfold c; nlinarith [le_max_left (1:ℝ) CM,mul_nonneg (show 0≤max 1 CM by positivity) hCf.le]
    exact (le_mul_of_one_le_left (by positivity) hcc).trans hAbs'
  have hfarrec := light_receive_far hχ hE h2 I ht' hh' hpad hε back M hM w i
  have hfarB : ‖∑ j∈univ.erase i,((M (w i) (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back (w i) (w j)))-
      ∫ v,M (w i) (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back (w i) v) ∂(RepulsiveChaos.markLaw E.f I.b))‖≤
      c*(23*logScale N*tStar N+8*S) := by
    refine hfarrec.trans (mul_le_mul_of_nonneg_left (add_le_add hcomp htail |>.trans ?_) hc.le)
    rw [hI.1] at hcomp hW ⊢
    change 4*(J:ℝ)*tStar N+8*scH N*(∑ k,W k)+2*charge N/scH N+tStar N≤23*logScale N*tStar N+8*S
    rw [show 2*charge N/scH N=2*(charge N/scH N) by ring]
    nlinarith only [hW,hqsmall,mul_le_mul_of_nonneg_right hJ (show 0≤4*tStar N by positivity [ht0]),
      mul_nonneg (sub_nonneg.mpr hL) ht0.le]
  have hdeg : (((univ.erase i).filter (fun j=>tStar N<‖coefA I E back M w i j‖)).card:ℝ)≤Cp*logScale N^mp := by
    refine (show (((univ.erase i).filter (fun j=>tStar N<‖coefA I E back M w i j‖)).card:ℝ)≤
      ((univ.filter (fun j=>tStar N<‖coefA I E back M w i j‖∨tStar N<‖coefA I E back M w j i‖)).card:ℝ) by
      exact_mod_cast Finset.card_le_card (show (univ.erase i).filter (fun j=>tStar N<‖coefA I E back M w i j‖)⊆
        univ.filter (fun j=>tStar N<‖coefA I E back M w i j‖∨tStar N<‖coefA I E back M w j i‖) from
        fun j hj=>mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hj).2⟩)).trans (hDegree i (mem_compl.mpr hip))
  have hclip := hClip E hE hET N (by omega) h2 I hI ht back M hM (w i)
  have hmean := hMean E pad hE N h2 I ht' hh' hpad hε hε1 back (w i)
  have hCapScale : max 1 CM*(1+2*Cf)*(charge N/I.h)≤tStar N := by rw [hI.1]; exact hAbs'
  have hcap (v : Phase) := (light_far_pair_cap hχ hE h2 I ht' hh' hh1' hpad hε back M hM (w i) v).trans hCapScale
  have hfinal := light_actual_small_row hχ hE h2 I ht' hh' hh1' hpad hε back M hM w i
    (Cp*logScale N^mp) (P*logScale N*tStar N) (c*(23*logScale N*tStar N+8*S))
    (Cb*logScale N^3*tStar N) (Cm*charge N*I.h*((E.ε N)^2+charge N)) (by positivity) (by positivity)
    hfast hcap hdeg hnear hfarB hclip hmean
  have hmeanscale := light_mean_scale hE N h2 Cm c hCm.le hc.le hqsmall
  refine hfinal.trans ?_
  have hbase : P+23*c+Cb+2*c*Cm+3*Cp≤C := by
    unfold C
    linarith [hCn,hCp,hCf',hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]
  have hpart : (P+23*c)*logScale N+Cb*logScale N^3+2*c*Cm+3*Cp*logScale N^mp≤Λ := by
    unfold Λ
    have h₁ := mul_le_mul_of_nonneg_left hL1m (show 0≤P+23*c by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hL3m hCb.le
    have h₃ := mul_le_mul_of_nonneg_left hLm (show 0≤2*c*Cm by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hLpm (show 0≤3*Cp by positivity)
    have he := mul_le_mul_of_nonneg_right hbase (by positivity : 0≤logScale N^m)
    nlinarith only [h₁,h₂,h₃,h₄,he]
  have hcoeffC : 8*c≤C := by unfold C; linarith [hCn,hCp,hCf',hCb,hCm,hc,hRn0,hRf0,hP0,hcm0]
  have hcoeff : 8*c≤Λ := hcoeffC.trans hΛ
  rw [hI.1]
  change P*logScale N*tStar N+c*(23*logScale N*tStar N+8*S)+Cb*logScale N^3*tStar N+
    (N:ℝ)*c*(Cm*charge N*scH N*((E.ε N)^2+charge N))+3*tStar N*(Cp*logScale N^mp)≤Λ*(tStar N+S)
  nlinarith only [hmeanscale,mul_le_mul_of_nonneg_right hpart ht0.le,mul_le_mul_of_nonneg_right hcoeff hS0]

end ChaosF.Proofs
