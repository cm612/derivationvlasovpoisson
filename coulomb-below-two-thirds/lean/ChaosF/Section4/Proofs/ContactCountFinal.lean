module
public import ChaosF.Section4.Proofs.ContactBlockFinal
public import ChaosF.Section4.Proofs.ContactTouched

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

/-- Frame-level contact_count, counting entire physical components,
not merely edges incident with the fixed set. -/
theorem contact_count_proof (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos)
    (hSigned : Work.SignedUnif) (hFixed : Work.FixedUnif) :
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r → ∀ l<nSteps (blockLen T N) te,
        ∑ j∈(Finset.range (nSteps (innerLen T N) te)).filter (fun j=>j/(nOuter T N*nInner T N)=l),
          (((R.inner E Z te j).touched Z).card:ℝ)≤C*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N)) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C,hC,m,mt,n₁,hblock⟩ := block_contacts_proof T pad Cf cf (a+1) (by linarith) r hr hSigned hFixed
  obtain ⟨Cr,hCr,mr,m₁,mtr,n₂,hreg⟩ := regular_components_proof T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨n₃,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨c,hc,n₄,hscale⟩ := block_count_scales_proof
  obtain ⟨n₅,hn₅⟩ := mk_absorb 2 c hc
  let C' := 2*(r.CR+(1+(m₁:ℝ))*Cr)+(m₁:ℝ)*C
  refine ⟨C',by unfold C'; positivity [show 0<r.CR by linarith [hr.1]],m+mr,max mt mtr+1,n₁+n₂+n₃+n₄+n₅,?_⟩
  intro E hE hET N hN hN2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by unfold eta; norm_num)
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN2 (a:=a) (a':=a+1) (by linarith)
    (hblock E hE hET N (by omega) hN2) (hreg E hE hET N (by omega) hN2) hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun l hl
  obtain ⟨hBlock,hReg⟩ := hAll te hte Z hZ hPass
  let K := nOuter T N*nInner T N
  let h := innerLen T N
  let J := (Finset.range (nSteps h te)).filter (fun j=>j/K=l)
  let I := R.inner E Z te
  have hpart' := hpart N (by omega)
  have hlen := hpart'.2.2.2.2.2.1
  have hH0 : 0<scH N := by unfold scH powScale; positivity
  have hBig0 : 0<scBigH N := by unfold scBigH powScale; positivity
  have hHc : 0<hc' N := (contact_block_basic_scales N (by omega)).2.2.2.1
  have hh : 0<h := (by positivity : 0<scH N/2).trans_le hlen.1
  have hK : 0<K := Nat.mul_pos (Nat.succ_le_iff.mp hpart'.1) (Nat.succ_le_iff.mp hpart'.2.1)
  have hparts : blockLen T N=(K:ℝ)*h := by
    calc
      _ = (nOuter T N:ℝ)*outerLen T N := hpart'.2.2.2.2.2.2.2.1
      _ = (nOuter T N:ℝ)*((nInner T N:ℝ)*h) := by rw [←hpart'.2.2.2.2.2.2.2.2]
      _ = _ := by unfold K; push_cast; ring
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNpow : (N:ℝ)^(-c)≤1/2 := by
    rw [Real.rpow_neg hn0.le,inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    linarith [hn₅ N (by omega)]
  have hHC : hc' N≤h := by
    calc
      _ ≤ (N:ℝ)^(-c)*scH N := (hscale N (by omega)).1
      _ ≤ (1/2:ℝ)*scH N := mul_le_mul_of_nonneg_right hNpow hH0.le
      _ = scH N/2 := by ring
      _ ≤ h := hlen.1
  have hJ (j : ℕ) (hj : j∈J) : j<nSteps h te ∧ j/K=l := by simpa [J] using hj
  have hJcard : J.card≤K := contact_block_step_card J l K (fun j hj=>(hJ j hj).2) hK
  have hk : (K:ℝ)≤2*scBigH N/scH N := by
    apply (le_div_iff₀ hH0).mpr
    have he : (K:ℝ)*h=blockLen T N := hparts.symm
    have hx := mul_le_mul_of_nonneg_left hlen.1 (show 0≤(K:ℝ) by positivity)
    linarith [hpart'.2.2.2.1.2]
  have hk' : (J.card:ℝ)≤2*scBigH N/hc' N := (by exact_mod_cast hJcard : (_:ℝ)≤K).trans
    (hk.trans (div_le_div_of_nonneg_left (by positivity) hHc (hHC.trans hlen.2)))
  have hU (j : ℕ) (hj : j∈J) : (I j).J=R.U E Z te l := by
    change R.U E Z te ⌊startOf (innerLen E.T N) j / blockLen E.T N⌋₊=_
    rw [hET]; change R.U E Z te ⌊(j:ℝ)*h/blockLen T N⌋₊=_; rw [contact_block_floor j K h (blockLen T N) hh hK hparts,(hJ j hj).2]
  have hl' : l<nSteps (blockLen E.T N) te := by simpa only [hET] using hl
  have hUcard (j : ℕ) (hj : j∈J) : ((I j).J.card:ℝ)≤r.CR*likelihoodScale N := by
    rw [hU j hj]
    exact (hRun l hl').2.2.1.trans (hRun l hl').1.k_up
  have hReg' (j : ℕ) (hj : j∈J) := (hReg R hRun j (hJ j hj).1).2
  choose Exj hcardEx hsizeEx using hReg'
  let Ex := fun j=>if hj : j∈J then Exj j hj else ∅
  have hEx (j : ℕ) (hj : j∈J) : ((Ex j).card:ℝ)≤Cr*logScale N^mr*likelihoodScale N := by unfold Ex; rw [dif_pos hj]; exact hcardEx j hj
  have hExc (j : ℕ) (hj : j∈J) (i : Fin N) (hi : i∉(I j).J) (hiEx : i∉Ex j) :
      ((I j).regComp Z i).card ≤ m₁ := by
    unfold Ex at hiEx; rw [dif_pos hj] at hiEx
    exact (hsizeEx j hj i hi hiEx).1
  have hSum := contact_touched_sum J I Z Ex m₁ (r.CR*likelihoodScale N) (Cr*logScale N^mr*likelihoodScale N)
    (C*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N))) hExc hUcard hEx (hBlock R hRun l hl)
  have hL := mid_logScale_one_le N hN2
  have hpow : 1≤logScale N^(m+mr) := one_le_pow₀ hL
  have hpm : logScale N^m≤logScale N^(m+mr) := pow_le_pow_right₀ hL (by omega)
  have hpr : logScale N^mr≤logScale N^(m+mr) := pow_le_pow_right₀ hL (by omega)
  let μ := 1+scBigH N/hc' N
  have hμ : 0≤μ := by unfold μ; positivity
  have hkμ : (J.card:ℝ)≤2*μ := hk'.trans (by unfold μ; rw [mul_div_assoc]; linarith)
  have hE0 : 0≤r.CR*likelihoodScale N+(1+(m₁:ℝ))*(Cr*logScale N^mr*likelihoodScale N) := by positivity [show 0≤r.CR by linarith [hr.1]]
  have hE1 : r.CR*likelihoodScale N+(1+(m₁:ℝ))*(Cr*logScale N^mr*likelihoodScale N)≤
      (r.CR+(1+(m₁:ℝ))*Cr)*logScale N^(m+mr)*likelihoodScale N := by
    have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith [hr.1] : 0≤r.CR) hpow) (by positivity : 0≤likelihoodScale N)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr hCr.le) (by positivity : 0≤likelihoodScale N)) (show 0≤1+(m₁:ℝ) by positivity)
    linarith only [h1,h2]
  have hseed : C*logScale N^m*(likelihoodScale N*μ)≤C*logScale N^(m+mr)*(likelihoodScale N*μ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpm hC.le) (mul_nonneg (by linarith) hμ)
  change (∑ j∈J,(((I j).touched Z).card:ℝ))≤_
  refine hSum.trans ?_
  exact (add_le_add (mul_le_mul hkμ hE1 hE0 (by positivity)) (mul_le_mul_of_nonneg_left hseed (by positivity))).trans_eq (by unfold C'; ring)
end ChaosF.Proofs
