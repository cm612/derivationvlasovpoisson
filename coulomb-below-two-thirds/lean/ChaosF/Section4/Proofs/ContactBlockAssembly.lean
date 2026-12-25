module
public import ChaosF.Section4.Proofs.ContactBlockCollection
public import ChaosF.Section4.Proofs.ContactClassAssembly
public import ChaosF.Section4.Proofs.RegularComponents
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S3 S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- Full deterministic block count from the tests made at step launches
and the class contact estimate at block scale. -/
theorem contact_block_det (T pad Cf cf : ℝ) (hT : 0<T) (r : RunConst) (hr : r.Pos)
    (C Cr Cfast Cw Cs : ℝ) (hC : 0<C) (hCr : 0<Cr) (hCfast : 0<Cfast) (hCw : 0<Cw) (hCs : 0<Cs) (m mw : ℕ) :
    ∃ C' : ℝ,0<C' ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      ∀ (Z : ℝ → Config N) (te : ℝ) (R : Run N),te∈Icc 0 T → R.Valid E Z te pad Cf cf r →
      ∀ l<nSteps (blockLen T N) te,let D := R.block E Z te l;
      (∀ j<nSteps (innerLen T N) te,let I := R.inner E Z te j;
        ∀ i,i∉I.J→∀ u∈Icc I.a I.b,‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤Step.regErr Cr N) →
      (∀ j<nSteps (innerLen T N) te,∀ i,‖Z (startOf (innerLen T N) j) i‖≤(N:ℝ)^3) →
      (∀ j<nSteps (innerLen T N) te,(∑ i∈regularFast (Z (startOf (innerLen T N) j)),(1+‖(Z (startOf (innerLen T N) j) i).2‖))≤Cfast*likelihoodScale N) →
      (∀ j<nSteps (innerLen T N) te,ContactNarrowTest (Z (startOf (innerLen T N) j)) Cw mw) →
      (∀ u∈Icc 0 te,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤Cs*likelihoodScale N) →
      (∀ (n : ℕ) (u : Fin n→ℝ) (y : Fin n→Pos) (i : Fin n→Fin N) (B V₀ V₁ M' : ℝ),
        (n:ℝ)≤(N:ℝ)^10 → 1≤M' →
        (∀ j,u j∈Icc 0 D.tf ∧ i j∈R.U E Z te l ∧ ‖(D.γ (u j) (i j)).1-y j‖≤3*rc' N ∧ SpeedClass N B V₀ V₁ (D.γ (u j) (i j)).2) →
        ContactTubes u y (hc' N/B) (20*rc' N) M' V₀ V₁ →
        (n:ℝ)≤C*logScale N^m*(M'*(likelihoodScale N*(1+scBigH N/hc' N)))) →
      (∑ j∈(Finset.range (nSteps (innerLen T N) te)).filter (fun j=>j/(nOuter T N*nInner T N)=l),
        ((contactSeeds (R.inner E Z te j) Z).card:ℝ))≤C'*logScale N^(m+mw+1)*(likelihoodScale N*(1+scBigH N/hc' N)) := by
  obtain ⟨n₁,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₂,hdata⟩ := contact_run_data T pad Cf cf r hr
  obtain ⟨n₃,hsmall⟩ := fdiff_reg_small Cr hCr.le 0
  obtain ⟨c,hc,n₄,hscale⟩ := block_count_scales_proof
  obtain ⟨n₅,hn₅⟩ := mk_absorb 2 c hc
  obtain ⟨n₆,hcat⟩ := contact_block_all_classes C Cs m hC hCs.le
  obtain ⟨n₇,hn₇⟩ := exists_nat_ge T
  let C' := 30*C*(1+2*Cw)+2*Cw+2*Cfast
  refine ⟨C',by unfold C'; positivity,n₁+n₂+n₃+n₄+n₅+n₆+n₇+3,?_⟩
  intro E hE hET N hN hN2 Z te R hte hRun l hl D hpos hbox hfast hwide hspeed hClass
  let K := nOuter T N*nInner T N
  let h := innerLen T N
  let J := (Finset.range (nSteps h te)).filter (fun j=>j/K=l)
  let I := R.inner E Z te
  have hpart' := hpart N (by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hL := mid_logScale_one_le N hN2
  have hL0 : 0≤logScale N := by linarith
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hhH : 0<scH N := by unfold scH powScale; positivity
  have hBig : 0<scBigH N := by unfold scBigH powScale; positivity
  have hlen := hpart'.2.2.2.2.2.1
  have hblock := hpart'.2.2.2.1
  have hh : 0<h := (by positivity : 0<scH N/2).trans_le hlen.1
  have hB : 0<blockLen T N := (by positivity : 0<scBigH N/2).trans_le hblock.1
  have hK : 0<K := Nat.mul_pos (Nat.succ_le_iff.mp hpart'.1) (Nat.succ_le_iff.mp hpart'.2.1)
  have hparts : blockLen T N=(K:ℝ)*h := by
    calc
      _ = (nOuter T N:ℝ)*outerLen T N := hpart'.2.2.2.2.2.2.2.1
      _ = (nOuter T N:ℝ)*((nInner T N:ℝ)*h) := by rw [←hpart'.2.2.2.2.2.2.2.2]
      _ = _ := by unfold K; push_cast; ring
  have hHc : 0<hc' N := (contact_block_basic_scales N (by omega)).2.2.2.1
  have hNpow : (N:ℝ)^(-c)≤1/2 := by
    rw [Real.rpow_neg hn0.le,inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    linarith [hn₅ N (by omega)]
  have hHC : hc' N≤h := by
    calc
      _ ≤ (N:ℝ)^(-c)*scH N := (hscale N (by omega)).1
      _ ≤ (1/2:ℝ)*scH N := mul_le_mul_of_nonneg_right hNpow hhH.le
      _ = scH N/2 := by ring
      _ ≤ h := hlen.1

  have hJ (j : ℕ) (hj : j∈J) : j<nSteps h te ∧ j/K=l := by simpa [J] using hj
  have hJcard : J.card≤K := contact_block_step_card J l K (fun j hj=>(hJ j hj).2) hK
  have hk : (K:ℝ)≤2*scBigH N/scH N := by
    apply (le_div_iff₀ hhH).mpr
    have he : (K:ℝ)*h=blockLen T N := hparts.symm
    have hK0 : 0≤(K:ℝ) := by positivity
    have hx := mul_le_mul_of_nonneg_left hlen.1 hK0
    linarith [hblock.2]
  have hk' : (J.card:ℝ)≤2*scBigH N/hc' N := (by exact_mod_cast hJcard : (_:ℝ)≤K).trans
    (hk.trans (div_le_div_of_nonneg_left (by positivity) hHc (hHC.trans hlen.2)))
  have hTN : T≤(N:ℝ) := hn₇.trans (by exact_mod_cast (show n₇≤N by omega))
  have hJpoly : (J.card:ℝ)≤(N:ℝ)^3 := by
    refine (by exact_mod_cast (Finset.card_filter_le (Finset.range (nSteps h te)) _).trans_eq (Finset.card_range _) : (_:ℝ)≤nSteps h te).trans ?_
    exact (by exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right hte.2 hh.le) : (_:ℝ)≤nSteps h T).trans (fdiff_nSteps_bound T N (by omega) hT hTN hlen.1)
  have hIstart (j : ℕ) : (I j).a=(j:ℝ)*h := by change startOf (innerLen E.T N) j = _; rw [hET]; rfl
  have hIend (j : ℕ) : (I j).b=endOf h te j := by change endOf (innerLen E.T N) te j = _; rw [hET]
  have hIab (j : ℕ) (hj : j∈J) : (I j).a≤(I j).b := by
    rw [hIstart,hIend]; unfold endOf
    exact le_min (mul_le_mul_of_nonneg_right (by linarith) hh.le)
      ((lt_div_iff₀ hh).mp (Nat.lt_ceil.mp (hJ j hj).1)).le
  have hIlen (j : ℕ) : (I j).b-(I j).a≤h := by rw [hIstart,hIend]; unfold endOf; linarith [min_le_left (((j:ℝ)+1)*h) te]
  have hIpos (j : ℕ) (hj : j∈J) (i : Fin N) (hi : i∉(I j).J) (u : ℝ) (hu : u∈Icc (I j).a (I j).b) :
      ‖(Z u i).1-((Z (I j).a i).1+(u-(I j).a)•(Z (I j).a i).2)‖ ≤ scd N/8 := by
    have he := (hsmall N (by omega) hN2).1
    simp only [pow_zero,mul_one] at he
    exact (hpos j (hJ j hj).1 i hi u hu).trans he
  have hwide' (j : ℕ) (hj : j∈J) := hwide j (hJ j hj).1
  choose Delj hDel hTube using hwide'
  let Del := fun j=>if hj:j∈J then Delj j hj else Finset.univ
  let Zs := fun j=>if j∈J then Z ((j:ℝ)*h) else (fun _=>0)
  let M := 1+2*Cw*logScale N^mw
  have hM : 1≤M := le_add_of_nonneg_right (by positivity)
  have hZs (j : ℕ) (i : Fin N) : ‖(Zs j i).1‖≤(N:ℝ)^3 := by
    by_cases hj : j∈J
    · unfold Zs; rw [if_pos hj]; exact (norm_fst_le _).trans (hbox j (hJ j hj).1 i)
    · simp [Zs,hj]
  have hTube' (j : ℕ) (x v : Pos) (hx : ‖x‖≤2*(N:ℝ)^3) (hv : ‖v‖≤2*(N:ℝ)^3)
      (u₀ : ℝ) (hu₀ : u₀∈Icc (-1:ℝ) 1) (len : ℝ) (hlen : len∈Icc 0 (10*hc' N*logScale N^2/(logScale N^2+‖v‖))) :
      (((Del j)ᶜ.filter fun i=>‖(Zs j i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+len),‖x+(u-u₀)•v-((Zs j i).1+u•(Zs j i).2)‖≤20*rc' N).card:ℝ)≤M := by
    by_cases hj : j∈J
    · unfold Del Zs; rw [dif_pos hj,if_pos hj]
      exact (hTube j hj x v hx hv u₀ hu₀ len hlen).trans (le_add_of_nonneg_left (by norm_num))
    · simp [Del,hj]; linarith
  obtain ⟨S,τ,partner,hScard,hCount,hContact⟩ := contact_block_collection (by omega : 1≤N) J I Z Del hIab (fun _ _=>rfl) hIpos
  have hl' : l<nSteps (blockLen E.T N) te := by simpa only [hET] using hl
  have hReady := (hRun l hl').1
  have hD := hdata E hET N (by omega) hN2 Z te R hRun l hl'
  have htf : 0≤D.tf := hD.horizon.1
  have hvel (u : ℝ) (hu : u∈Icc 0 D.tf) (i : Fin N) : ‖(D.γ u i).2‖≤(N:ℝ)^3 :=
    (norm_snd_le _).trans (by simpa [Real.rpow_natCast] using hD.box i u hu)
  have hDstart : 0≤D.t₀ := by change 0 ≤ startOf (blockLen E.T N) l; rw [hET]; unfold startOf; positivity
  have hDend : D.t₀+D.tf≤te := by
    change startOf (blockLen E.T N) l+(endOf (blockLen E.T N) te l-startOf (blockLen E.T N) l)≤te
    rw [add_sub_cancel]; exact min_le_right _ _
  have hFast (u : ℝ) (hu : u∈Icc 0 D.tf) :
    (∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(D.γ u i).2‖),(1+‖(D.γ u i).2‖))≤Cs*likelihoodScale N :=
      hspeed (D.t₀+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hSsize : (S.card:ℝ)≤(N:ℝ)^10 := by
    calc
      _ ≤ (J.card:ℝ)*N := by exact_mod_cast hScard
      _ ≤ (N:ℝ)^3*N := mul_le_mul_of_nonneg_right hJpoly hn0.le
      _ = (N:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn1 (by norm_num)
  have hScontact (k : ℕ×Fin N) (hk : k∈S) :
      k.2∉Del k.1 ∧ ‖(Zs k.1 k.2).2‖≤logScale N^2 ∧ τ k∈Icc 0 h ∧
        ((k.1:ℝ)*h+τ k-D.t₀)∈Icc 0 D.tf ∧ partner k∈R.U E Z te l ∧
        ‖(D.γ ((k.1:ℝ)*h+τ k-D.t₀) (partner k)).1-((Zs k.1 k.2).1+τ k•(Zs k.1 k.2).2)‖≤3*rc' N := by
    obtain ⟨hj,hDel,hslow,htau,hpartner,hdist⟩ := hContact k hk
    have hslot := regular_block_slot T N te k.1 hh hB hparts (hJ k.1 hj).1
    have hf : ⌊startOf h k.1/blockLen T N⌋₊=l := (contact_block_floor k.1 K h (blockLen T N) hh hK hparts).trans (hJ k.1 hj).2
    change ⌊startOf h k.1/blockLen T N⌋₊<nSteps (blockLen T N) te ∧ _ at hslot
    rw [hf] at hslot
    have htau' : (I k.1).a+τ k∈Icc (I k.1).a (I k.1).b := ⟨by linarith [htau.1],by linarith [htau.2]⟩
    have htime := hslot.2 ((I k.1).a+τ k) (by rw [show startOf (innerLen T N) k.1=(I k.1).a from (hIstart k.1).symm,show endOf (innerLen T N) te k.1=(I k.1).b from (hIend k.1).symm]; exact htau')
    have ht : ((k.1:ℝ)*h+τ k-D.t₀)∈Icc 0 D.tf := by
      rw [hIstart] at htime
      simpa only [D,Run.block,hET] using htime
    have hpart' : partner k∈R.U E Z te l := by
      change partner k∈R.U E Z te ⌊startOf (innerLen E.T N) k.1/blockLen E.T N⌋₊ at hpartner
      rwa [hET,hf] at hpartner
    have hZ : Zs k.1=Z ((I k.1).a) := by unfold Zs; rw [if_pos hj,hIstart]
    refine ⟨hDel,by rwa [hZ],⟨htau.1,htau.2.trans (hIlen k.1)⟩,ht,hpart',?_⟩
    have he : D.γ ((k.1:ℝ)*h+τ k-D.t₀)=Z ((I k.1).a+τ k) := by
      change Z (D.t₀+((k.1:ℝ)*h+τ k-D.t₀))=_
      rw [hIstart]; congr 1; ring
    rw [he,hZ]; exact hdist
  have hSbound := hcat N (by omega) hN2 D.γ D.tf D.t₀ h htf hh hlen.2 hHC hvel hFast Zs Del M hM hZs hTube' S τ partner (R.U E Z te l) hSsize hScontact hClass
  have hDsum : (∑ j∈J,((Del j).card:ℝ))≤(J.card:ℝ)*(Cw*logScale N^mw*likelihoodScale N) := by
    calc
      _ ≤ ∑ _j∈J,Cw*logScale N^mw*likelihoodScale N := Finset.sum_le_sum fun j hj=>by unfold Del; rw [dif_pos hj]; exact hDel j hj
      _ = _ := by simp [nsmul_eq_mul]
  have hFsum : (∑ j∈J,((regularFast (Z (I j).a)).card:ℝ))≤(J.card:ℝ)*(Cfast*likelihoodScale N) := by
    calc
      _ ≤ ∑ _j∈J,Cfast*likelihoodScale N := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ = ∑ _i∈regularFast (Z (I j).a),(1:ℝ) := by simp
          _ ≤ ∑ i∈regularFast (Z (I j).a),(1+‖(Z (I j).a i).2‖) := Finset.sum_le_sum fun i _=>le_add_of_nonneg_right (norm_nonneg _)
          _ ≤ _ := by rw [hIstart]; exact hfast j (hJ j hj).1
      _ = _ := by simp [nsmul_eq_mul]
  let μ := 1+scBigH N/hc' N
  have hμ : 0≤μ := by unfold μ; positivity
  have hpw : 1≤logScale N^mw := one_le_pow₀ hL
  have hm : M≤(1+2*Cw)*logScale N^mw := by unfold M; nlinarith
  have hpow : logScale N^mw≤logScale N^(m+mw+1) := pow_le_pow_right₀ hL (by omega)
  have hpow' : 1≤logScale N^(m+mw+1) := one_le_pow₀ hL
  have hDsum' := hDsum.trans (mul_le_mul_of_nonneg_right hk' (by positivity : 0≤Cw*logScale N^mw*likelihoodScale N))
  have hFsum' := hFsum.trans (mul_le_mul_of_nonneg_right hk' (by positivity : 0≤Cfast*likelihoodScale N))
  change (∑ j∈J,((contactSeeds (I j) Z).card:ℝ))≤_
  refine hCount.trans ?_
  calc
    _ ≤ 30*C*M*logScale N^(m+1)*(likelihoodScale N*μ)+2*scBigH N/hc' N*(Cw*logScale N^mw*likelihoodScale N)+2*scBigH N/hc' N*(Cfast*likelihoodScale N) :=
      add_le_add (add_le_add hSbound hDsum') hFsum'
    _ ≤ C'*logScale N^(m+mw+1)*(likelihoodScale N*μ) := by
      have hS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (show 0≤30*C by positivity)) (show 0≤logScale N^(m+1) by positivity)
      have hS' := mul_le_mul_of_nonneg_right hS (mul_nonneg hp hμ)
      have hμ' : 2*scBigH N/hc' N≤2*μ := by unfold μ; rw [mul_div_assoc]; linarith
      have hD := mul_le_mul hμ' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCw.le) hp) (by positivity) (by positivity)
      have hF := mul_le_mul hμ' (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCfast.le hpow') hp) (by positivity) (by positivity)
      have hS'' : 30*C*M*logScale N^(m+1)*(likelihoodScale N*μ)≤
          30*C*(1+2*Cw)*logScale N^(m+mw+1)*(likelihoodScale N*μ) := by
        refine hS'.trans_eq ?_
        rw [show m+mw+1=mw+(m+1) by omega,pow_add]
        ring
      exact (add_le_add (add_le_add hS'' hD) hF).trans_eq (by unfold C'; ring)
end ChaosF.Proofs
