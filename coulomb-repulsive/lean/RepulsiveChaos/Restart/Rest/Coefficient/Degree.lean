module
public import RepulsiveChaos.Restart.Rest.Coefficient.ContactSelection
public import RepulsiveChaos.Restart.Rest.Canonical.Confidence
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- CC3: full local degree, including omitted sources. Weighted symmetric
omission and the truncated speed-tail sum remove all retained centres
touching an omitted source. This uses a genuine co-moving tube rather than
a grid at a fixed speed cap. -/
theorem local_degree_base (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ R S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        (∀ i∈S, i∉R ∧ ∀ j∈localSet (stepSide tuning N) φ a b Z i,j∉R) ∧
        (∀ i∉R, ‖(Z i).2‖≤C*logScale N) ∧
        ∀ i∉R, (((localSet (stepSide tuning N) φ a b Z i)\R).card:ℝ)≤C*logScale N^K := by
  by_cases hCd : 0<Cdata
  swap
  · exact ⟨1,one_pos,0,0,fun N hn hn2 f hf => (hCd hf.C_pos).elim⟩
  by_cases hcd : 0<cdata
  swap
  · exact ⟨1,one_pos,0,0,fun N hn hn2 f hf => (hcd hf.c_pos).elim⟩
  let H := Cdata*(tuning.c₀+2*Cdata+1)^3*ballVol*(∫ v : Pos,Real.exp (-cdata*‖v‖))
  have hH : 0≤H := by unfold H;exact mul_nonneg (mul_nonneg (mul_nonneg hCd.le (pow_nonneg (by linarith [ht.1]) _)) ballVol_nonneg) (integral_nonneg fun _ => (Real.exp_pos _).le)
  obtain ⟨Co,hCo,K,N₀,hOmit⟩ := omit_rows (α:=Phase) (1/6-δ/8) (a₀+1) (H+1) 0 (by linarith) (by linarith) (by linarith)
  obtain ⟨C₃,Ct,hC₃,hCt,hTail⟩ := StepRest.speed_tail_product δ T pad Cdata cdata (a₀+1) hδ hδ' hCd hcd (by linarith)
  let C := Co+Ct+(1+C₃)*Co*((1+C₃)*(Co+Ct)+Ct)+(1+C₃)^2*Co+1+C₃
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,2*K+2,N₀,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen
  let D := spacingD N
  let d := stepSide tuning N
  let p := likelihoodScale δ N
  let L := logScale N
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hd : 0<d := mul_pos ht.1 hD
  have hlenD : b-a≤D := hlen.trans ((mul_le_of_le_one_left hd.le ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hL : 1≤L := StepRest.step_logScale_one_le hN2
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hND : (N:ℝ)*D^3=1 := by unfold D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hn.ne']
  have hb' : b∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b (stop_padded hf hb')).1
  let U := contactWeight φ a b d
  have hUm := contactWeight_measurable hf hφ a b d ha hb
  have hMean (z : Phase) : (N:ℝ)*(∫ z',U z z' ∂markLaw f b)≤(H+1)*logScale N^0 := by
    have h := mul_le_mul_of_nonneg_left (contactWeight_mean hf hφ a b D tuning.c₀ ha hb hlenD hD hD1 ht.1 z) hn.le
    have he : (N:ℝ)*(Cdata*((tuning.c₀+2*Cdata+1)*D)^3*ballVol*(∫ v : Pos,Real.exp (-cdata*‖v‖)))=H := by
      unfold H
      rw [show (N:ℝ)*(Cdata*((tuning.c₀+2*Cdata+1)*D)^3*ballVol*(∫ v : Pos,Real.exp (-cdata*‖v‖))) =
        (N:ℝ)*D^3*(Cdata*(tuning.c₀+2*Cdata+1)^3*ballVol*(∫ v : Pos,Real.exp (-cdata*‖v‖))) by ring,hND,one_mul]
    rw [he] at h
    rw [pow_zero,mul_one]
    change (N:ℝ)*(∫ z',contactWeight φ a b (tuning.c₀*D) z z' ∂markLaw f b)≤H+1
    exact h.trans (by linarith)
  obtain ⟨removed,hm,G,hGm,hGprob,hRows⟩ := hOmit N hN hN2 (markLaw f b) U hUm (contactWeight_range φ a b d) hMean
  have hG : SampleGood δ (a₀+1) 1 (productLaw f b N) G := by
    refine ⟨hGm,?_⟩
    rw [(markLaw_facts hf b (stop_padded hf hb')).2 N]
    simpa only [likelihoodScale,one_mul] using hGprob
  let V := C₃*L
  let Gt := {Z : Config N | StepRest.speedTail V Z≤Ct*p}
  have hGt : SampleGood δ (a₀+1) 1 (productLaw f b N) Gt := by
    refine ⟨measurableSet_le (StepRest.speedTail_measurable V) measurable_const,?_⟩
    have he : Gtᶜ={Z : Config N | Ct*p<StepRest.speedTail V Z} := by ext Z;simp [Gt]
    rw [he];simpa only [one_mul] using hTail f hf N hN2 b hb'
  refine ⟨G∩Gt,sampleGood_two_confidence δ a₀ hδ' hN2 _ _ _ hG hGt,?_⟩
  intro Z hZ
  obtain ⟨hRm,hrow⟩ := hRows Z hZ.1
  have hTail' : StepRest.speedTail V Z≤Ct*p := hZ.2
  have hV : 1≤V := by unfold V;nlinarith [mul_le_mul_of_nonneg_left hL (show 0≤C₃ by linarith)]
  let Rfast := Finset.univ.filter (fun i => V<‖(Z i).2‖)
  let R := removed Z∪Rfast
  have hFast : (Rfast.card:ℝ)≤Ct*p := by
    calc
      _ = ∑ _i∈Rfast,(1:ℝ) := by simp
      _ ≤ ∑ i∈Rfast,‖(Z i).2‖ := Finset.sum_le_sum fun i hi => hV.trans (Finset.mem_filter.mp hi).2.le
      _ = StepRest.speedTail V Z := by unfold Rfast StepRest.speedTail;rw [Finset.sum_filter]
      _ ≤ _ := hTail'
  have hRcard : (R.card:ℝ)≤(Co+Ct)*L^K*p := by
    have h₁ : (R.card:ℝ)≤((removed Z).card:ℝ)+(Rfast.card:ℝ) := by exact_mod_cast Finset.card_union_le (removed Z) Rfast
    have hLK : 1≤L^K := one_le_pow₀ hL
    change ((removed Z).card:ℝ)≤Co*p*L^K at hRm
    nlinarith only [h₁,hRm,hFast,mul_le_mul_of_nonneg_right hLK (mul_nonneg hCt.le hp)]
  let W := 1+V
  let M := Co*L^K
  have hW : 0≤W := by unfold W;linarith
  have hM : 0≤M := by unfold M;positivity
  have hWL : W≤(1+C₃)*L := by unfold W V;linarith
  have hspeed (i : Fin N) (hi : i∉R) : 1+‖(Z i).2‖≤W := by
    unfold W
    refine add_le_add le_rfl (le_of_not_gt fun h=>hi (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))))
  have hRsum : (∑ i∈R,(1+‖(Z i).2‖))≤((1+C₃)*(Co+Ct)+Ct)*L^(K+1)*p := by
    refine (list_speed_tail R Z V (by linarith)).trans ?_
    have h₁ := mul_le_mul hWL hRcard (by positivity) (by positivity : 0≤(1+C₃)*L)
    have hLK : 1≤L^(K+1) := one_le_pow₀ hL
    rw [pow_succ] at hLK ⊢
    have h₂ := mul_le_mul_of_nonneg_right hLK (mul_nonneg hCt.le hp)
    change W*(R.card:ℝ)+StepRest.speedTail V Z≤_
    nlinarith only [h₁,h₂,hTail']
  obtain ⟨S,hSc,hClean,hDeg⟩ := contact_selection_base φ a b d Z (removed Z) R Finset.subset_union_left W M hW hM hspeed hrow
  refine ⟨R,S,?_ ,hClean,?_,?_⟩
  · refine hSc.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWL hM) (show 0≤∑ i∈R,(1+‖(Z i).2‖) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hRsum (show 0≤(1+C₃)*L*M by positivity)
    have hpow : L^K≤L^(2*K+2) := pow_le_pow_right₀ hL (by omega)
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (show 0≤Co+Ct by positivity)) hp
    have he : (1+C₃)*L*M*(((1+C₃)*(Co+Ct)+Ct)*L^(K+1)*p)=
        ((1+C₃)*Co*((1+C₃)*(Co+Ct)+Ct))*L^(2*K+2)*p := by
      unfold M
      rw [show 2*K+2=1+K+(K+1) by omega,pow_add,pow_add,pow_one]
      ring
    rw [he] at h₂
    unfold C
    nlinarith only [h₁,h₂,h₃,hRcard,
      show 0≤(1+C₃)^2*Co*L^(2*K+2)*p by positivity,show 0≤(1+C₃)*L^(2*K+2)*p by positivity]
  · intro i hi
    have hh := hspeed i hi
    have hCL : C₃≤C := by unfold C; nlinarith only [hCo,hCt,sq_nonneg (1+C₃),show 0≤(1+C₃)*Co*((1+C₃)*(Co+Ct)+Ct) by positivity,show 0≤(1+C₃)^2*Co by positivity]
    have hh' := mul_le_mul_of_nonneg_right hCL (by positivity : 0≤L)
    unfold W V at hh
    linarith
  · intro i hi
    refine (hDeg i hi).trans ?_
    have hsq := pow_le_pow_left₀ hW hWL 2
    have h₁ := mul_le_mul_of_nonneg_right hsq hM
    have he : ((1+C₃)*L)^2*M=(1+C₃)^2*Co*L^(K+2) := by unfold M;rw [mul_pow,pow_add];ring
    rw [he] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show K+2≤2*K+2 by omega)) (show 0≤(1+C₃)^2*Co by positivity)
    unfold C
    exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right (by nlinarith [show 0≤(1+C₃)*Co*((1+C₃)*(Co+Ct)+Ct) by positivity]) (by positivity)))

theorem local_degree (δ σ T pad Cdata cdata a₀ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc a T → b-a ≤ stepLength tuning N →
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f b N) G ∧ ∀ Z ∈ G, ∃ S : Finset (Fin N),
        ((N-S.card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        ∀ i ∈ S, ((localSet (stepSide tuning N) φ a b Z i).card:ℝ) ≤ C*logScale N^K := by
  obtain ⟨C,hC,K,N₀,h⟩ := local_degree_base δ σ T pad Cdata cdata a₀ tuning ht hδ hδ' hσ hσ' ha₀
  refine ⟨C,hC,K,N₀,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen
  obtain ⟨G,hG,hG'⟩ := h N hN hN2 f hf φ hφ a b ha hb hlen
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨R,S,hS,hclean,_,hdeg⟩ := hG' Z hZ
  refine ⟨S,hS,?_⟩
  intro i hi
  have he : localSet (stepSide tuning N) φ a b Z i\R=localSet (stepSide tuning N) φ a b Z i := by
    ext j; simp only [Finset.mem_sdiff]; exact ⟨fun h=>h.1,fun h=>⟨h,(hclean i hi).2 j h⟩⟩
  simpa only [he] using hdeg i (hclean i hi).1

end RepulsiveChaos.RestartRest
