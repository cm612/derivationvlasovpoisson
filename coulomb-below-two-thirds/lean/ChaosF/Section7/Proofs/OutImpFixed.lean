module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section7.Proofs.OutImpBias
public import ChaosF.Section7.Proofs.OutImpMoment
public import ChaosF.Section7.Proofs.OutImpTrim
public import ChaosF.Section7.Proofs.OutImpTail
public import ChaosF.Section7.Proofs.OutImpRate

/-! # Far impulse at a fixed integration endpoint -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S7 Classical

theorem out_imp_identity {N : ℕ} (hN : 2≤N) (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (b : Bool) (Z : Config N) (i : Fin N) (t : ℝ) :
    let s := I.from' b
    let c := min s t
    let e := max s t
    ‖farImp E I χ (scD N) b Z t i‖ =
      ‖∫ u in c..e, outRow (outForce χ E.ζ (E.ε N) (scD N)) E.f u
        (fun j => I.path E b u (Z j)) Finset.univ i‖ := by
  intro s c e
  unfold farImp
  simp_rw [out_univ_row hN]
  rcases le_total s t with h|h
  · unfold c e
    rw [min_eq_left h,max_eq_right h]
  · unfold c e
    rw [min_eq_right h,max_eq_left h,intervalIntegral.integral_symm t s,norm_neg]

theorem out_imp_fixed (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a Cl : ℝ)
    (ha : 0 < a) (ml : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀, 2≤N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T →
      ∀ b, ∀ t ∈ Icc I.a I.b,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
        ∀ Z ∈ G, ∀ S, SmallTests E I b (Cl*logScale N^ml) S Z → ∀ i ∈ S,
          (∀ k, k ∉ S → ∀ u ∈ Icc I.a I.b, I.h ≤ ‖(I.path E b u (Z i)).1 - (I.path E b u (Z k)).1‖) →
          ‖farImp E I χ (scD N) b Z t i‖ ≤ C * logScale N^m * (I.h * scD N) := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨C,u₀,hC,hu,hmm⟩ := out_imp_moment T pad Cf cf hCf
  obtain ⟨n₁,hshort⟩ := cap_small_power (219583*eta) u₀ (by norm_num [eta]) hu
  obtain ⟨n₂,hpair⟩ := out_imp_pair χ hχ pad Cf cf hCf
  obtain ⟨n₃,hcore⟩ := out_far_threshold
  let A := a+1
  let K := 5*(Real.sqrt (4*C*A)+1024*A)+C
  let B := 2*|out_imp_bias_const Cf cf|
  let J := 512*144*1025*|Cl|
  have hA : 0<A := by unfold A; linarith
  have hK : 0<K := by unfold K; positivity
  have hB : 0≤B := by unfold B; positivity
  have hJ : 0≤J := by unfold J; positivity
  refine ⟨K+J+B,by positivity,ml+3,n₁+n₂+n₃,?_⟩
  intro E hE hET N hn hN I hh hd ht b t ht'
  subst T
  have hs : I.Scales := Or.inr (Or.inl ⟨hh,hd⟩)
  have hdD := (miss_step_scales I hN hs).2.2.2.2
  obtain ⟨hD,hqD,hDh,hh1,_,_⟩ := out_imp_scales hN hh
  have hh₀ := hD.trans_le hDh
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn₀ := zero_lt_one.trans_le hn1
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  have hq : 0<charge N := inv_pos.mpr hn₀
  have hp : 0<likelihoodScale N := by unfold likelihoodScale; positivity
  have hl := mid_logScale_one_le N hN
  have hlog : |Real.log (scD N)| ≤ logScale N := by
    rw [abs_of_nonpos (Real.log_nonpos hD.le (hDh.trans hh1))]
    have hm := Real.log_le_log hq hqD
    rw [charge,Real.log_inv] at hm
    exact (by linarith only [hm] : -Real.log (scD N) ≤ Real.log (N:ℝ)).trans
      (Real.log_le_log hn₀ (by linarith))
  have hhu : I.h ≤ u₀ := by
    rw [hh,sch1,powScale]
    convert hshort N (by omega) using 2
    norm_num
  let s := I.from' b
  let c := min s t
  let e := max s t
  have hs' : s ∈ Icc I.a I.b := miss_from_mem ht b
  have hc : c ∈ Icc I.a I.b := ⟨le_min hs'.1 ht'.1,(min_le_left _ _).trans hs'.2⟩
  have he : e ∈ Icc I.a I.b := ⟨hs'.1.trans (le_max_left _ _),max_le hs'.2 ht'.2⟩
  have hce : c ≤ e := (min_le_left _ _).trans (le_max_left _ _)
  have hlen : e-c ≤ I.h := by linarith only [hc.1,he.2,ht.length]
  have hw := miss_padded hE ht
  let X := im_UI χ E.ζ (E.ε N) (scD N) (charge N) E.φ s c e
  let μ := RepulsiveChaos.markLaw E.f s
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s (hw hs')).1
  have hm : Measurable (fun p : Phase × Phase => X p.1 p.2) :=
    ic_UI_meas hE.flow hχ hE.cut hε (hw hs') (hw hc) (hw he) hce
  have hM := im_UI_norm_le hχ hE.cut hε hD hq.le E.φ s c e
  have hv := hmm hχ hE.cut hE.data hE.flow hε hD (hDh.trans hh1) hq.le (hw hs') (hw hc)
    (hw he) hce hlen hhu hh1 hl hlog
  obtain ⟨hlog',hεd⟩ := hcore N (by omega) hN
  have hQ := hlog'.trans (le_mul_of_one_le_left hp.le (show 1≤A by unfold A; linarith))
  obtain ⟨G,hG,hbad,hgood⟩ := out_imp_concentrate μ X hm hM
    (by positivity : 0 < 512*(I.h*scD N)/likelihoodScale N) (by positivity) hv hN
    (mul_pos hA hp) hQ
  refine ⟨G,⟨hG,hbad.trans (ENNReal.ofReal_le_ofReal ?_)⟩,?_⟩
  · rw [one_mul]
    apply Real.exp_le_exp.mpr
    unfold A
    nlinarith
  intro Z hZ S hS i hi hiso
  have hout (k) (hk : k ∉ S) : I.h ≤ I.pr E b (Z i) (Z k) := by
    obtain ⟨_,_,_,v,hv',hmn⟩ := ratio_price_min I E hE ht hN b (Z i) (Z k)
    rw [hmn]
    exact (hiso k hk v hv').trans (le_max_right _ _)
  have hS' := out_long_small_mono E I b Z S S (Cl*logScale N^ml) (|Cl| *logScale N^ml) (Finset.Subset.refl S)
    (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)) hh₀.le hS
  have htail := out_imp_tail hN I E b Z S i hi _ (by positivity) hh hdD hS' hout X
    (hpair N (by omega) hN I hs E hE ht b c hc e he hce)
  rw [out_imp_identity hN]
  refine (out_imp_bias hN I E hE ht hh χ hχ (hεd _ hE.beta) b c e hc he hce Z i).trans
    ((add_le_add ((hgood Z hZ i).trans (add_le_add
      (out_imp_rate hN hh hC hA) htail)) le_rfl).trans ?_)

  let L := logScale N
  let R := I.h*scD N
  have hR : 0<R := mul_pos hh₀ hD
  have h₁ : K*L^3*R ≤ K*L^(ml+3)*R := by gcongr; omega
  have h₂ : J*L^(ml+2)*R ≤ J*L^(ml+3)*R := by gcongr; omega
  have h₃ : B*R ≤ B*L^(ml+3)*R := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hB (one_le_pow₀ hl)) hR.le
  change K*L^3*R + 512*(144*L^2*(|Cl| *L^ml*(1025*R))) + B*R ≤ (K+J+B)*L^(ml+3)*R
  rw [show 512*(144*L^2*(|Cl| *L^ml*(1025*R))) = J*L^(ml+2)*R by unfold J; rw [pow_add]; ring]
  linarith only [h₁,h₂,h₃]

end ChaosF.Proofs
