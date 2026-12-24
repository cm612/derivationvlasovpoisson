module
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterImpulse
public import RepulsiveChaos.Step.Rest.PriceKernelConstruction

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical StepRest
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- A measurable nonnegative symmetric dominating price on the reference
array. Its mean for an independent pair is O(q² D L⁴), because the radius
factor in the squared dwelling price cancels that in the pair mesh mass.
It suffices to dominate contacts between the slow marks retained by CC3. -/
theorem encounter_kernel (δ σ T pad Cd cd C : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ1 : σ<1) (hC : 0<C) (hCd : 0<Cd) :
    ∃ M : ℝ, 0<M ∧ ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N →
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ a b : ℝ, a∈Icc 0 T → b∈Icc a T → b-a≤spacingD N →
      ∃ V : Phase → Phase → ℝ, Measurable (Function.uncurry V) ∧
        (∀ z z',V z z'=V z' z) ∧ (∃ B : ℝ,0≤B ∧ ∀ z z',0≤V z z' ∧ V z z'≤B) ∧
        (∀ z,(∫ z',V z z' ∂markLaw f b)≤M*(charge N)^2*spacingD N*logScale N^4) ∧
        (∀ z z', ‖z.2‖≤C*logScale N → ‖z'.2‖≤C*logScale N →
          contactPair φ a b (spacingD N) z z' → ∀ back : Bool,
          ‖impulseAtEnd δ σ N back f φ a b z z'‖^2≤V z z') := by
  obtain ⟨Na,hNa⟩ := price_bin_family δ hδ hδ' C Cd hC hCd
  obtain ⟨Nb,hNb⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4*Cd))
  let A := 2*(1+4*C)
  let M₀ := 4374*Cd*ballVol^2
  let M := 8192*M₀*A^2*25+8*Cd^2+1
  have hA : 0<A := by unfold A;positivity
  have hM₀ : 0≤M₀ := by unfold M₀;positivity
  have hM : 0<M := by unfold M;positivity
  refine ⟨M,hM,max Na Nb,?_⟩
  intro N hN hN2 f hf φ hφ a b ha hb hlen
  let D := spacingD N
  let L := logScale N
  let ε := coreRadius δ N
  let q := charge N
  have hD : 0<D := spacingD_pos (by omega)
  have hε : 0<ε := coreRadius_pos (by omega) δ
  have hL : 1≤L := step_logScale_one_le hN2
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hq : 0≤q := by unfold q charge;positivity
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hsmall : 4*Cd*D≤ε/D := by
    have he : ε/D=(N:ℝ)^δ*D := by
      unfold ε D coreRadius spacingD
      rw [← Real.rpow_sub hn,← Real.rpow_add hn];congr 1;ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (hNb N (by omega)) hD.le
  have hεD : ε≤D := by
    unfold ε D coreRadius spacingD
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b (stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩)).1
  obtain ⟨J,hJL,hBin⟩ := hNa N (by omega) hN2
  obtain ⟨K,hsym,hvisit,_⟩ := price_kernel_data hf hφ δ N J hN2 C A a b b hC hA ha hb ⟨hb.1,le_rfl⟩ hlen (show 2*Cd*D≤ε/D by nlinarith only [hsmall,mul_nonneg hCd.le hD.le])
  let F : Finset (PriceBin J) := Finset.univ.filter (BinValid δ N A)
  let W := fun k : PriceBin J => 8192*(q/(binRadius δ N k*binSpeed δ N k))^2
  let V := fun z z' : Phase => (∑ k∈F,W k*K.U k z z')+8*Cd^2*q^2*D^2
  have hW (k : PriceBin J) : 0≤W k := by unfold W;positivity
  have hV0 (z z' : Phase) : 0≤V z z' := by
    unfold V
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hW k) (K.U_range k z z').1) (by positivity)
  refine ⟨V,?_,?_,⟨(∑ k∈F,W k)+8*Cd^2*q^2*D^2,by positivity,?_⟩,?_,?_⟩
  · unfold Function.uncurry V
    exact (Finset.measurable_sum _ fun k _ => measurable_const.mul (K.U_meas k)).add measurable_const
  · intro z z'; unfold V; simp only [hsym _ z z']
  · intro z z'
    refine ⟨hV0 z z',add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl⟩
    exact mul_le_of_le_one_right (hW k) (K.U_range k z z').2
  · intro z
    have hI (k : PriceBin J) : Integrable (K.U k z) (markLaw f b) :=
      Integrable.of_bound ((K.U_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun z' => by rw [Real.norm_of_nonneg (K.U_range k z z').1];exact (K.U_range k z z').2)
    unfold V
    rw [integral_add (integrable_finsetSum _ fun k _ => (hI k).const_mul _) (integrable_const _),
      integral_finsetSum _ (fun k _ => (hI k).const_mul _)]
    simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
    have hterm (k : PriceBin J) (hk : k∈F) :
        W k*(∫ z',K.U k z z' ∂markLaw f b)≤8192*M₀*q^2*D*A^2*L^2 := by
      have hr : 0<binRadius δ N k := by unfold binRadius;positivity
      have hu : 0<binSpeed δ N k := by unfold binSpeed;positivity
      have hv := (Finset.mem_filter.mp hk).2.2.1
      change binSpeed δ N k≤A*L at hv
      have hh := mul_le_mul_of_nonneg_left (K.U_mean k z) (hW k)
      change W k*(∫ z',K.U k z z' ∂markLaw f b)≤W k*(M₀*D*(binRadius δ N k)^2*(binSpeed δ N k)^4) at hh
      refine hh.trans ?_
      have he : W k*(M₀*D*(binRadius δ N k)^2*(binSpeed δ N k)^4)=8192*M₀*q^2*D*(binSpeed δ N k)^2 := by
        unfold W; field_simp [hr.ne',hu.ne']
      rw [he]
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hv 2) (show 0≤8192*M₀*q^2*D by positivity)
      rw [mul_pow] at hh
      exact hh.trans_eq (by ring)
    have hcard : (F.card:ℝ)≤25*L^2 := by
      have h : (F.card:ℝ)≤(J:ℝ)^2 := by
        have ht : F.card≤Fintype.card (PriceBin J) := Finset.card_le_univ F
        simpa [PriceBin,Fintype.card_prod,pow_two] using (show (F.card:ℝ)≤(Fintype.card (PriceBin J):ℝ) by exact_mod_cast ht)
      exact h.trans ((pow_le_pow_left₀ (by positivity : (0:ℝ)≤J) hJL 2).trans_eq (by ring))
    have hsum : (∑ k∈F,W k*(∫ z',K.U k z z' ∂markLaw f b))≤8192*M₀*q^2*D*A^2*25*L^4 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right hcard (show 0≤8192*M₀*q^2*D*A^2*L^2 by positivity)
      exact h.trans_eq (by ring)
    have hcorr : 8*Cd^2*q^2*D^2≤8*Cd^2*q^2*D*L^4 := by
      have h := mul_le_mul_of_nonneg_left (hD1.trans (one_le_pow₀ hL : 1≤L^4)) (show 0≤8*Cd^2*q^2*D by positivity)
      nlinarith only [h]
    change _≤M*q^2*D*L^4
    unfold M
    nlinarith only [hsum,hcorr,show 0≤q^2*D*L^4 by positivity]
  · intro z z' hz hz' hcontact back
    let ρ := fun t : ℝ => max ε ‖(φ t b z).1-(φ t b z').1‖
    have hc : ContinuousOn ρ (Icc a b) := encounter_pair_rho_continuous hf hφ a b ε ha hb z z'
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.1) hc
    let r := ρ t
    let u := max ‖z.2-z'.2‖ (r/D)
    have hr : 0<r := hε.trans_le (le_max_left _ _)
    have hu : 0<u := (div_pos hr hD).trans_le (le_max_right _ _)
    have hrD : r≤D := by
      obtain ⟨s,hs,hc⟩ := hcontact
      exact (hmin hs).trans (max_le hεD hc.le)
    have hrU : r≤(1+4*C)*L*D := by
      refine hrD.trans ?_
      exact le_mul_of_one_le_left hD.le (by nlinarith only [hL,hC,mul_nonneg hC.le (by linarith : 0≤L-1)])
    have huU : u≤(1+4*C)*L := by
      apply max_le
      · exact (norm_sub_le _ _).trans (by nlinarith only [hz,hz',hL,mul_nonneg hC.le (by linarith : 0≤L)])
      · exact (div_le_iff₀ hD).mpr hrU
    obtain ⟨k,l,hkr,hkr',hlu,hlu',hru,_⟩ := hBin r u (le_max_left _ _) hrU
      (div_le_div_of_nonneg_right (le_max_left _ _ : ε≤r) hD.le |>.trans (le_max_right _ _)) huU (le_max_right _ _)
    let k' : PriceBin J := (k,l)
    have hvalid : BinValid δ N A k' := by
      refine ⟨?_,?_,hru⟩
      · change ε*2^(k.val+1)≤A*L*D
        unfold A
        nlinarith only [hkr',hrU]
      · change ε/D*2^(l.val+1)≤A*L
        unfold A
        nlinarith only [hlu',huU]
    have hkF : k'∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvalid⟩
    have hHit : K.U k' z z'=1 := hvisit k' hvalid z z' ((le_max_left _ _ : ‖z.2-z'.2‖≤u).trans hlu)
      ⟨t,ht,(le_max_right _ _ : ‖(φ t b z).1-(φ t b z').1‖≤r).trans hkr⟩
    have hsmall' := hsmall.trans (div_le_div_of_nonneg_right (le_max_left _ _ : ε≤r) hD.le)
    have hbnd := encounter_impulse_bound δ σ T pad Cd cd f hf φ hφ hN2 hσ hσ1 a b ha hb hlen back z z' r hr hsmall' (fun v hv=>hmin hv)
    have hqru : 0≤16*q/(r*u) := by positivity
    have hcent : 0≤2*Cd*q*D := by positivity
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hbnd 2).trans (show (16*q/(r*u)+2*Cd*q*D)^2≤2*(16*q/(r*u))^2+8*Cd^2*q^2*D^2 by nlinarith only [sq_nonneg (16*q/(r*u)-2*Cd*q*D)])
    have hdom : 2*(16*q/(r*u))^2≤W k' := by
      have hr' : 0<binRadius δ N k' := by unfold binRadius;positivity
      have hu' : 0<binSpeed δ N k' := by unfold binSpeed;positivity
      have hprod : binRadius δ N k'*binSpeed δ N k'≤4*(r*u) := (mul_le_mul hkr' hlu' hu'.le (by positivity : 0≤2*r)).trans_eq (by ring)
      have hratio : q/(r*u)≤4*(q/(binRadius δ N k'*binSpeed δ N k')) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (mul_pos hr hu) (mul_pos hr' hu')).2
        nlinarith only [mul_le_mul_of_nonneg_left hprod hq]
      have hp := pow_le_pow_left₀ (div_nonneg hq (mul_nonneg hr.le hu.le)) hratio 2
      unfold W
      rw [show 16*q/(r*u)=16*(q/(r*u)) by ring, mul_pow]
      rw [mul_pow] at hp
      nlinarith only [hp]
    have hsum := Finset.single_le_sum (f:=fun k=>W k*K.U k z z') (fun k _=>mul_nonneg (hW k) (K.U_range k z z').1) hkF
    rw [hHit,mul_one] at hsum
    exact hsq.trans (add_le_add (hdom.trans hsum) le_rfl)

end RepulsiveChaos.RestartRest
