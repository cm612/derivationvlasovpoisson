module
public import RepulsiveChaos.Step.Rest.PreGeometry
public import RepulsiveChaos.Step.Rest.DoubleDwellActual

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Uniform upper price scales on the already selected small, slow components.
Only launch-phase proximity is needed for the disjoint-pair test. -/
theorem price_edge_size {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (S : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hC : 0<C) (hS : SmallStepPreGeometry s S C K) (back : Bool) (e : EdgeLabel N)
    (he : e∈internalEdges s S) :
    coreRadius s.δ N≤edgeRadius s back e ∧
    edgeRadius s back e≤(1+4*C)*logScale N*spacingD N ∧
    coreRadius s.δ N/spacingD N≤edgeSpeed s back e ∧
    edgeSpeed s back e≤(1+4*C)*logScale N := by
  have hN := hs.1
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have htun := hs.2.2.2.2.2.1
  let D := spacingD N
  let d := stepSide s.tuning N
  let L := logScale N
  have hD : 0<D := spacingD_pos (by omega)
  have hd : 0<d := mul_pos htun.1 hD
  have hdD : d≤D := by unfold d stepSide;exact mul_le_of_le_one_left hD.le htun.2.1
  have hL := step_logScale_one_le hN
  have hc : coreRadius s.δ N≤D := by
    unfold D coreRadius spacingD
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by linarith [hs.2.2.1])
  obtain ⟨h1,h2,h3,h4⟩ := internalEdges_mem s S he
  have hExt := step_extrema_facts T pad Cd cd s hs back e h3.ne
  have hl := launch_mem_step T pad Cd cd s hs back
  have hcomp := component_geometry (physical s) s.a s.b d hs.2.2.2.2.2.2.2.2.2.2.1.1 hd (particleFlow_cont_all _ _ _).continuousOn
  have hr : edgeRadius s back e≤(1+4*C)*L*D := by
    have h := hExt.1.2 ⟨stepLaunch s back,hl,rfl⟩
    unfold edgeRho pairDist at h
    rw [refStep_self T pad Cd cd s hs back e.1,refStep_self T pad Cd cd s hs back e.2] at h
    have hdiam := hcomp.2.2.2.2 e.1 e.2 h4 (stepLaunch s back) (stepLaunch s back) hl hl
    have hsize := hS.2.2.1 e.1 h1
    refine h.trans (max_le ?_ ?_)
    · nlinarith [mul_nonneg (show 0≤4*C by positivity) (show 0≤L*D by positivity),mul_le_mul_of_nonneg_right hL hD.le]
    · nlinarith [mul_le_mul_of_nonneg_left hsize (show 0≤4*d by positivity),
        mul_le_mul_of_nonneg_right hdD (show 0≤4*C*L by positivity)]
  refine ⟨hExt.2.1,hr,(div_le_div_of_nonneg_right hExt.2.1 hD.le).trans (le_max_right _ _),?_⟩
  unfold edgeSpeed
  apply max_le
  · unfold pairSpeed
    have h := norm_sub_le (physical s (stepLaunch s back) e.1).2 (physical s (stepLaunch s back) e.2).2
    nlinarith [hS.2.2.2.1 e.1 h1 _ hl,hS.2.2.2.1 e.2 h2 _ hl, mul_nonneg hC.le (show 0≤L by linarith)]
  · exact (div_le_iff₀ hD).mpr hr

/-- Dyadic upper bin covers a scale between its lower endpoint and twice it. -/
theorem dyadic_upper_bin (x lo : ℝ) (hlo : 0<lo) (hx : lo≤x) (J : ℕ) (hJ : x<lo*2^J) :
    ∃ j : Fin J, x≤lo*2^(j.val+1) ∧ lo*2^(j.val+1)≤2*x := by
  have hratio : 1≤x/lo := (one_le_div hlo).mpr hx
  obtain ⟨j,h1,h2⟩ := exists_nat_pow_near hratio (by norm_num : (1:ℝ)<2)
  have h1' := (le_div_iff₀ hlo).mp h1
  have h2' := (div_lt_iff₀ hlo).mp h2
  have hj : j<J := by
    by_contra! h
    exact (not_le_of_gt hJ) ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hlo.le).trans (by simpa [mul_comm] using h1'))
  refine ⟨⟨j,hj⟩,?_,?_⟩
  · simpa [mul_comm] using h2'.le
  · change lo*2^(j+1)≤2*x
    rw [pow_succ];nlinarith

/-- A concrete finite bin family, whose cardinal is O(L²), covers all
retained edges. In particular upper bin r≤2D u and lower velocity ≥core/D. -/
theorem price_bin_family (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100) (C Cd : ℝ) (hC : 0<C) (hCd : 0<Cd) :
    ∃ N₀ : ℕ, ∀ N≥N₀, 2≤N →
      ∃ J : ℕ, (J:ℝ)≤5*logScale N ∧
      ∀ r u : ℝ, coreRadius δ N≤r → r≤(1+4*C)*logScale N*spacingD N →
        coreRadius δ N/spacingD N≤u → u≤(1+4*C)*logScale N → r/spacingD N≤u →
        ∃ k l : Fin J,
        let r' := coreRadius δ N*2^(k.val+1)
        let u' := (coreRadius δ N/spacingD N)*2^(l.val+1)
        r≤r' ∧ r'≤2*r ∧ u≤u' ∧ u'≤2*u ∧ r'≤2*spacingD N*u' ∧ 2*Cd*spacingD N≤u' := by
  obtain ⟨Na,hNa⟩ := eventually_atTop.mp (logPow_rpow_small (1+4*C) (1:ℝ) 1 1 (by norm_num) (by norm_num))
  obtain ⟨Nb,hNb⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*Cd))
  refine ⟨max Na Nb,?_⟩
  intro N hN hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hc := coreRadius_pos (show 1≤N by omega) δ
  have hD : 0<spacingD N := spacingD_pos (by omega)
  obtain ⟨J,hJ,hJL⟩ := dyadic_count_for_N N hN2
  refine ⟨J,hJL,?_⟩
  intro r u hrL hrU huL huU hru
  have hlog : (1+4*C)*logScale N≤N := by
    have hh := hNa N ((le_max_left _ _).trans hN)
    rw [pow_one,Real.rpow_neg_one] at hh
    have hh' := mul_le_mul_of_nonneg_right hh hn.le
    rw [one_mul] at hh'
    field_simp at hh'
    exact hh'
  have hratio : spacingD N/coreRadius δ N≤N := by
    unfold spacingD coreRadius
    rw [← Real.rpow_sub hn]
    nth_rw 2 [← Real.rpow_one (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hrN : r≤coreRadius δ N*(N:ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_right hlog hD.le
    have h2 := (div_le_iff₀ hc).mp hratio
    nlinarith [mul_le_mul_of_nonneg_left h2 hn.le]
  have huN : u≤(coreRadius δ N/spacingD N)*(N:ℝ)^2 := by
    have h2 := (div_le_iff₀ hc).mp hratio
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_right (huU.trans hlog) hD.le,mul_le_mul_of_nonneg_left h2 hn.le])
  obtain ⟨k,hk,hk'⟩ := dyadic_upper_bin r (coreRadius δ N) hc hrL J
    (hrN.trans_lt (mul_lt_mul_of_pos_left hJ hc))
  obtain ⟨l,hl,hl'⟩ := dyadic_upper_bin u (coreRadius δ N/spacingD N) (div_pos hc hD) huL J
    (huN.trans_lt (mul_lt_mul_of_pos_left hJ (div_pos hc hD)))
  refine ⟨k,l,hk,hk',hl,hl',?_,?_⟩
  · nlinarith [(div_le_iff₀ hD).mp hru,mul_le_mul_of_nonneg_left hl hD.le]
  · have he : coreRadius δ N/spacingD N=(N:ℝ)^δ*spacingD N := by
      unfold coreRadius spacingD
      rw [← Real.rpow_sub hn,← Real.rpow_add hn];congr 1;ring
    exact ((mul_le_mul_of_nonneg_right (hNb N ((le_max_right _ _).trans hN)) hD.le).trans_eq he.symm).trans (huL.trans hl)

end RepulsiveChaos.StepRest
