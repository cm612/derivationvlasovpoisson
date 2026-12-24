module
public import ChaosF.Section4.Proofs.RegularRunVelocity
public import ChaosF.Section4.Proofs.RegularTests
public import ChaosF.Section4.Proofs.RegularContactGraph
public import ChaosF.Section4.Proofs.RegularSpeedSmall

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
theorem regular_components_proof (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        (∀ i, i ∉ I.J → ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ Step.regErr C N ∧
          ‖(Z u i).1 - ((Z (I.from' back) i).1 + (u - I.from' back) • (Z (I.from' back) i).2)‖ ≤ Step.regErr C N) ∧
        ∃ Ex : Finset (Fin N), (Ex.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i, i ∉ I.J → i ∉ Ex →
          (I.regComp Z i).card ≤ m₁ ∧ ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2 := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨Cs,Ct,hCs,hCt,mt,m₁,n₁,hTests⟩ := regular_grid_tests T pad Cf cf a ha
  let C := 8+2*Cf+Cs+1+(m₁:ℝ)*Ct*(1+4*Cs)
  have hC : 0<C := by unfold C; positivity
  obtain ⟨n₂,hsmall⟩ := fdiff_reg_small C hC.le 0
  obtain ⟨n₃,hspeed⟩ := regular_speed_small Cf hCf
  obtain ⟨n₄,hsc⟩ := regular_flight_scales
  obtain ⟨n₅,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C,hC,mt,m₁,16,max n₁ (max n₂ (max n₃ (max n₄ n₅))),?_⟩
  intro E hE hET N hN hN2
  obtain ⟨𝒯,G,hcard,hG,hAll⟩ := hTests E hE hET N (by omega) hN2
  refine ⟨𝒯,G,hcard,hG,?_⟩
  intro te hte Z hZ hpass R hR j hj I
  have hte' : te∈obsMesh T N := hET ▸ hte
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have hpart' := hpart N (by omega)
  have hlen := hpart'.2.2.2.2.2.1
  have hblock := hpart'.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hB : 0<blockLen T N := (by unfold scBigH powScale; positivity : 0<scBigH N/2).trans_le hblock.1
  have hparts : blockLen T N=(↑(nOuter T N*nInner T N):ℝ)*innerLen T N := by
    calc
      _ = (nOuter T N:ℝ)*outerLen T N := hpart'.2.2.2.2.2.2.2.1
      _ = (nOuter T N:ℝ)*((nInner T N:ℝ)*innerLen T N) := by rw [←hpart'.2.2.2.2.2.2.2.2]
      _ = _ := by push_cast; ring
  have ht : I.InTime E.T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have hI : I.Inner := ⟨rfl,rfl⟩
  obtain ⟨hh,hh1,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  have hvel (i : Fin N) (hi : i∉I.J) (u : ℝ) (hu : u∈Icc I.a I.b) (v : ℝ) (hv : v∈Icc I.a I.b) :
      ‖(Z u i).2-(Z v i).2‖≤8*scds N+Cf*I.h :=
    regular_run_velocity E Z R te hE r hR hN2 j (by simpa only [hET] using hj)
      (by simpa only [hET] using hlen0) (by simpa only [hET] using hB) (by simpa only [hET] using hparts) ht i hi u hu v hv
  have hL : 1≤logScale N := eib_L_ge_one hN2
  have hds : 0 ≤ scds N := by unfold scds powScale; positivity
  have hCoeff : I.h*(8*scds N+2*Cf*I.h)≤Step.regErr C N := by
    unfold Step.regErr
    rw [hI.1]
    have hH : 0<scH N := by unfold scH powScale; positivity
    have h1 : 8≤C := by unfold C; nlinarith [show 0≤(m₁:ℝ)*Ct*(1+4*Cs) by positivity]
    have h2 : 2*Cf≤C := by unfold C; nlinarith [show 0≤(m₁:ℝ)*Ct*(1+4*Cs) by positivity]
    have hh₁ := mul_le_mul_of_nonneg_right h1 hds
    have hh₂ := mul_le_mul_of_nonneg_right h2 hH.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hh₁ hh₂) hH.le]
  have hpos (i : Fin N) (hi : i∉I.J) (u : ℝ) (hu : u∈Icc I.a I.b) (back : Bool) :
      ‖(Z u i).1-(I.ref E Z back u i).1‖≤Step.regErr C N ∧
      ‖(Z u i).1-((Z (I.from' back) i).1+(u-I.from' back) • (Z (I.from' back) i).2)‖≤Step.regErr C N := by
    obtain ⟨h1,h2⟩ := regular_step_position I E Z hE hZ ht hh i (8*scds N+Cf*I.h) (by positivity) (hvel i hi) u hu back
    refine ⟨h1.trans (by linarith),h2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hCf.le hh.le]) hh.le).trans hCoeff
  refine ⟨hpos,?_⟩
  have hreg : Step.regErr C N≤I.d := by
    have h := (hsmall N (by omega) hN2).1
    rw [pow_zero,mul_one] at h
    rw [hI.2]; exact h.trans (by rw [←hI.2]; linarith)
  let z := Z I.a
  have hTest : RegularTests z Cs Ct mt m₁ := by simpa only [z,I,Run.inner,Run.bare,hET] using hAll te hte Z hZ hpass j hj
  obtain ⟨hBox,hSpeed,hBig,D,hD,hTube⟩ := hTest
  have hsc' := (hsc N (by omega) hN2).2.2
  obtain ⟨hFast,hSeed⟩ := regular_seed_count (scH N) (scd N) hN2 (by rw [←hI.1]; exact hh) (by rw [←hI.1]; exact hh1)
    (by rw [←hI.2]; exact hd) z D Ct Cs mt hCt hCs hBox hSpeed hD hsc' hTube
  have hfreePos (i : Fin N) (hi : i∉I.J) (u : ℝ) (hu : u∈Icc I.a I.b) :
      ‖(Z u i).1-((Z I.a i).1+(u-I.a) • (Z I.a i).2)‖≤I.d :=
    (hpos i hi u hu false).2.trans hreg
  obtain ⟨Ex,hEx,hGood⟩ := regular_contact_exceptions I Z ht hd D m₁ hfreePos
  refine ⟨Ex,?_,?_⟩
  · have hEx' : (Ex.card:ℝ)≤((regularFast z).card:ℝ)+((univ.filter fun i=>m₁<(regGraphGroup (ChaosF.S4.flightGraph (50*scd N) (-scH N) (scH N) z) i).card).card:ℝ)+
      (m₁:ℝ)*((regularSeeds (scH N) (scd N) z D).card:ℝ) := by
      rw [←hI.1,←hI.2]
      exact_mod_cast hEx
    have h1 : Cs*likelihoodScale N≤Cs*logScale N^mt*likelihoodScale N := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCs.le (one_le_pow₀ hL)) (by unfold likelihoodScale; positivity)
    have h2 : likelihoodScale N≤logScale N^mt*likelihoodScale N := le_mul_of_one_le_left (by unfold likelihoodScale; positivity) (one_le_pow₀ hL)
    refine hEx'.trans ((add_le_add (add_le_add (hFast.trans h1) (hBig.trans h2)) (mul_le_mul_of_nonneg_left hSeed (by positivity))).trans ?_)
    unfold C
    nlinarith [show 0≤(8+2*Cf)*logScale N^mt*likelihoodScale N by unfold likelihoodScale; positivity]
  · intro i hi hExi
    obtain ⟨hcard,hs⟩ := hGood i hExi
    refine ⟨hcard,?_⟩
    intro u hu
    have hii : i∈I.regComp Z i := by simp [Step.regComp]
    have hvelocity := hvel i hi u hu I.a ⟨le_rfl,ht.order⟩
    have hn := (hspeed N (by omega) hN2)
    have hV : ‖(Z u i).2-(Z I.a i).2‖≤1 := hvelocity.trans (by rw [hI.1]; exact hn)
    have heq : (Z u i).2=((Z u i).2-(Z I.a i).2)+(Z I.a i).2 := by abel
    calc
      _ ≤ ‖(Z u i).2-(Z I.a i).2‖+‖(Z I.a i).2‖ := by nth_rw 1 [heq]; exact norm_add_le _ _
      _ ≤ _ := by nlinarith [hs i hii]
end ChaosF.Proofs
