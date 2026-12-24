module
public import ChaosF.Section4.Proofs.FdiffDirectional
public import ChaosF.Section4.Proofs.FdiffRegSmall
public import ChaosF.Section4.Proofs.FdiffPruneBoth

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Exact interface of the separately assigned frozen S4.pair_difference
node. This is a proof parameter, not an axiom. -/
def FdiffPairInput (χ : ℝ → ℝ) (T pad Cf cf Cl : ℝ) (ml : ℕ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ Z : ℝ → Config N, E.Solution Z → ∀ back, ∀ S₀ : Finset (Fin N),
      I.Prices E back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) → ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 2 →
        (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ Δ * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) →
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), I.fdiff E Z K back i j ≤ C * logScale N ^ m * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) * Δ)

set_option maxHeartbeats 700000 in
/-- Frozen force_difference_sum, as a function of the proof of the
separately assigned pair_difference. All other dependencies are closed. -/
theorem force_difference_sum_of_pair (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ)
    (hPair : FdiffPairInput χ T pad Cf cf Cl ml) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), ChaosF.S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ back, ∑ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,m₁,0,0,?_⟩
    intro E hE hET N _ hN
    refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
    intro te hte Z hZ hpass R hR j hj I S₀ S hl
    obtain ⟨s,_,hs⟩ := hl.square false
    have hsum : 0≤∑ i∈S₀,s i^2 := sum_nonneg fun _ _=>sq_nonneg _
    have hH : 0<scH N := by unfold scH powScale; positivity
    have hL : 1≤logScale N := eib_L_ge_one hN
    have hneg : Cl*logScale N^ml*scH N<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (by positivity)) hH
    linarith
  obtain ⟨Cpair,hCpair,mc,n₁,hpair⟩ := hPair
  obtain ⟨C₁,Cp,hC₁,hCp,mf,mp,n₂,htests⟩ := fdiff_inner_tests χ hχ T pad Cf cf a ha Cl ml
  obtain ⟨Cfar,hCfar,hfarsec⟩ := fdiff_far_secant χ hχ
  obtain ⟨Ccut,hCcut,hcut⟩ := fdiff_radial_coulomb χ hχ
  obtain ⟨Cs,hCs,hsec⟩ := square_exterior_secant χ hχ
  obtain ⟨n₃,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₄,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₅,hsmall⟩ := fdiff_reg_small Cl hCl ml
  obtain ⟨n₆,hcore⟩ := miss_core_small
  let Cf₁ := max C₁ Cfar
  have hCf₁ : 0<Cf₁ := hC₁.trans_le (le_max_left _ _)
  let Cdir := 2*Cf₁*(1+Cl)*(1+Cf₁)+Ccut*Cl+Cpair*(1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2)+1
  let Cprune := Cl+2*(m₁:ℝ)*(1+Cl)*Cp
  let C := Cdir+Cprune
  have hCdir : 0<Cdir := by unfold Cdir; positivity
  have hCprune : 0≤Cprune := by unfold Cprune; positivity
  have hC : 0<C := by unfold C; positivity
  let m := mc+3*ml+mf+mp+2
  refine ⟨C,hC,m,m₁,16,max n₁ (max n₂ (max n₃ (max n₄ (max n₅ n₆)))),?_⟩
  intro E hE hET N hN hN2
  obtain ⟨𝒯,G,hcard,hG,hAll⟩ := htests E hE hET N (by omega) hN2
  refine ⟨𝒯,G,hcard,hG,?_⟩
  intro te hte Z hZ hpass R hR j hj I S₀ S hl
  have hte' : te∈obsMesh T N := hET ▸ hte
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hI : I.Inner := ⟨rfl,rfl⟩
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hTest := hAll te hte Z hZ hpass R j hj
  choose D A hD hA hPrice using (fun back : Bool => (hTest back).2)
  obtain ⟨S',hsub,hlist,hbad⟩ := fdiff_prune_both I E Z Cl Cp hCl hCp ml mp m₁ hN2 S₀ S D hl.target (fun b=>(hl.prices b).1) hD
    (by unfold I Run.inner; exact le_add_of_nonneg_right (by positivity))
  have hL : 1≤logScale N := eib_L_ge_one hN2
  have hp0 : 0≤I.P := by unfold I Run.inner likelihoodScale; positivity
  have hprune : Cprune*logScale N^(ml+mp)≤C*logScale N^m := by
    apply mul_le_mul
    · unfold C; linarith
    · exact pow_le_pow_right₀ hL (by unfold m; omega)
    · positivity
    · exact hC.le
  have hlist' : I.IsList Z (C*logScale N^m) m₁ S' :=
    ⟨hlist.closed,hlist.avoid,hlist.bounded,hlist.speed,hlist.missing.trans (mul_le_mul_of_nonneg_right hprune hp0)⟩
  refine ⟨S',hsub,hlist',?_⟩
  intro K hK back
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hεR : E.ε N≤dPlus I.h N/2 := by linarith [ratio_d_le_near I hN2 (Or.inl hI)]
  have hτ : I.d ≤ scTau N := by
    rw [hI.2]; unfold scd scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hετ : E.ε N ≤ scTau N/4 := by linarith
  have hRpos : 0<dPlus I.h N := (far_square_scales I hN2 hI).1
  have hfarSec (x y : Pos) (hy : dPlus I.h N≤‖y‖) (hxy : ‖x-y‖≤‖y‖/2)
      (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) : ‖K x-K y‖≤Cf₁*‖x-y‖/(max (dPlus I.h N) ‖y‖)^3 :=
    (hfarsec hN2 E hE _ hRpos hεR hετ x y hy hxy K hK).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  have hFar (S : Finset (Fin N))
      (hs : ∀ i∈S,∑ j∈S.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)≤Cl*logScale N^ml*(charge N/I.d^3)) :
      ∑ i∈S,(∑ j∈S.erase i,I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j))^2≤Cf₁*logScale N^mf*N :=
    ((hTest back).1 S hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  have hreg := (hsmall N (by omega) hN2).1
  rw [←hI.2] at hreg
  have hh₀ := (hsmall N (by omega) hN2).2
  have hDwell (i : Fin N) (hi : i∈S₀) (j : Fin N) (hj : j∈S₀) :=
    hdwell N (by omega) hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) j)
      ((hl.prices back).1.speed i hi) ((hl.prices back).1.speed j hj)
  have hbound := fdiff_directional I E Z hE ht' hZ hN2 hI χ hχ he hed Cl hCl ml m₁ S₀ S S' (D back) hl hsub hreg hh₀ back (A back) (hbad back) (hA back) Cp hCp mp (hPrice back)
      Cf₁ hCf₁ mf hFar hfarSec Ccut hCcut hcut Cs hCs (hsec E.ζ hE.cut _ _ he hd hed) (fun i hi j hj=>(hDwell i hi j hj).1)
      (fun i hi j hj=>(hDwell i hi j hj).2) Cpair hCpair mc (hpair E hE hET N (by omega) hN2 I hI ht Z hZ back S₀ (hl.prices back).1) K hK
  change _≤Cdir*logScale N^m*(I.h*CPlus (E.ε N) I.h I.d N) at hbound
  rw [←hI.1,←hI.2]
  exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (by unfold CPlus a0 Omega scD charge likelihoodScale; positivity))
end ChaosF.Proofs
