module
public import RepulsiveChaos.Likelihood.Outer.PairTest
public import RepulsiveChaos.Likelihood.Outer.NearAlgebra
public import RepulsiveChaos.Likelihood.Outer.NearForce
public import RepulsiveChaos.Likelihood.Outer.NearConfidence
public import RepulsiveChaos.Likelihood.Outer.NearNumerical

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
theorem middle_near_repeated_test_proof (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        let g := middleGrad χ δ σ N f φ t
        let D := forceRow δ σ f t Z
        let s2 := (scatterS δ N)^2
        |∑ i, inner ℝ
          (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (Z i) (Z j))
          (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ ‖(Z i).1-(Z k).1‖ ≤ s2), D i k)| +
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ s2 < ‖(Z i).1-(Z j).1‖),
          |inner ℝ (g (Z i) (Z j)) (D i j)|) ≤ likelihoodScale δ N*(N:ℝ)^(-γ) := by


  by_cases hc : 0 < Cdata
  swap
  · exact ⟨1,by norm_num,0,fun f hf => False.elim (hc hf.C_pos)⟩
  obtain ⟨Cg,hCg,K,Ng,hg⟩ := middleGrad_bounds_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Nc,hNc⟩ := outer_near_confidence δ a hδ hδ' ha
  let V := ∫ v : Pos, Real.exp (-(cdata*‖v‖))
  let M0 := |Cdata| *V
  let A := 1+(1+2*Cdata)+(4*Real.pi*M0+1+2*Cdata)+
    (8*Real.pi*M0+2*Cdata*Cdata*volume.real (Metric.ball (0:Pos) 1)*V)
  have hV : 0 ≤ V := integral_nonneg fun _ => (Real.exp_pos _).le
  have hM0 : 0 ≤ M0 := mul_nonneg (abs_nonneg _) hV
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1+2*Cdata ≤ A := by dsimp [A]; linarith [show 0 ≤ 4*Real.pi*M0 by positivity,
    show 0 ≤ 8*Real.pi*M0+2*Cdata*Cdata*volume.real (Metric.ball (0:Pos) 1)*V by positivity]
  have hA2 : 4*Real.pi*M0+1+2*Cdata ≤ A := by dsimp [A]; linarith [show 0 ≤ 8*Real.pi*M0+2*Cdata*Cdata*volume.real (Metric.ball (0:Pos) 1)*V by positivity]
  have hA3 : 8*Real.pi*M0+2*Cdata*Cdata*volume.real (Metric.ball (0:Pos) 1)*V ≤ A := by dsimp [A]; linarith [show 0 ≤ 4*Real.pi*M0 by positivity]
  let k := a+3
  have hk : 0 < k := by dsimp [k]; linarith
  let Cs := Real.sqrt 3*(Real.sqrt (2*k)+2/3*k)
  let Ct := 2*Real.exp 1+16*(k+1)^2
  let B := Cg*A*((Cs+1)*Ct+2*(k+1))
  have hB : 0 < B := by dsimp [B,Cs,Ct]; positivity
  obtain ⟨Na,hNa⟩ := outer_log_absorb_constant B (δ/4) hB (by positivity) K
  refine ⟨δ/4/2,by positivity,max Ng (max Nc Na),?_⟩
  intro f hf φ hφ N hN hN2 t ht
  have hN1 : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by positivity
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hσ1 : σ < 1 := by linarith
  have htW := stop_padded hf ht
  let μ := markLaw f t
  haveI : IsProbabilityMeasure μ := (markLaw_facts hf t htW).1
  let p := likelihoodScale δ N
  let q := charge N
  let τ := avgTau δ N
  let R := radiusR δ N
  let y := (scatterS δ N)^2
  let M := coreM δ N
  let s := k*p
  let n := ⌈s⌉₊
  let L := Cg*logScale N^K
  let bG := L*q*τ/R^2
  let mG := L*q*τ^2
  have hp : 0 < p := Real.rpow_pos_of_pos hn _
  have hq : 0 < q := inv_pos.mpr hn
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hε := coreRadius_pos hN1 δ
  have hy : 0 < y := by dsimp [y,scatterS]; exact sq_pos_of_pos (Real.sqrt_pos.2 (div_pos hq hε))
  have hM : 0 < M := by dsimp [M,coreM]; exact div_pos hq (sq_pos_of_pos hε)
  have hL : 0 < L := by dsimp [L]; have := outer_logScale_one_le hN2; positivity
  have hbG : 0 < bG := by dsimp [bG]; positivity
  have hmG : 0 < mG := by dsimp [mG]; positivity
  have hyτ : y ≤ τ := (outer_a06_scales δ hδ hδ' hN2).2.2.1
  obtain ⟨hs,hn0,hnb,hbudget⟩ := hNc N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hN2
  let g := middleGrad χ δ σ N f φ t
  obtain ⟨hgm,hgb,hgrows⟩ := hg f hf φ hφ N ((le_max_left _ _).trans hN) hN2 t ht
  have hgmean (z : Phase) : (∫ w, ‖g z w‖ ∂μ) ≤ mG := by
    exact (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)).trans (hgrows z).2.2.2
  let H := outerForceEnvelope δ σ Cdata N
  obtain ⟨hHm,hHb,hHfar⟩ := outer_forceEnvelope_caps δ σ Cdata hN1 hδ hδ' hσ hσ1 hc.le
  have hHsym : ∀ z w, H z w = H w z := outer_forceEnvelope_symm δ σ Cdata N
  have hHcap (z w : Phase) : H z w ∈ Icc 0 (A*M) :=
    ⟨(hHb z w).1,(hHb z w).2.trans (mul_le_mul_of_nonneg_right hA1 hM.le)⟩
  have hHmean (z : Phase) : (∫ w, H z w ∂μ) ≤ A*q := by
    exact (outer_forceEnvelope_row hf htW δ σ hN1 hσ hσ1 z).trans
      ((mul_le_mul_of_nonneg_left hA2 hq.le).trans_eq (by ring))
  let Hcut (r : ℝ) (z w : Phase) := if ‖z.1-w.1‖ ≤ r then H z w else 0
  have hcutm (r : ℝ) : Measurable (Function.uncurry (Hcut r)) :=
    Measurable.ite (measurableSet_le ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)).norm measurable_const) hHm measurable_const
  have hcutle (r : ℝ) (z w : Phase) : Hcut r z w ≤ H z w := by
    unfold Hcut; split
    · exact le_rfl
    · exact (hHcap z w).1
  have hcutcap (r : ℝ) (z w : Phase) : Hcut r z w ∈ Icc 0 (A*M) := by
    refine ⟨?_,(hcutle r z w).trans (hHcap z w).2⟩
    unfold Hcut; split
    · exact (hHcap z w).1
    · exact le_rfl
  have hcutmean (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (z : Phase) :
      (∫ w, Hcut r z w ∂μ) ≤ A*q*r := by
    calc
      _ ≤ q*(8*Real.pi*M0+2*Cdata*Cdata*volume.real (Metric.ball (0:Pos) 1)*V)*r :=
        by simpa only [Hcut,H,μ,q,M0,V,neg_mul] using outer_forceEnvelope_near_row hf htW δ σ hN1 hσ hσ1 hr hr1 z
      _ ≤ q*A*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA3 hq.le) hr.le
      _ = _ := by ring
  obtain ⟨G1,hG1,hP1,hrow1⟩ := outer_row_good_nonneg (N:=N) μ (fun z w => ‖g z w‖)
    hgm.norm hbG hmG.le hs.le (fun z w => ⟨norm_nonneg _,hgb z w⟩) hgmean
  obtain ⟨G2,hG2,hP2,hrow2⟩ := outer_row_good_signed (N:=N) μ g hgm hbG hmG.le hs.le hgb hgmean
    (fun z => (hgrows z).2.1)
  obtain ⟨G3,hG3,hP3,hrow3⟩ := outer_row_good_nonneg (N:=N) μ H hHm
    (show 0 < A*M by positivity) (show 0 ≤ A*q by positivity) hs.le hHcap hHmean
  obtain ⟨G4,hG4,hP4,hrow4⟩ := outer_pair_total_test (N:=N) μ (Hcut y) (hcutm y)
    (show 0 ≤ A*M by positivity) (show 0 ≤ A*q*y by positivity) (hcutcap y)
    (hcutmean y hy (hyτ.trans hτ1)) n hn0
  obtain ⟨G5,hG5,hP5,hrow5⟩ := outer_pair_total_test (N:=N) μ (Hcut τ) (hcutm τ)
    (show 0 ≤ A*M by positivity) (show 0 ≤ A*q*τ by positivity) (hcutcap τ)
    (hcutmean τ hτ hτ1) n hn0
  let G := G1 ∩ G2 ∩ G3 ∩ G4 ∩ G5
  refine ⟨G,⟨(((hG1.inter hG2).inter hG3).inter hG4).inter hG5,?_⟩,?_⟩
  · let P := productLaw f t N
    change P Gᶜ ≤ ENNReal.ofReal (1*Real.exp (-a*p))
    have h : P Gᶜ ≤ P G1ᶜ+P G2ᶜ+P G3ᶜ+P G4ᶜ+P G5ᶜ := by
      simp only [G,compl_inter]
      exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    refine h.trans ?_
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add hP1 hP2) hP3) hP4) hP5
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [hbudget]
  · intro Z hZ
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hZ
    let dRow := 2*((N:ℝ)*(A*q)+s*(A*M))
    let gRow := 2*((N:ℝ)*mG+s*bG)
    let gSigned := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(bG*mG))*s)+2/3*bG*s)
    let dNear := 2*Real.exp 1*((N:ℝ)^2*(A*q*y))+4*(n:ℝ)*(2*dRow)
    let dMid := 2*Real.exp 1*((N:ℝ)^2*(A*q*τ))+4*(n:ℝ)*(2*dRow)
    let dFar := A*q/τ^2
    have hdRow : 0 ≤ dRow := by dsimp [dRow]; positivity
    have hsums (r : ℝ) (i : Fin N) :
        (∑ j ∈ Finset.univ.erase i, Hcut r (Z i) (Z j))+
        (∑ j ∈ Finset.univ.erase i, Hcut r (Z j) (Z i)) ≤ 2*dRow := by
      have hleft := (Finset.sum_le_sum (fun j _ => hcutle r (Z i) (Z j))).trans (hrow3 Z h3 i)
      have hright : (∑ j ∈ Finset.univ.erase i, Hcut r (Z j) (Z i)) ≤ dRow := by
        calc _ ≤ ∑ j ∈ Finset.univ.erase i, H (Z j) (Z i) :=
              Finset.sum_le_sum (fun j _ => hcutle r (Z j) (Z i))
          _ = ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) := Finset.sum_congr rfl (fun j _ => hHsym _ _)
          _ ≤ _ := hrow3 Z h3 i
      linarith only [hleft,hright]
    have hleSum (r : ℝ) :
        (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(Z i).1-(Z j).1‖ ≤ r),
          ‖forceRow δ σ f t Z i j‖) ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, Hcut r (Z i) (Z j) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro j _
      unfold Hcut
      split
      · exact outer_forceRow_le_envelope hf htW hN2 δ σ Z i j
      · exact le_rfl
    have hnear := (hleSum y).trans (hrow4 Z h4 (2*dRow) (by positivity) (hsums y))
    have hmid := (hleSum τ).trans (hrow5 Z h5 (2*dRow) (by positivity) (hsums τ))
    have hfar (i j : Fin N) (hij : i ≠ j) (hr : τ < ‖(Z i).1-(Z j).1‖) :
        ‖forceRow δ σ f t Z i j‖ ≤ dFar :=
      (outer_forceRow_le_envelope hf htW hN2 δ σ Z i j).trans
        ((hHfar (Z i) (Z j) hr).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA1 hq.le) (sq_nonneg τ)))
    have htest := outer_near_repeated_algebra (fun i j => g (Z i) (Z j)) (forceRow δ σ f t Z)
      (fun i j => ‖(Z i).1-(Z j).1‖) y τ bG gSigned dNear dMid dFar gRow hbG.le
      (by dsimp [gSigned]; positivity) (by dsimp [dNear]; positivity)
      (by dsimp [dMid]; positivity) (by dsimp [dFar]; positivity)
      (by dsimp [gRow]; positivity) hyτ (fun i j _ => hgb (Z i) (Z j))
      (hrow2 Z h2) (hrow1 Z h1) hnear hmid hfar
    have hnb' : (n:ℝ) ≤ (k+1)*likelihoodScale δ N := by dsimp [k,n,s,p]; convert hnb using 1 <;> ring
    have hnum := outer_a06_numerical δ hδ hδ' hN2 hL.le hA.le hk.le n hnb'
    have habsorb := hNa N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hN1
    have hfinal : gSigned*dNear+bG*dMid+dFar*((N:ℝ)*gRow) ≤ p*(N:ℝ)^(-(δ/4/2)) := by
      refine hnum.trans ?_
      calc _ = p*(B*logScale N^K*(N:ℝ)^(-δ/4)) := by dsimp [B,Cs,Ct,L]; ring
        _ ≤ _ := by
          rw [show -δ/4 = -(δ/4) by ring,show -(δ/4/2) = -(δ/4)/2 by ring]
          exact mul_le_mul_of_nonneg_left habsorb hp.le
    have he (i : Fin N) : Finset.univ.filter (fun j => j ≠ i) = Finset.univ.erase i := by ext j; simp
    have hef (i : Fin N) (P : Fin N → Prop) [DecidablePred P] :
        Finset.univ.filter (fun j => j ≠ i ∧ P j) = (Finset.univ.erase i).filter P := by ext j; simp
    dsimp only
    simp_rw [hef,he]
    exact htest.trans hfinal

end RepulsiveChaos
