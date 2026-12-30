module
public import ChaosF.Section7.Proofs.W1HatSharedInputs
public import ChaosF.Section7.Proofs.HatTestsOrdinary
public import ChaosF.Section7.Proofs.HatTestsVisitSums
public import ChaosF.Section7.Proofs.HatTestsVisitBall
public import ChaosF.Section7.Proofs.HatTestsTubeWeighted
public import ChaosF.Section7.Proofs.HatTestsTubeSparse

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical

set_option maxHeartbeats 800000 in
/-- Assemble the shared visit and tube tests from the five already
established W2 witnesses, on their original joint law. -/
theorem w1_hat_visit_tube (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt (w1HatVisitTube κ) := by
  obtain ⟨A,hA,mA,nA,H⟩ := hat_tests_ordinary_witness P hP Bs T pad Cf cf κ (a+1+1+1) hκ (by linarith) Cl ml Ct mt
  obtain ⟨B,hB,mB,nB,I⟩ := hat_tests_visit_sums P hP Bs T pad Cf cf κ (a+1+1+1) Cl ml hκ (by linarith) χ hχ
  obtain ⟨D,hD,mD,nD,J⟩ := hat_tests_visit_ball P hP Bs T pad Cf cf κ (a+1+1) Cl ml hκ (by linarith) χ hχ
  obtain ⟨E,hE,mE,nE,K⟩ := hat_tests_tube_weighted P hP Bs T pad Cf cf κ (a+1+1) Cl ml hκ (by linarith) χ hχ
  obtain ⟨G,hG,mG,nG,M⟩ := hat_tests_tube_sparse P hP Bs T pad Cf cf κ (a+1+1) Cl ml hκ (by linarith) χ hχ
  let C := A+B+D+E+G
  let m := mA+mB+mD+mE+mG
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,1,hC,one_pos,m,nA+nB+nD+nE+nG,?_⟩
  intro F N L hn hF ho
  have hlog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hp : 1≤likelihoodScale N := (tut_log_le_p N (by have := hF.two; omega)).2
  have hτ : 0≤scTau N := by unfold scTau powScale; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hh : 0≤L.I.h := (arr_rep_time hF.two ho.1).1.le
  have hff : 0≤ff N := by unfold ff; positivity
  have hr : 0≤scRf N := by unfold scRf powScale; positivity
  have hm (X : ℝ) (k : ℕ) (hx : 0≤X) (hxc : X≤C) (hk : k≤m) :
      X*logScale N^k≤C*logScale N^m :=
    mul_le_mul hxc (pow_le_pow_right₀ hlog hk) (pow_nonneg (zero_lt_one.trans_le hlog).le _) hC.le
  have haA := hm A mA hA.le (by unfold C; linarith) (by unfold m; omega)
  have haB := hm B mB hB.le (by unfold C; linarith) (by unfold m; omega)
  have haD := hm D mD hD.le (by unfold C; linarith) (by unfold m; omega)
  have haE := hm E mE hE.le (by unfold C; linarith) (by unfold m; omega)
  have haG := hm G mG hG.le (by unfold C; linarith) (by unfold m; omega)
  have hHI := current_offgood_and (a:=a+1+1) hp (H F N L (by omega) hF ho.1) (I F N L (by omega) hF ho)
  -- Combine three equal-confidence events by first intersecting two,
  -- then intersecting at the next lower confidence.
  have hHIK := current_offgood_and (a:=a+1) hp hHI (K F N L (by omega) hF ho)
  have hJM := current_offgood_and (a:=a+1) hp (J F N L (by omega) hF ho) (M F N L (by omega) hF ho)
  obtain ⟨W,hW,hgood,Wh,hWh,hWhprob,hconf⟩ := current_offgood_and (a:=a) hp hHIK hJM
  refine ⟨W,hW,?_,Wh,hWh,hWhprob,hconf⟩
  intro p hp'
  dsimp only
  intro S₀ hprice hrow
  obtain ⟨⟨⟨hord,⟨Ob,hOb,hb⟩⟩,⟨Oe,hOe,he⟩⟩,⟨⟨Od,hOd,hd⟩,Og,hOg,hg⟩⟩ := hgood p hp'
  obtain ⟨Oa,hOa,ha'⟩ := hord S₀ hprice hrow
  let O := (((Oa∪Ob)∪Od)∪Oe)∪Og
  have hcO : (O.card:ℝ)≤(Oa.card:ℝ)+Ob.card+Od.card+Oe.card+Og.card := by
    have h₁ : ((Oa∪Ob).card:ℝ)≤(Oa.card:ℝ)+Ob.card := by exact_mod_cast card_union_le Oa Ob
    have h₂ : (((Oa∪Ob)∪Od).card:ℝ)≤((Oa∪Ob).card:ℝ)+Od.card := by exact_mod_cast card_union_le (Oa∪Ob) Od
    have h₃ : ((((Oa∪Ob)∪Od)∪Oe).card:ℝ)≤(((Oa∪Ob)∪Od).card:ℝ)+Oe.card := by exact_mod_cast card_union_le ((Oa∪Ob)∪Od) Oe
    have h₄ : (O.card:ℝ)≤((((Oa∪Ob)∪Od)∪Oe).card:ℝ)+Og.card := by exact_mod_cast card_union_le (((Oa∪Ob)∪Od)∪Oe) Og
    linarith
  have hpow (X : ℝ) (k : ℕ) (hx : 0≤X) (hk : k≤m) :
      X*logScale N^k*likelihoodScale N≤X*logScale N^m*likelihoodScale N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hk) hx) (by linarith)
  refine ⟨O,hcO.trans ?_,?_⟩
  · calc
      _ ≤ A*logScale N^m*likelihoodScale N+B*logScale N^m*likelihoodScale N+
          D*logScale N^m*likelihoodScale N+E*logScale N^m*likelihoodScale N+
          G*logScale N^m*likelihoodScale N :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (hOa.trans (hpow A mA hA.le (by unfold m; omega)))
          (hOb.trans (hpow B mB hB.le (by unfold m; omega))))
          (hOd.trans (hpow D mD hD.le (by unfold m; omega))))
          (hOe.trans (hpow E mE hE.le (by unfold m; omega))))
          (hOg.trans (hpow G mG hG.le (by unfold m; omega)))
      _ = _ := by unfold C; ring
  intro S hs
  have hnot (i : Fin N) (hi : i∈S) : i∉O := (mem_sdiff.mp (hs hi)).2
  have hsub (Q : Finset (Fin N)) (hQ : Q⊆O) : S⊆Qᶜ :=
    fun i hi=>Finset.mem_compl.mpr (fun hj=>hnot i hi (hQ hj))
  have hsa : S⊆S₀\Oa := fun i hi=>mem_sdiff.mpr ⟨(mem_sdiff.mp (hs hi)).1,
    fun hj=>hnot i hi (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hj))))⟩
  have H₁ := ha' S hsa
  have H₂ := hb S (hsub Ob fun i hi=>mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hi))))
  have H₃ := hd S (hsub Od fun i hi=>mem_union_left _ (mem_union_left _ (mem_union_right _ hi)))
  have H₄ := he S (hsub Oe fun i hi=>mem_union_left _ (mem_union_right _ hi))
  have H₅ := hg S (hsub Og fun i hi=>mem_union_right _ hi)
  refine ⟨⟨H₁.speed,fun i hi=>(H₁.degree i hi).trans haA,?_,?_,?_⟩,⟨?_,?_,fun i hi=>(H₁.row i hi).trans haA,fun i=>(H₁.col i).trans haA,?_⟩⟩
  · intro z hz
    have hz0 : 0≤z := (show 0≤F.E.ε N by unfold Env.ε coreRadius; positivity).trans hz.1
    exact (H₂.1 z hz).trans (mul_le_mul_of_nonneg_right haB (by positivity))
  · intro z hz
    exact (H₂.2 z hz).trans (mul_le_mul_of_nonneg_right haB hτ)
  · intro z hz x
    exact (H₃ z hz x).trans (mul_le_mul_of_nonneg_right haD (by positivity))
  · intro w r u a b h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hmin : 0≤min 1 (u^4) := le_min zero_le_one (by positivity)
    exact (H₁.tubeCoarse w r u a b h₁ h₂ h₃ h₄ h₅ h₆ h₇).trans (mul_le_mul_of_nonneg_right haA (by positivity))
  · intro z hz w r u a b h₁ h₂ h₃ h₄ h₅ h₆
    have hr0 := hr.trans h₅
    have hmin : 0≤min 1 (u^4) := le_min zero_le_one (by positivity)
    refine (H₄ z hz w r u a b h₁ h₂ h₃ h₄ h₅ h₆).trans (mul_le_mul_of_nonneg_right haE ?_)
    split_ifs <;> positivity
  · intro z hz x r u h₁ h₂ h₃ h₄
    have hmin : 0≤min 1 (u^4) := le_min zero_le_one (by positivity)
    exact (H₅ z hz x r u h₁ h₂ h₃ h₄).trans (mul_le_mul_of_nonneg_right haG (by unfold arr_sparse_cost; positivity))

/-- Exact translated near clause; no additional probabilistic input. -/
theorem w1_hat_near_field (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
          ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
            ∑ l∈((S₀.erase i).erase j).erase k,(bn F L false Z S₀ i l+bn F L false Z S₀ k l)≤
          A*(L.nn*scTau L.nn^3*L.sq)) :=
  w1_hat_near_field_from_tests P hP Bs T pad Cf cf κ a Cl ml Ct mt hκ ha χ hχ
    (w1_hat_near_inputs P hP Bs T pad Cf cf κ (a+1) Cl ml Ct mt hκ (by linarith) χ
      (w1_hat_visit_tube P hP Bs T pad Cf cf κ (a+1+1) Cl ml Ct mt hκ (by linarith) χ hχ))

end ChaosF.Proofs
