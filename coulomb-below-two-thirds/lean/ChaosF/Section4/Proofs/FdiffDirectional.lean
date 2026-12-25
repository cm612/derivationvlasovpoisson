module
public import ChaosF.Section4.Proofs.FdiffNearAggregate
public import ChaosF.Section4.Proofs.FdiffFinalScalars
public import ChaosF.Section4.Proofs.FdiffFarAggregate
public import ChaosF.Section4.Proofs.FdiffOmittedPair
public import ChaosF.Section4.Proofs.FdiffInnerTests
public import ChaosF.Section4.Proofs.FdiffPrune
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000 in
/-- All deterministic summations for one of the two directions after
the common target pruning. The local pair lemma is the only analytic
input not proved in this group. -/
theorem fdiff_directional {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z) (hN : 2≤N) (hI : I.Inner)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hed : E.ε N≤I.d/16)
    (Cl : ℝ) (hCl : 0≤Cl) (ml m₁ : ℕ) (S₀ S S' D : Finset (Fin N))
    (hl : ChaosF.S4.InnerLists I E χ Z (Cl*logScale N^ml) m₁ S₀ S) (hS' : S'⊆S)
    (hreg : Step.regErr (Cl*logScale N^ml) N≤I.d/8)
    (hhalf₀ : Cl*logScale N^ml*powScale (-20700) N≤1/2)
    (back : Bool) (A : Fin N → Fin N → ℝ) (hbad : ∀ i∈S',i∉fdiffBad I E (Z (I.from' back)) back S₀ D)
    (hExt : ∀ i j,∀ t∈Icc I.a I.b,‖I.extImp E χ I.d back (Z (I.from' back)) ((univ.erase i).erase j) t i‖≤A i j)
    (Cp : ℝ) (hCp : 0<Cp) (mp : ℕ)
    (hPrice : ∑ i∈Dᶜ,∑ j∈(Dᶜ.erase i).filter (fun j=>I.near E back (Z (I.from' back) i) (Z (I.from' back) j) ∧
          I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)^2/I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)≤I.h/likelihoodScale N ∧
          I.h*I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)≤Omega (E.ε N) I.h N),
        I.h*I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pr E back (Z (I.from' back) i) (Z (I.from' back) j)*(A i j+charge N*I.h)≤
          Cp*logScale N^mp*(I.h*CPlus (E.ε N) I.h I.d N))
    (Cf₁ : ℝ) (hCf₁ : 0<Cf₁) (mf : ℕ)
    (hFar : ∀ S : Finset (Fin N), (∀ i∈S,∑ j∈S.erase i,I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j)≤Cl*logScale N^ml*(charge N/I.d^3)) →
      ∑ i∈S,(∑ j∈S.erase i,I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j))^2≤Cf₁*logScale N^mf*N)
    (hfarSec : ∀ x y : Pos,dPlus I.h N≤‖y‖ → ‖x-y‖≤‖y‖/2 →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),‖K x-K y‖≤Cf₁*‖x-y‖/(max (dPlus I.h N) ‖y‖)^3)
    (Ccut : ℝ) (hCcut : 1≤Ccut)
    (hcut : ∀ R : ℝ,0<R → ∀ x y : Pos,0<‖x‖ → 0<‖y‖ →
      ‖radialForce χ (CoulombCutoff.coulombKernel 1) R x-radialForce χ (CoulombCutoff.coulombKernel 1) R y‖≤
        Ccut*‖CoulombCutoff.coulombKernel 1 x-CoulombCutoff.coulombKernel 1 y‖)
    (Cs : ℝ) (hCs : 0<Cs)
    (hsec : ∀ x y : Pos,‖outForce χ E.ζ (E.ε N) I.d x-outForce χ E.ζ (E.ε N) I.d y‖≤
      Cs*‖x-y‖*((max I.d ‖x‖^3)⁻¹+(max I.d ‖y‖^3)⁻¹))
    (hdwell : ∀ l∈S₀,∀ k∈S₀,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2)≤
        16*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k))
    (hweighted : ∀ l∈S₀,∀ k∈S₀,∀ t∈Icc I.a I.b,
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2))≤
      112*logScale N*ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) t*
        I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pu E back (Z (I.from' back) l) (Z (I.from' back) k))
    (Cpair : ℝ) (hCpair : 0<Cpair) (mc : ℕ)
    (hpair : ∀ i∈S₀,∀ j∈S₀,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      ∀ K∈({E.K N,nearK E χ N} : Set (Pos → Pos)),I.fdiff E Z K back i j≤
        Cpair*logScale N^mc*(I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)*Δ))
    (K : Pos → Pos) (hK : K∈({E.K N,nearK E χ N} : Set (Pos → Pos))) :
    let m := mc+3*ml+mf+mp+2
    let C := 2*Cf₁*(1+Cl)*(1+Cf₁)+Ccut*Cl+
      Cpair*(1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2)+1
    ∑ i∈S',∑ j∈univ.erase i,I.fdiff E Z K back i j≤C*logScale N^m*(I.h*CPlus (E.ε N) I.h I.d N) := by
  classical
  intro m C
  let L := logScale N
  let Λ := Cl*L^ml
  let z := Z (I.from' back)
  let P := fun i j=>I.near E back (z i) (z j)
  let Q := fun i j=>P i j ∧ (i∈S' ∨ j∈S')
  let Vset := S₀.filter (fun i=>i∈S ∨ ∃ j∈S,i≠j ∧ P i j)
  let B := fun i j=>I.pb E back (z i) (z j)
  let U := fun i j=>I.h*B i j/I.pr E back (z i) (z j)
  let V := fun i j=>∑ k∈((S₀.erase i).erase j).filter (fun k=>I.pr E back (z i) (z k)≤I.d),B i k
  let M := fun i=>I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN (Or.inl hI)
  have hL : 1≤L := eib_L_ge_one hN
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hCf := hE.data.C_pos
  have hA (i j : Fin N) : 0≤A i j := (norm_nonneg _).trans (hExt i j I.a ⟨le_rfl,ht.order⟩)
  have hM (i : Fin N) : 0≤M i := by unfold M Step.miss; exact sum_nonneg fun j _=>intervalIntegral.integral_nonneg ht.order fun u _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  obtain ⟨s,hs,hs₂⟩ := hl.square back
  have hs0 (i : Fin N) (hi : i∈S₀) : 0 ≤ s i := (norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht.order⟩)
  let R := fun i=>Cs*I.h^2*(∑ j∈S₀,squareKernel I E Z back i j*(s i+s j))
  have hR0 (i : Fin N) (hi : i∈S₀) : 0≤R i := by
    unfold R
    exact mul_nonneg (by positivity) (sum_nonneg fun j hj=>mul_nonneg (square_kernel_nonneg I E Z ht hh hd back i j) (add_nonneg (hs0 i hi) (hs0 j hj)))
  -- Values outside the source list are never charged. Set their row
  -- envelopes to zero to make the nonnegativity statement global.
  let R' := fun i=>if i∈S₀ then R i else 0
  have hR (i : Fin N) : 0≤R' i := by unfold R'; split_ifs with hi; exact hR0 i hi; norm_num
  have hRbound (i : Fin N) (hi : i∈S₀) :
      ∑ j∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i j≤R' i+M i := by
    unfold R'; rw [if_pos hi]
    exact square_exterior_row I E Z hE hZ ht hh hd he χ hχ Cs hCs hsec back s S₀ hs i hi
  have hrel (i : Fin N) (hi : i∈S₀) (j : Fin N) (hj : j∈S₀) (hij : i≠j) (t : ℝ) (ht₁ : t∈Icc I.a I.b) :
      ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖ ≤
        max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖/2 := by
    refine (hl.relative back i hi j hj hij t ht₁).trans ?_
    rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hhalf₀) (by positivity)
  have hhalf (t : ℝ) (ht₁ : t∈Icc I.a I.b) : ratioHalf I E Z S₀ back t := by
    intro u hu i hi j hj hij _
    exact hrel i hi j hj hij u (uIcc_subset_Icc (miss_from_mem ht back) ht₁ hu)
  have hQ (i j : Fin N) : Q i j↔Q j i := by unfold Q P Step.near; rw [ratio_pr_symm I E back (z i) (z j),or_comm]
  have hD (i : Fin N) (hi : i∈S₀) (j : Fin N) (hj : j∈S₀.erase i) (hij : Q i j) : i∉D ∧ j∉D := by
    rcases hij.2 with h|h
    · exact fdiff_bad_excludes I E z back S₀ D i j hi (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm hij.1 (hbad i h)
    · have hh' := fdiff_bad_excludes I E z back S₀ D j i (mem_of_mem_erase hj) hi (ne_of_mem_erase hj) ((hQ i j).mp hij).1 (hbad j h)
      exact ⟨hh'.2,hh'.1⟩
  have hV (i : Fin N) (hi : i∈S₀) (j : Fin N) (hj : j∈S₀.erase i) (hij : Q i j) : i∈Vset := by
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases hij.2 with h|h
    · exact Or.inl (hS' h)
    · exact Or.inr ⟨j,hS' h,(ne_of_mem_erase hj).symm,hij.1⟩
  have hNear := fdiff_near_aggregate I E Z hE ht hZ hN χ hχ he hd hh hed (ratio_d_le_near I hN (Or.inl hI)) S₀ Λ _ m₁ hl.source hreg back hhalf hdwell hweighted
    A R' M hA hR hM hExt hRbound Cpair hCpair mc hpair Q hQ (fun i j h=>h.1) K hK
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := fdiff_near_weights I E z hE ht hN (Or.inl hI) he back S₀ D Vset Λ Cp hΛ hCp mp (hl.prices back).1 (hl.prices back).2 Q hQ
    (fun i j h=>h.1) hD hV A R' M hA hR hM hPrice
  have hs₂' : ∑ i∈S₀,s i^2≤Λ*I.h := by rwa [hI.1]
  let Tmat := 2*Λ*(charge N/I.d^3)
  have hTmat : 0≤Tmat := by unfold Tmat charge; positivity
  have hKr (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀,squareKernel I E Z back i j≤Tmat :=
    square_kernel_row I E Z hE hZ ht hh hd back S₀ Λ _ m₁ hl.source i hi
  have hKc (j : Fin N) (hj : j∈S₀) : ∑ i∈S₀,squareKernel I E Z back i j≤Tmat :=
    (sum_congr rfl (fun i _=>square_kernel_symm I E Z back i j)).le.trans (hKr j hj)
  have hsch := square_schur S₀ (squareKernel I E Z back) (square_kernel_nonneg I E Z ht hh hd back) Tmat hTmat hKr hKc s
  have hR₂ : ∑ i∈S₀,R' i^2≤(Cs*I.h^2)^2*(4*Tmat^2)*(Λ*I.h) := by
    have heq (i : Fin N) (hi : i∈S₀) : R' i^2=(Cs*I.h^2)^2*(∑ j∈S₀,squareKernel I E Z back i j*(s i+s j))^2 := by unfold R' R; rw [if_pos hi,mul_pow]
    rw [sum_congr rfl heq,←mul_sum]
    refine (mul_le_mul_of_nonneg_left hsch (sq_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left hs₂' (by positivity)
  have hRsum0 : 0≤∑ i∈S₀,R' i^2 := sum_nonneg fun i _=>sq_nonneg _
  have hRweight := fdiff_feedback_weight I E hE hN hI Cs Λ hCs.le hΛ (∑ i∈S₀,R' i^2) hRsum0 hR₂
  have hMsum : ∑ i∈Vset,M i≤Λ*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)) := hl.missplus back
  have hMweight := mul_le_mul_of_nonneg_left hMsum (show 0≤2*Omega (E.ε N) I.h N*Λ by unfold Omega likelihoodScale charge; positivity)
  have hNear' : fdiffEdgeSum S₀ Q (fun i j=>I.fdiff E Z K back i j)≤
      Cpair*L^mc*(1792*L*Λ*I.h+128*(2*Λ*(I.h*Real.sqrt ((N:ℝ)*I.h^3)))+
        (1+2*Cf)*2*Cp*L^mp*(I.h*CPlus (E.ε N) I.h I.d N)+
        12*Cs*(1+Λ)^3*L*(I.h*Real.sqrt ((N:ℝ)*I.h^3))+
        2*Omega (E.ε N) I.h N*Λ*(Λ*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)))) := by
    refine hNear.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0≤1792*L by positivity)
    have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0≤(128:ℝ) by norm_num)
    have h₄' := h₄.trans hRweight
    have h₅' := h₅.trans hMweight
    exact (add_le_add (add_le_add (add_le_add (add_le_add h₁' h₂') h₃) h₄') h₅').trans_eq (by ring)
  have hfd0 (i j : Fin N) : 0≤I.fdiff E Z K back i j := intervalIntegral.integral_nonneg ht.order fun t _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  let NearSum := ∑ i∈S',∑ j∈(S₀.erase i).filter (P i),I.fdiff E Z K back i j
  let FarSum := ∑ i∈S',∑ j∈(S₀.erase i).filter (fun j=>¬P i j),I.fdiff E Z K back i j
  let MissSum := ∑ i∈S',∑ j∈S₀ᶜ.erase i,I.fdiff E Z K back i j
  have hNearSum : NearSum≤fdiffEdgeSum S₀ Q (fun i j=>I.fdiff E Z K back i j) := by
    apply fdiff_edge_extend S' S₀ P Q _ hfd0 (hS'.trans hl.sub)
    intro i hi j hj
    exact (@Finset.mem_filter (Fin N) (Q i) (fun a=>Classical.propDecidable (Q i a)) (S₀.erase i) j).mpr ⟨(mem_filter.mp hj).1,⟨(mem_filter.mp hj).2,Or.inl hi⟩⟩
  have hMissSum : MissSum≤Ccut*Λ*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)) := by
    calc
      _ ≤ ∑ i∈S',Ccut*M i := sum_le_sum fun i hi=>fdiff_omitted_row I E Z hE hZ ht hN hd he hed χ hχ Ccut hCcut hcut S₀ Λ _ m₁ hl.source back i (hl.sub (hS' hi)) K hK
      _ ≤ ∑ i∈Vset,Ccut*M i := sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_filter.mpr ⟨hl.sub (hS' hi),Or.inl (hS' hi)⟩) (fun i _ _=>mul_nonneg (by linarith) (hM i))
      _ ≤ _ := by rw [←mul_sum,mul_assoc]; exact mul_le_mul_of_nonneg_left hMsum (by linarith)
  have hFar₂ := hFar S₀ (fun i hi=>fdiff_Bker_row I E Z hE ht hh hd back S₀ Λ _ m₁ hl.source i hi)
  have hRpos : 0<dPlus I.h N := (far_square_scales I hN hI).1
  have hεR : E.ε N≤dPlus I.h N/2 := by linarith [ratio_d_le_near I hN (Or.inl hI)]
  have hFarSum : FarSum≤2*Cf₁*I.h^2*Real.sqrt (Λ*I.h)*Real.sqrt ((Cf₁*L^mf)*(N:ℝ)) := by
    have hh' := fdiff_far_aggregate I E Z hE hZ ht hN hh he χ hχ Cf₁ hCf₁ (dPlus I.h N) hRpos hεR hfarSec back s S₀ S' (hS'.trans hl.sub) hs hrel K hK
    have heq (i : Fin N) : (S₀.erase i).filter (fun j=>¬P i j)=(S₀.erase i).filter (fun j=>dPlus I.h N<I.pr E back (z i) (z j)) := by ext j; simp [P,Step.near,not_le]
    unfold FarSum; simp_rw [heq]
    refine hh'.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs₂') (by positivity)) (Real.sqrt_le_sqrt hFar₂) (by positivity) (by positivity)
  have hSplit : ∑ i∈S',∑ j∈univ.erase i,I.fdiff E Z K back i j=FarSum+NearSum+MissSum := by
    have heq (i : Fin N) : univ.erase i=(S₀.erase i)∪(S₀ᶜ.erase i) := by ext j; simp; tauto
    have hdis (i : Fin N) : Disjoint (S₀.erase i) (S₀ᶜ.erase i) := Finset.disjoint_left.mpr fun j hj hj'=> (mem_compl.mp (mem_of_mem_erase hj')) (mem_of_mem_erase hj)
    simp_rw [heq,sum_union (hdis _),sum_add_distrib]
    unfold FarSum NearSum MissSum
    congr 1
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _=>by rw [←Finset.sum_filter_add_sum_filter_not (S₀.erase i) (P i) (fun j=>I.fdiff E Z K back i j)]; ring
  rw [hSplit]
  exact fdiff_final_scale_combine I E hE hN hI Cl Cf₁ Ccut Cs Cp Cpair hCl hCf₁.le (by linarith) hCs.le hCp.le hCpair.le ml mf mp mc FarSum NearSum MissSum hFarSum (hNearSum.trans hNear') hMissSum
end ChaosF.Proofs
