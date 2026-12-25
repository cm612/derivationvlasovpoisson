module

public import ChaosF.Section4.Proofs.SttLa
public import ChaosF.Section4.Proofs.FdiffDirectional
public import ChaosF.Section4.Proofs.FdiffPruneBoth

/-! # `signed_to_triple`, P2c (second part): the near and far sums of the Taylor remainders in one direction -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4
set_option backward.isDefEq.respectTransparency false

/-- `fdiff_near_aggregate` with the force differences replaced by any pair quantity `F` with the same pair bound. -/
theorem stt_near_aggregate {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z) (hN : 2≤N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0<I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8) (back : Bool)
    (hhalf : ∀ t∈Icc I.a I.b,ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S,∀ k∈S,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2)≤
        16*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k))
    (hweighted : ∀ l∈S,∀ k∈S,∀ t∈Icc I.a I.b,
      (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2))≤
      112*logScale N*ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) t*
        I.pb E back (Z (I.from' back) l) (Z (I.from' back) k)/I.pu E back (Z (I.from' back) l) (Z (I.from' back) k))
    (A : Fin N → Fin N → ℝ) (R M : Fin N → ℝ)
    (hA : ∀ l k,0≤A l k) (hR : ∀ l,0≤R l) (hM : ∀ l,0≤M l)
    (hExt : ∀ l k,∀ t∈Icc I.a I.b,‖I.extImp E χ I.d back (Z (I.from' back)) ((univ.erase l).erase k) t l‖≤A l k)
    (hDiff : ∀ l∈S,∑ k∈univ.erase l,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back l k≤R l+M l)
    (C : ℝ) (hC : 0<C) (m : ℕ) (F : Fin N → Fin N → ℝ)
    (hpair : ∀ i∈S,∀ j∈S,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      F i j≤C*logScale N^m*(I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)*Δ))
    (Q : Fin N → Fin N → Prop) (hQnear : ∀ i j,Q i j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j)) :
    let z := Z (I.from' back)
    let b := fun i j=>I.pb E back (z i) (z j)
    let u := fun i j=>I.pu E back (z i) (z j)
    let r := fun i j=>I.pr E back (z i) (z j)
    let U := fun i j=>I.h*b i j/r i j
    let V := fun i j=>∑ k∈((S.erase i).erase j).filter (fun k=>r i k≤I.d),b i k
    fdiffEdgeSum S Q F≤
      C*logScale N^m*(1792*logScale N*fdiffEdgeSum S Q (fun i j=>b i j^2/u i j)+
        128*fdiffEdgeSum S Q (fun i j=>U i j*(V i j+V j i))+
        fdiffEdgeSum S Q (fun i j=>U i j*(A i j+A j i+4*Cf*charge N*I.h))+
        fdiffEdgeSum S Q (fun i j=>U i j*(R i+R j))+
        fdiffEdgeSum S Q (fun i j=>U i j*(M i+M j))) := by
  classical
  intro z b u r U V
  have hL : 1≤logScale N := eib_L_ge_one hN
  have hpoint (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈(S.erase i).filter (Q i)) :
    F i j≤C*logScale N^m*(1792*logScale N*(b i j^2/u i j)+
      128*(U i j)*(V i j+V j i)+U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h)) := by
    have hj' := (mem_filter.mp hj).1
    have hjS := mem_of_mem_erase hj'
    have hij := (ne_of_mem_erase hj').symm
    have hnear' := hQnear i j (mem_filter.mp hj).2
    obtain ⟨Δ,hΔ0,hΔ1,hΔ,hbΔ⟩ := fdiff_near_ratio I E Z hE ht hZ hN χ hχ he hd hh hed hnear S Λ δ m₁ hlist hδ back i j hi hjS hij hnear' hhalf hdwell hweighted A R M hA hR hM hExt hDiff
    exact (hpair i hi j hjS hij hnear' Δ hΔ0 hΔ1 hΔ).trans (mul_le_mul_of_nonneg_left hbΔ (by positivity))
  calc
    _ ≤ fdiffEdgeSum S Q (fun i j=>C*logScale N^m*(1792*logScale N*(b i j^2/u i j)+
      128*(U i j)*(V i j+V j i)+U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h))) := by unfold fdiffEdgeSum; exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>hpoint i hi j hj
    _ = _ := by
      have heq (i j : Fin N) : U i j*(A i j+A j i+R i+R j+M i+M j+4*Cf*charge N*I.h)=
        U i j*(A i j+A j i+4*Cf*charge N*I.h)+U i j*(R i+R j)+U i j*(M i+M j) := by ring
      have heq₂ (i j : Fin N) : 128*U i j*(V i j+V j i)=128*(U i j*(V i j+V j i)) := by ring
      simp_rw [heq,heq₂,fdiff_edge_mul,fdiff_edge_add,fdiff_edge_mul]
      ring

set_option maxHeartbeats 600000 in
/-- **The near pairs** (copy of the near part of `fdiff_directional`). -/
theorem stt_near_directional {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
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
    (Cpair : ℝ) (hCpair : 0<Cpair) (mc : ℕ) (F : Fin N → Fin N → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hpair : ∀ i∈S₀,∀ j∈S₀,i≠j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
      ∀ Δ : ℝ,0≤Δ → Δ≤1/2 →
      (∀ t∈Icc I.a I.b,‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        Δ*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖) →
      F i j≤Cpair*logScale N^mc*(I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)*Δ)) :
    ∑ i∈S',∑ j∈(S₀.erase i).filter (fun j=>I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),F i j≤
      (2*1*(1+Cl)*(1+1)+1*Cl+Cpair*(1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2)+1)*
        logScale N^(mc+3*ml+0+mp+2)*(I.h*CPlus (E.ε N) I.h I.d N) := by
  classical
  let L := logScale N
  let Λ := Cl*L^ml
  let z := Z (I.from' back)
  let P := fun i j=>I.near E back (z i) (z j)
  let Q := fun i j=>P i j ∧ (i∈S' ∨ j∈S')
  let Vset := S₀.filter (fun i=>i∈S ∨ ∃ j∈S,i≠j ∧ P i j)
  let B := fun i j=>I.pb E back (z i) (z j)
  let U := fun i j=>I.h*B i j/I.pr E back (z i) (z j)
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
  have hNear := stt_near_aggregate I E Z hE ht hZ hN χ hχ he hd hh hed (ratio_d_le_near I hN (Or.inl hI)) S₀ Λ _ m₁ hl.source hreg back hhalf hdwell hweighted
    A R' M hA hR hM hExt hRbound Cpair hCpair mc F hpair Q (fun i j h=>h.1)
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
  have hNear' : fdiffEdgeSum S₀ Q F≤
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
  have hNearSum : ∑ i∈S',∑ j∈(S₀.erase i).filter (P i),F i j≤fdiffEdgeSum S₀ Q F := by
    apply fdiff_edge_extend S' S₀ P Q F hF0 (hS'.trans hl.sub)
    intro i hi j hj
    exact (@Finset.mem_filter (Fin N) (Q i) (fun a=>Classical.propDecidable (Q i a)) (S₀.erase i) j).mpr ⟨(mem_filter.mp hj).1,⟨(mem_filter.mp hj).2,Or.inl hi⟩⟩
  have hpos : 0≤I.h*CPlus (E.ε N) I.h I.d N := by
    refine mul_nonneg hh.le ?_
    unfold CPlus a0 Omega scD charge likelihoodScale; positivity
  have hmiss0 : 0≤(1:ℝ)*(Cl*logScale N^ml)*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)) := by
    refine mul_nonneg (by rw [one_mul]; exact hΛ) (mul_nonneg (mul_nonneg hh.le ?_) (add_nonneg ?_ hh.le))
    · unfold likelihoodScale; positivity
    · unfold charge; positivity
  have h := fdiff_final_scale_combine I E hE hN hI Cl 1 1 Cs Cp Cpair hCl zero_le_one zero_le_one hCs.le hCp.le hCpair.le ml 0 mp mc 0
    (∑ i∈S',∑ j∈(S₀.erase i).filter (P i),F i j) 0
    (by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (hNearSum.trans hNear') hmiss0
  dsimp only at h
  simp only [add_zero, zero_add] at h ⊢
  exact h

end ChaosF.Proofs
