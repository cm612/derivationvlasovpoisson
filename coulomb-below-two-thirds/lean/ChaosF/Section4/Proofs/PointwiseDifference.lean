module
public import ChaosF.Section4.Proofs.PointwiseNearBound
public import ChaosF.Section4.Proofs.PointwiseDisplacement
public import ChaosF.Section4.Proofs.PointwiseOmissions
public import ChaosF.Section4.Proofs.PointwiseExteriorTests
public import ChaosF.Section5.Proofs.FutureRootTime
public import ChaosF.Section5.Proofs.FutureRetained

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped Interval

set_option maxHeartbeats 750000 in
/-- The precise frozen S:pointwise estimate, using the exact
checked pair-specific half-bound ratio theorem as input. -/
theorem pointwise_difference_of_ratio (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) (hRatioInput : PointwiseRatioInput χ T pad Cf cf Cl ml m₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) → let z := Z (I.from' back)
            ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m *
              (I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i + I.h ^ 2 * ∑ l ∈ S₀.erase i, I.Bker E back I.d (z i) (z l) * (s i + s l) +
                ∑ k ∈ (S₀.erase i).filter (fun k => I.near E back (z i) (z k)), (S4.aStep N * I.pb E back (z i) (z k) ^ 2 / I.pu E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z i) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z i) (z l) / I.pr E back (z i) (z k) +
                  ∑ l ∈ ((S₀.erase i).erase k).filter (fun l => I.pr E back (z k) (z l) ≤ I.d), I.h * I.pb E back (z i) (z k) * I.pb E back (z k) (z l) / I.pr E back (z i) (z k))) := by
  classical
  by_cases hT : 0<T
  swap
  · refine ⟨1,one_pos,0,0,0,2,?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,0,0,2,?_⟩
    intro E hE hET N hN h2
    refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
    intro te hte Z hZ hpass R hR j hj I S₀ S hList
    have hP : 0<I.P := by
      change 0 < likelihoodScale N+_
      exact add_pos_of_pos_of_nonneg (by unfold likelihoodScale; positivity) (Nat.cast_nonneg _)
    have hl : 0 < logScale N := zero_lt_one.trans_le (mid_logScale_one_le N h2)
    have hn : Cl*logScale N^ml*I.P<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (pow_pos hl _)) hP
    exact False.elim ((not_lt_of_ge ((Nat.cast_nonneg Sᶜ.card).trans hList.target.missing)) hn)
  obtain ⟨Ce,hCe,ke,mt,Ne,hTest⟩ := pointwise_exterior_tests χ hχ T pad Cf cf a hT ha
  obtain ⟨Cs,hCs,hSec⟩ := pointwise_exterior_secant hχ
  obtain ⟨Cc,hCc,hFactor⟩ := pointwise_K_far_factor hχ
  obtain ⟨Cr,hCr,mr,Nr,hR⟩ := hRatioInput
  obtain ⟨Cp,hCp,mp,Np,hPair⟩ := pair_difference_proof χ hχ T pad Cf cf Cl ml
  obtain ⟨Nl,hPart⟩ := partition_lengths_proof T hT
  let D := 1+Ce+2*Cs*Cl^2
  let kd := ke+2*ml
  let B := 2*D
  let G := Cl+2*(m₁:ℝ)*(1+2*Cl)*(Ce+Cl)
  let Cn := Cp*Cr*(4*B+1)
  let C := 1+G+32*Cc+Cc+Cn
  let m := mp+mr+kd+4
  have hD : 0<D := by unfold D; positivity
  have hB : 0<B := by unfold B; positivity
  have hCc' : 0<Cc := zero_lt_one.trans_le hCc
  have hG : 0≤G := by unfold G; positivity
  have hCn : 0<Cn := by unfold Cn; positivity
  have hC : 0<C := by unfold C; positivity
  have hCG : G≤C := by unfold C; linarith
  have hCN : Cn≤C := by unfold C; linarith
  have hCF : 32*Cc≤C := by unfold C; linarith
  have hCM : Cc≤C := by unfold C; linarith
  obtain ⟨Ns,hSmall⟩ := pointwise_smallness Cl B ml kd hCl hB.le
  refine ⟨C,hC,m,m₁,mt,max Ne (max Nr (max Np (max Nl Ns))),?_⟩
  intro E hE hET N hN h2
  obtain ⟨hε,hed,hh,hd,hδ,hrel,hsm⟩ := hSmall N (by omega) h2 E.β hE.beta
  obtain ⟨_,_,_,_,_,hL,_,_,_⟩ := hPart N (by omega)
  obtain ⟨F,Gt,hF,hGt,hPass⟩ := hTest E hE hET N (by omega) h2
  refine ⟨F,Gt,hF,hGt,?_⟩
  intro te hte Z hZ hPass'
  have hExt := hPass te hte Z hZ hPass'
  intro R hRvalid j hj I S₀ S hList
  obtain ⟨hI,ht,hPI,hPpos,hia,hib⟩ := future_run_inner h2 hET hT (by simpa only [hET] using hte) hL R j hj
  change I.a=startOf (innerLen T N) j at hia
  change I.b=endOf (innerLen T N) te j at hib
  have ht' : I.InTime E.T := by rw [hET]; exact ht
  let L := logScale N
  let Λ := Cl*L^ml
  let delta := Step.regErr Λ N
  let a₁ := B*L^kd*S4.aOne N
  let Q := I.h*(charge N/I.d^2+I.h)
  have hlog : 1≤L := mid_logScale_one_le N h2
  have hlog0 : 0≤L := zero_le_one.trans hlog
  have hlΛ : 0≤Λ := by unfold Λ; positivity
  have hhh : 0<I.h := by rw [hI.1]; exact hh
  have hdd : 0<I.d := by rw [hI.2]; exact hd
  have he' : E.ε N≤I.d/4 := by rw [hI.2]; change coreRadius E.β N≤scd N/4; linarith
  have hQ : 0<Q := by unfold Q; exact mul_pos hhh (add_pos_of_nonneg_of_pos (div_nonneg (by unfold charge; positivity) (sq_nonneg _)) hhh)
  have hq : 0≤charge N := by unfold charge; positivity
  have hτ : 0<scTau N := by unfold scTau powScale; positivity
  have hA : 0≤S4.aOne N := by unfold S4.aOne a0 scD scH scd scds powScale charge likelihoodScale; positivity
  have hδ' : delta≤I.d/8 := by rw [hI.2]; exact hδ
  have hsm' : I.h^2*a₁≤powScale (-30) N*E.ε N := by rw [hI.1]; exact hsm
  have hExt' (back : Bool) : ∃ O : Finset (Fin N),(O.card:ℝ)≤Ce*L^ke*likelihoodScale N ∧
      ∀ i∉O,∀ t∈Icc I.a I.b,‖impulseVec I.h (I.from' back) t
          (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖≤Ce*L^ke*(I.h*a0 I.d N) := by
    obtain ⟨O,hO,hGood⟩ := hExt j hj back
    refine ⟨O,hO,?_⟩
    intro i hi t ht''
    rw [hI.1,hI.2]
    have he : I.ref E Z back = (fun u i=>E.φ u (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j)
      (Z (if back then endOf (innerLen T N) te j else startOf (innerLen T N) j) i)) := by
      funext u i
      simp only [Step.ref,Env.bar,Step.from',hia,hib]
    rw [he,Step.from',hia,hib]
    exact hGood i hi t (by rwa [←hia,←hib])
  obtain ⟨Of,hOf,hRf⟩ := hExt' false
  obtain ⟨Ob,hOb,hRb⟩ := hExt' true
  let M := fun back i=>I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i
  let Snear := fun back=>S₀.filter (fun i=>i∈S ∨ ∃ j∈S,i≠j ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
  let Bad := fun back=>(Snear back).filter (fun i=>Q<M back i)
  have hMn (back : Bool) (i : Fin N) : 0≤M back i := by
    unfold M Step.miss
    exact sum_nonneg fun j _=>intervalIntegral.integral_nonneg ht.order (fun _ _=>mul_nonneg hq (norm_nonneg _))
  have hBad (back : Bool) : ((Bad back).card:ℝ)≤Λ*likelihoodScale N := by
    apply pointwise_bad_card _ _ Q _ hQ (fun i _=>hMn back i)
    exact (hList.missplus back).trans_eq (by unfold Λ Q; ring)
  let O := Of∪Ob∪Bad false∪Bad true
  let Ddel := 2*(Ce*L^ke+Λ)
  have hO : (O.card:ℝ)≤Ddel*I.P := by
    have hc : (O.card:ℝ)≤(Of.card:ℝ)+Ob.card+(Bad false).card+(Bad true).card := by
      exact_mod_cast (card_union_le (Of∪Ob∪Bad false) (Bad true)).trans (Nat.add_le_add_right
        ((card_union_le (Of∪Ob) (Bad false)).trans (Nat.add_le_add_right (card_union_le Of Ob) _)) _)
    refine hc.trans ((add_le_add (add_le_add (add_le_add hOf hOb) (hBad false)) (hBad true)).trans ?_)
    calc
      _ = Ddel*likelihoodScale N := by unfold Ddel; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPI (by unfold Ddel; positivity)
  obtain ⟨S',hS',hS'List,hO',hNearGood⟩ := pointwise_omit_neighbors I E Z S₀ S O Λ Ddel m₁ hlΛ (by unfold Ddel; positivity)
    hPpos.le hList.sub hList.target (fun back=>(hList.prices back).1) hO
  have hS'₀ := hS'.trans hList.sub
  have hΛpow : Λ≤Cl*L^kd := future_coeff_le N h2 hCl le_rfl (by unfold kd; omega)
  have hePow : Ce*L^ke≤Ce*L^kd := future_coeff_le N h2 hCe.le le_rfl (by unfold kd; omega)
  have hDpow : Ddel≤2*(Ce+Cl)*L^(ke+ml) := by
    unfold Ddel Λ
    calc
      _ ≤ 2*(Ce*L^(ke+ml)+Cl*L^(ke+ml)) := mul_le_mul_of_nonneg_left (add_le_add
        (future_coeff_le N h2 hCe.le le_rfl (by omega))
        (future_coeff_le N h2 hCl le_rfl (by omega))) (by norm_num)
      _ = _ := by ring
  have hΛ2 : 1+2*Λ≤(1+2*Cl)*L^ml := by
    unfold Λ
    have he : 1≤L^ml := one_le_pow₀ hlog
    nlinarith
  have hListCoef : Λ+(m₁:ℝ)*(1+2*Λ)*Ddel≤G*L^kd := by
    have h := mul_le_mul hΛ2 hDpow (by unfold Ddel; positivity) (by positivity)
    calc
      _ ≤ Cl*L^kd+(m₁:ℝ)*(((1+2*Cl)*L^ml)*(2*(Ce+Cl)*L^(ke+ml))) :=
        add_le_add hΛpow (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m₁))
      _ = _ := by unfold G kd; rw [show ke+2*ml=ml+(ke+ml) by omega,pow_add]; ring
  have hFcoef : Λ+(m₁:ℝ)*(1+2*Λ)*Ddel≤C*L^m := hListCoef.trans (future_coeff_le N h2 hG hCG (by unfold m; omega))
  refine ⟨S',hS',⟨hS'List.closed,hS'List.avoid,hS'List.bounded,hS'List.speed,hS'List.missing.trans (mul_le_mul_of_nonneg_right hFcoef hPpos.le)⟩,?_⟩
  have hDispGood (back : Bool) (i : Fin N) (hi : i∈S₀) (hO : i∉O) (hDom : i∈Snear back) :
      ∀ t∈Icc I.a I.b,‖∫ u in (I.from' back)..t,(t-u) • (∑ k∈univ.erase i,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1) -
        ChaosF.E E.f u (I.ref E Z back u i).1)‖≤I.h^2*a₁ := by
    have hMiss : M back i≤Q := by
      by_contra! h
      have hh : i∈Bad back := mem_filter.mpr ⟨hDom,h⟩
      cases back
      · exact hO (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hh))))
      · exact hO (mem_union.mpr (Or.inr hh))
    have hRef : ∀ t∈Icc I.a I.b,‖impulseVec I.h (I.from' back) t
      (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖≤Ce*L^ke*(I.h*a0 I.d N) := by
      cases back
      · exact hRf i (fun h=>hO (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))))))
      · exact hRb i (fun h=>hO (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr h)))))))
    intro t ht''
    have he := pointwise_exterior_displacement hE h2 I ht' hI hhh hdd hε he' χ hχ Z hZ S₀ Λ Cs (Ce*L^ke)
      hlΛ hCs.le (by positivity) m₁ hList.source hδ' (hSec E.ζ hE.cut (E.ε N) I.d hε hdd he') back i hi hMiss hRef t ht''
    have hLc : 1≤L^kd := one_le_pow₀ hlog
    have hΛsq : Λ^2≤Cl^2*L^kd := by
      unfold Λ
      rw [mul_pow,←pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold kd; omega)) (sq_nonneg _)
    have hDcoef : 1+Ce*L^ke+2*Cs*Λ^2≤D*L^kd := by
      have he := mul_le_mul_of_nonneg_left hΛsq (by positivity : 0≤2*Cs)
      unfold D; nlinarith only [hLc,hePow,he]
    refine he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hDcoef.trans ?_) hA) (sq_nonneg _))
    unfold B
    nlinarith only [mul_nonneg hD.le (pow_nonneg hlog0 kd)]
  have hRelative (back : Bool) (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hij : i≠j) (t : ℝ) (ht' : t∈Icc I.a I.b) :
      ‖((Z t i).1-(Z t j).1)-((I.ref E Z back t i).1-(I.ref E Z back t j).1)‖≤
        (1/2)*max (E.ε N) ‖(I.ref E Z back t i).1-(I.ref E Z back t j).1‖ := by
    exact (hList.relative back i hi j hj hij t ht').trans (mul_le_mul_of_nonneg_right hrel (le_trans (norm_nonneg _) (le_max_right _ _)))
  intro back s hs z K hK i hi
  have hFactor' := fun x y hx hy=>hFactor N E hE.cut hε hτ x y hx hy K hK
  have hnear (j : Fin N) (hj : j∈(S₀.erase i).filter (fun j=>I.near E back (z i) (z j))) :
      I.fdiff E Z K back i j≤C*L^m*pointwiseNearTerm I E back z S₀ i j := by
    have hj₀ := (mem_erase.mp (mem_filter.mp hj).1).2
    have hij : i≠j := fun h=> (mem_erase.mp (mem_filter.mp hj).1).1 h.symm
    have hn := (mem_filter.mp hj).2
    have hiO : i∉O := fun ho=>Finset.disjoint_left.mp hO' hi ho
    have hjO : j∉O := hNearGood back i hi j hj₀ hij hn
    have hiD : i∈Snear back := mem_filter.mpr ⟨hS'₀ hi,Or.inl (hS' hi)⟩
    have hjD : j∈Snear back := mem_filter.mpr ⟨hj₀,Or.inr ⟨i,hS' hi,hij.symm,(pointwise_near_symm I E back _ _).mp hn⟩⟩
    have hiExt := hDispGood back i (hS'₀ hi) hiO hiD
    have hjExt := hDispGood back j hj₀ hjO hjD
    have hhalf : ∀ t∈Icc I.a I.b,∀ v∈uIcc (I.from' back) t,∀ i∈S₀,∀ j∈S₀,i≠j →
        I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
        ‖((Z v i).1-(Z v j).1)-((I.ref E Z back v i).1-(I.ref E Z back v j).1)‖≤max (E.ε N) ‖(I.ref E Z back v i).1-(I.ref E Z back v j).1‖/2 := by
      intro t ht'' v hv i hi j hj hij _
      have hfrom : I.from' back∈Icc I.a I.b := by
        cases back
        · exact ⟨le_rfl,ht.order⟩
        · exact ⟨ht.order,le_rfl⟩
      exact (hRelative back i j hi hj hij v (uIcc_subset_Icc hfrom ht'' hv)).trans_eq (by ring)
    have hsm'': I.h^2*a₁≤powScale (-30) N*I.pr E back (z i) (z j) := by
      have hpr : E.ε N≤I.pr E back (z i) (z j) := by
        unfold Step.pr
        exact le_csInf ⟨_,⟨I.a,⟨le_rfl,ht.order⟩,rfl⟩⟩ (fun _ ha=>by obtain ⟨u,hu,rfl⟩ := ha; exact le_max_left _ _)
      exact hsm'.trans (mul_le_mul_of_nonneg_left hpr (by unfold powScale; positivity))
    have hRatio := hR E hE hET N (by omega) h2 I (Or.inl hI) ht Z hZ delta S₀ hδ' hList.source back (hList.prices back).1 hhalf
      i (hS'₀ hi) j hj₀ hij hn a₁ hsm'' (fun l hl=>by
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact hiExt
        · rw [Finset.mem_singleton] at hl
          subst l
          exact hjExt)
    have hPair' := fun Δ hΔ hΔ1 hΔp=>hPair E hE hET N (by omega) h2 I hI ht Z hZ back S₀ (hList.prices back).1 i (hS'₀ hi) j hj₀ hij hn Δ hΔ hΔ1 hΔp K hK
    have hbound := pointwise_near_bound h2 hI ht' hhh hε Z back S₀ Λ (hList.prices back).1 i j (hS'₀ hi) hj₀ hij hn
      a₁ B Cr (Cp*L^mp) kd mr (by unfold a₁; positivity) hB.le hCr (by positivity [zero_lt_one.trans_le hlog]) le_rfl K hPair'
      (hRelative back i j (hS'₀ hi) hj₀ hij) hRatio
    refine hbound.trans ?_
    have hc : Cp*L^mp*Cr*(4*B+1)*L^(mr+kd+4)=Cn*L^m := by unfold Cn m; rw [show mp+mr+kd+4=mp+(mr+kd+4) by omega,pow_add]; ring
    rw [hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCN (by positivity)) (pointwise_near_term_nonneg I E ht' hhh hε h2 back z S₀ i j)
  have hBcost (j : Fin N) (hj : j∈S₀.erase i) : 0≤I.h^2*I.Bker E back I.d (z i) (z j)*(s i+s j) := by
    have hs' (l : Fin N) (hl : l∈S₀) : 0≤s l := (norm_nonneg _).trans (hs l hl I.a ⟨le_rfl,ht.order⟩)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pointwise_Bker_nonneg I ht' hhh hdd back _ _)) (add_nonneg (hs' i (hS'₀ hi)) (hs' j (mem_erase.mp hj).2))
  have hFar (j : Fin N) (hj : j∈S₀.erase i) (hfar : ¬I.near E back (z i) (z j)) :
      I.fdiff E Z K back i j≤C*L^m*(I.h^2*I.Bker E back I.d (z i) (z j)*(s i+s j)) := by
    have he := pointwise_far_cost hE I ht' hhh hdd hε he' χ hχ Z hZ S₀ delta Λ m₁ hList.source hδ'
      (pointwise_d_near I h2 hI) back i j (hS'₀ hi) (mem_erase.mp hj).2 hfar s hs K hK Cc hCc'.le hFactor'
    refine he.trans ?_
    calc
      _ = (32*Cc)*(I.h^2*I.Bker E back I.d (z i) (z j)*(s i+s j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hCF.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hlog))) (hBcost j hj)
  have hMiss' : (∑ j∈S₀ᶜ.erase i,I.fdiff E Z K back i j)≤C*L^m*M back i :=
    (pointwise_miss_cost hE I ht' hdd hε he' χ hχ Z hZ S₀ delta Λ m₁ hList.source back i (hS'₀ hi) K hK Cc hCc'.le hFactor').trans
      (mul_le_mul_of_nonneg_right (hCM.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hlog))) (hMn back i))
  have hFinal := pointwise_sum_bound S₀ i (fun j=>I.near E back (z i) (z j)) (fun j=>I.fdiff E Z K back i j)
    (fun j=>I.h^2*I.Bker E back I.d (z i) (z j)*(s i+s j)) (pointwiseNearTerm I E back z S₀ i) (M back i)
    (C*L^m) (by positivity) hBcost hMiss' hFar hnear
  unfold M z pointwiseNearTerm at hFinal
  simp_rw [mul_assoc,←mul_sum] at hFinal
  simp_rw [mul_assoc]
  exact hFinal

end ChaosF.Proofs
