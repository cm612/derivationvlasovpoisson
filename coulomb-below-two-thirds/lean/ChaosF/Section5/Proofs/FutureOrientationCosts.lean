module
public import ChaosF.Section5.Proofs.FutureEndpointTests
public import ChaosF.Section5.Proofs.FutureWeightedStep
public import ChaosF.Section5.Proofs.FutureActualGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- The cost of the exterior matrix at a target, retaining every
source in the original S₀. -/
noncomputable def futureExteriorCost {N : ℕ} (E : Env) (I : Step N) (back : Bool)
    (z : Config N) (S₀ : Finset (Fin N)) (s : Fin N→ℝ) (i : Fin N) : ℝ :=
  I.h^2*∑ l∈S₀.erase i,I.Bker E back I.d (z i) (z l)*(s i+s l)

/-- Cost bounds for one orientation, uniform under further target
omissions and with unchanged source list. -/
theorem future_orientation_costs {E : Env} {N : ℕ} {I : Step N} (hN : 2≤N)
    {T pad Cf cf A a Cl C D r : ℝ} (hE : E.Good pad Cf cf) (hET : E.T=T)
    (hI : I.Inner) (ht : I.InTime T) (hA : 1≤A) (ha : 0<a) (hCl : 0≤Cl) (hC : 0<C) (hD : 0<D)
    (hr : 0<r) (hAr : A*r≤scH N) (hτ : scTau N≤1/4) (hpad : 2*scTau N<pad)
    (hsm : max 1 Cf*(2*scH N+2*scTau N)≤1/21) (hsm₁ : Cf*scH N≤1/16)
    (hsm₂ : Cf*scH N^2≤1/16)
    (ml k m₁ K n : ℕ) (hΛh : Cl*logScale N^ml*scH N≤1)
    (hK : (K:ℝ)≤35*logScale N^2) (hn : (n:ℝ)≤(a+4)*likelihoodScale N)
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (χ : ℝ→ℝ) (Z : ℝ→Config N) (S₀ S : Finset (Fin N))
    (hList : S4.InnerLists I E χ Z (Cl*logScale N^ml) m₁ S₀ S)
    (back : Bool)
    (hExt : FutureExteriorAt E T A Cl D ml k I.b r (I.ref E Z back I.b))
    (hInt : FutureInternalAt E C K n I.b (A*r) (I.ref E Z back I.b)) :
    let z := Z (I.from' back)
    let m := (N:ℝ)*scTau N*r^2
    let C' := 6*35^4*(2*Real.exp 1*C+32*(a+4)*D*Cl^2)
    let k' := 8+max 20 (k+2*ml)
    ∃ s : Fin N→ℝ, (∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i) ∧
      ∃ O : Finset (Fin N),(O.card:ℝ)≤D*logScale N^k*likelihoodScale N+C'*logScale N^k'*likelihoodScale N ∧
        ∀ S'⊆S,Disjoint S' O →
          let Hit := FutureActualData.hit E I back z (A*r)
          (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i)≤
            (D*Cl)*logScale N^(k+ml)*(scH N*likelihoodScale N*(charge N/scd N^2+scH N)) ∧
          (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),futureExteriorCost E I back z S₀ s i)≤
            D*logScale N^k*(scH N^2*(charge N/scd N^3)*(scd N/scH N)*Real.sqrt ((N:ℝ)*m*scH N)+
              scH N*likelihoodScale N*(charge N/scd N^2)) ∧
          (∑ i∈S',∑ j∈(S'.erase i).filter (Hit i),futureInternalCost E I back z S₀ i)≤
            (C'*A^2)*logScale N^k'*(S4.aStep N*(scH N*m+r)) := by
  classical
  intro z m C' k'
  obtain ⟨s,hs,hsq⟩ := hList.square back
  obtain ⟨Oe,hOe,hRow,hExterior⟩ := hExt
  let U := 20*logScale N^2
  let J := FutureActualData.visitKernel E I (A*r) N
  let w := I.ref E Z back I.b
  let Sx := S\Oe
  have hsub : Sx⊆S := sdiff_subset
  have hs₀ : Sx⊆S₀ := hsub.trans hList.sub
  have ht' : I.InTime E.T := by rw [hET]; exact ht
  obtain ⟨hh,hτp,hd,_,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hlog : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N hN)
  have hΛ : 0≤Cl*logScale N^ml := by positivity
  have hwindow : ∀ t∈Icc (-(2*scTau N)) (2*scTau N),I.b+t∈paddedWindow E.T pad := by
    intro t ht₀
    exact ⟨by linarith [ht.start,ht.order,ht₀.1],by linarith [ht.stop,ht₀.2]⟩
  have hV := future_actual_velocity_cap hE hN I hI ht' Z S₀ _ m₁ hList.source.list hΛ hΛh
    (fun t ht₀=>hwindow t ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩) hsm back s hs hsq
  have hDat : FutureActualData E I back z pad Cf cf (A*r) (Cl*logScale N^ml) S₀ Sx :=
    ⟨hE,hN,hI,ht',mul_pos (zero_lt_one.trans_le hA) hr,hAr,hτ,hsm₁,hsm₂,hsm,hwindow,hs₀,(hList.prices back).1,
      fun i hi j hj=>(hV i (hs₀ hi) j (hs₀ hj)).1,fun i hi j hj=>(hV i (hs₀ hi) j (hs₀ hj)).2⟩
  have hbW : I.b∈paddedWindow E.T pad := by
    simpa using hwindow 0 ⟨by linarith,by linarith⟩
  have hJ := future_visit_mask_facts hE hbW (by positivity : 0≤2*scTau N) hwindow (A*r) U (scd N/scH N) U
  have hJn (i j : Fin N) : 0≤J (w i) (w j) := (hJ.2.2.1 _ _).1
  have hRowx : ∀ i∈Sx,∑ j∈Sx.erase i,J (w i) (w j)≤D*logScale N^k := by
    intro i hi
    have hhx : Sx⊆Oeᶜ := fun j hj=>mem_compl.mpr (mem_sdiff.mp hj).2
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hhx) (fun j _ _=>hJn i j)).trans (hRow i)
  have hwEq : I.ref E Z back I.b = (fun i=>I.path E back I.b (z i)) := rfl
  rw [hwEq] at hInt
  obtain ⟨Oi,hOi,hInternal⟩ := hDat.internal_step a C D Cl k ml ha hC hD hCl hK hn hCover hRowx
    (by unfold FutureInternalAt at hInt; simpa only [mul_assoc,z,Step.ref,Env.bar,Step.path] using hInt)
  let O := Oe∪Oi
  refine ⟨s,hs,O,?_,?_⟩
  · have hc : (O.card:ℝ)≤(Oe.card:ℝ)+Oi.card := by exact_mod_cast card_union_le Oe Oi
    exact hc.trans (add_le_add hOe hOi)
  intro S' hsubS hO Hit
  have hOe' : Disjoint S' Oe := hO.mono_right subset_union_left
  have hOi' : Disjoint S' Oi := hO.mono_right subset_union_right
  have hx : S'⊆Sx := fun i hi=>mem_sdiff.mpr ⟨hsubS hi,fun ho=>disjoint_left.mp hOe' hi ho⟩
  have hsub₀ : S'⊆S₀ := hx.trans hs₀
  have hhit (i : Fin N) (hi : i∈S') (j : Fin N) (hj : j∈S'.erase i) (h : Hit i j) :
      J (w i) (w j)=1 := hDat.hit_mask i j (hx hi) (hx (mem_erase.mp hj).2) h
  let M := fun i=>I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i
  have hMn : ∀ i,0≤M i := future_miss_nonneg I ht' Z _ back S₀
  have hRow' (i : Fin N) (hi : i∈S') :
      (∑ j∈S'.erase i,J (w i) (w j))≤D*logScale N^k :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hx) (fun j _ _=>hJn i j)).trans (hRowx i (hx hi))
  have hmSum : (∑ i∈S',M i)≤Cl*logScale N^ml*(scH N*likelihoodScale N*(charge N/scd N^2+scH N)) := by
    have hinc : S'⊆S₀.filter (fun i=>i∈S ∨ ∃ j∈S,i≠j ∧ I.near E back (z i) (z j)) :=
      fun i hi=>mem_filter.mpr ⟨hsub₀ hi,Or.inl (hsubS hi)⟩
    exact (sum_le_sum_of_subset_of_nonneg hinc (fun i _ _=>hMn i)).trans (by rw [←hI.1,←hI.2]; exact hList.missplus back)
  refine ⟨?_,?_,?_⟩
  · have he := future_visit_miss S' Hit (fun i j=>J (w i) (w j)) M (D*logScale N^k)
      (fun i _=>hMn i) hJn hhit hRow'
    refine he.trans ((mul_le_mul_of_nonneg_left hmSum (by positivity)).trans_eq ?_)
    rw [pow_add]; ring
  · have hBn := (future_actual_row_matrix_facts I ht' (by rw [hI.1]; exact hh) (by rw [hI.2]; exact hd) back).1
    have hsN := future_square_nonneg I ht' Z back S₀ s hs
    have hCost (i : Fin N) (hi : i∈S') : 0≤futureExteriorCost E I back z S₀ s i := by
      unfold futureExteriorCost
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun l hl=>mul_nonneg (hBn _ _) (add_nonneg (hsN i (hsub₀ hi)) (hsN l (mem_erase.mp hl).2)))
    have he := future_visit_matrix S' Hit (fun i j=>J (w i) (w j)) (futureExteriorCost E I back z S₀ s) hCost hJn hhit
    refine he.trans ?_
    have he' := hExterior I hI ht rfl Z back rfl _ m₁ S₀ S' hList.source hsub₀ hOe' s hsq
    unfold futureExteriorCost
    calc
      _ = scH N^2*(∑ i∈S',∑ j∈S'.erase i,J (w i) (w j)*
        (∑ l∈S₀.erase i,I.Bker E back I.d (z i) (z l)*(s i+s l))) := by
        simp_rw [hI.1,mul_sum]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro l hl
        ring
      _ ≤ _ := he' 
  · have he := hInternal S' hx hOi'
    rw [←future_internal_cost_sum] at he
    refine he.trans ((mul_le_mul_of_nonneg_left (future_enlarged_internal_scale N hN A r hA hr.le) (by positivity)).trans_eq ?_)
    unfold m
    ring
end ChaosF.Proofs
