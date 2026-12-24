module
public import RepulsiveChaos.Step.Rest.ReferenceContactCount
public import RepulsiveChaos.Step.Rest.PreGeometryRemoval

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- GT8: discard whole components whose reference paths approach a previously
omitted label. The cost involves the two launch-speed sums of the omitted
labels, as in the paper; no iterative deletion is necessary. -/
theorem reference_contact_deletion_endpoint (δ T pad Cd cd Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hCd : 0<Cd) (hgeom : 0<Cgeom)
    (tuning : StepTuning) (htuning : tuning.Valid) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      ∀ s : PhysicalStep N, s.Valid T pad Cd cd → s.δ=δ → s.tuning=tuning →
      ∀ S R : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
        (∀ j, j∉S → j∈R) →
        ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
          (∀ back : Bool,∀ i∈S',∀ j, j≠i →
            (∃ t∈Icc s.a s.b,pairDist (refStep s back t) i j<stepSide s.tuning N/2) →
            sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) ∧
          ((S.card-S'.card:ℕ):ℝ)≤C*logScale N^5*((R.card:ℝ)+
            ∑ j∈R,(‖(physical s s.a j).2‖+‖(physical s s.b j).2‖)) := by
  let E := 4*(Cgeom+Cd+2)/tuning.c₀+1
  let C := Cgeom^2*E^3*(2+2*Cd/tuning.c₀+1/tuning.c₀)
  have hc := htuning.1
  have hE : 0<E := by unfold E;positivity
  have hC : 0<C := by unfold C; positivity
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (logPow_rpow_small (4*Cgeom/tuning.c₀) (1/6+δ/2) 1 Kgeom (by linarith) (by norm_num))
  refine ⟨C,hC,N₀,?_⟩
  intro N hN s hs hδs htune S R hS hRS
  have hN2 := hs.1
  let d := stepSide s.tuning N
  let L := logScale N
  let D := spacingD N
  have hL : 1≤L := step_logScale_one_le hN2
  have hD : 0<D := spacingD_pos (by omega)
  have hd : 0<d := by unfold d stepSide;rw [htune];exact mul_pos hc hD
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let bad : Bool → Finset (Fin N) := fun back => S.filter (fun i => ∃ j∈R, ∃ t∈Icc s.a s.b,pairDist (refStep s back t) i j<d/2)
  let Q := bad false∪bad true
  have hbad (back : Bool) : ((bad back).card:ℝ)≤
      Cgeom*E^3*L^4*((R.card:ℝ)+1/tuning.c₀*((∑ j∈R,‖(physical s (stepLaunch s back) j).2‖)+Cd*(R.card:ℝ))) := by
    have h := reference_contact_count T pad Cd cd s hs S R Cgeom Kgeom hgeom hS back
    dsimp only at h
    unfold E L bad d
    rw [htune] at h ⊢
    exact h
  have hQ : (Q.card:ℝ)≤(Cgeom*E^3*L^4)*(2+2*Cd/tuning.c₀+1/tuning.c₀)*((R.card:ℝ)+
      ∑ j∈R,(‖(physical s s.a j).2‖+‖(physical s s.b j).2‖)) := by
    have hq : (Q.card:ℝ)≤(bad false).card+(bad true).card := by exact_mod_cast Finset.card_union_le _ _
    have h0 := hbad false
    have h1 := hbad true
    simp only [stepLaunch,Bool.false_eq_true,if_false,if_true] at h0 h1
    have hv0 : 0≤∑ j∈R,‖(physical s s.a j).2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hv1 : 0≤∑ j∈R,‖(physical s s.b j).2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Finset.sum_add_distrib]
    refine hq.trans ((add_le_add h0 h1).trans ?_)
    let A := Cgeom*E^3*L^4
    let k := (R.card:ℝ)
    let v := (∑ j∈R,‖(physical s s.a j).2‖)+(∑ j∈R,‖(physical s s.b j).2‖)
    let c := 1/tuning.c₀
    have hA : 0≤A := by unfold A;positivity
    have hk : 0≤k := by unfold k;positivity
    have hv : 0≤v := add_nonneg hv0 hv1
    have hc : 0≤c := by unfold c;positivity
    have hmain : (2+2*Cd*c)*k+c*v≤(2+2*Cd*c+c)*(k+v) := by
      nlinarith [mul_nonneg hc hk,mul_nonneg (show 0≤2+2*Cd*c by positivity) hv]
    calc
      _ = A*((2+2*Cd*c)*k+c*v) := by unfold A c k v;ring
      _ ≤ A*((2+2*Cd*c+c)*(k+v)) := mul_le_mul_of_nonneg_left hmain hA
      _ = _ := by unfold A c k v;ring
  obtain ⟨S',hsub,hdis,hwhole,hcount⟩ := remove_components_pregeometry s S Q Cgeom Kgeom hS (by positivity)
  refine ⟨S',hsub,hwhole,?_,?_⟩
  · intro back i hi j hne ⟨t,ht,hclose⟩
    by_cases hj : j∈S
    · by_contra hcomp
      have hsep := separation_of_not_same (physical s) s.a s.b d hd i j hcomp t ht
      have hsmall : Cgeom*L^Kgeom*scatterS δ N≤tuning.c₀/4 := by
        have h := hN₀ N hN
        have hscatter : scatterS δ N=(N:ℝ)^(-(1/6+δ/2)) := by
          unfold scatterS charge coreRadius
          rw [← Real.rpow_neg_one,← Real.rpow_sub hNp,Real.sqrt_eq_rpow,← Real.rpow_mul hNp.le]
          congr 1;ring
        rw [hscatter]
        have hh := mul_le_mul_of_nonneg_right h hc.le
        have he : 4*Cgeom/tuning.c₀*L^Kgeom*(N:ℝ)^(-(1/6+δ/2))*tuning.c₀ =
            4*Cgeom*L^Kgeom*(N:ℝ)^(-(1/6+δ/2)) := by field_simp [hc.ne']
        rw [he] at hh;linarith
      have herror (k : Fin N) (hk : k∈S) : ‖(physical s t k).1-(refStep s back t k).1‖≤d/4 := by
        have h := hS.2.2.2.2 back k hk t ht
        rw [hδs] at h
        refine h.trans ?_
        unfold d stepSide
        rw [htune]
        nlinarith [mul_le_mul_of_nonneg_right hsmall hD.le]
      have he : (physical s t i).1-(physical s t j).1 =
          ((physical s t i).1-(refStep s back t i).1)+
          ((refStep s back t i).1-(refStep s back t j).1)+((refStep s back t j).1-(physical s t j).1) := by abel
      rw [he] at hsep
      have hh : ‖((physical s t i).1-(refStep s back t i).1)+
          ((refStep s back t i).1-(refStep s back t j).1)+((refStep s back t j).1-(physical s t j).1)‖≤
          ‖(physical s t i).1-(refStep s back t i).1‖+‖(refStep s back t i).1-(refStep s back t j).1‖+
          ‖(refStep s back t j).1-(physical s t j).1‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      rw [norm_sub_rev ((refStep s back t j).1)] at hh
      change ‖(refStep s back t i).1-(refStep s back t j).1‖<d/2 at hclose
      linarith [herror i (hsub hi),herror j hj,hh]
    · have hiBad : i∈bad back := Finset.mem_filter.mpr ⟨hsub hi,j,hRS j hj,t,ht,hclose⟩
      have hiQ : i∈Q := by
        cases back
        · exact Finset.mem_union_left _ hiBad
        · exact Finset.mem_union_right _ hiBad
      exact (Finset.disjoint_left.mp hdis hi hiQ).elim
  · refine hcount.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq ?_)
    unfold C L
    ring

end RepulsiveChaos.StepRest
