module
public import RepulsiveChaos.Step.Rest.ReferenceContactCover
public import RepulsiveChaos.Step.Rest.Packing

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- At the launch time the retained centres pack around any spatial point.
This does not require reference separation or inverse-cube row bounds. -/
theorem launch_ball_packing {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (C : ℝ)
    (hC : 0≤C) (d : ℝ) (hd : 0<d) (hdEq : d=stepSide s.tuning N)
    (l : ℝ) (hl : l∈Icc s.a s.b) (z : Pos) (R : ℝ) (hR : 0≤R)
    (hsize : ∀ i∈S,(componentSize (physical s) s.a s.b d i:ℝ)≤C) :
    ((S.filter (fun i => ‖(physical s l i).1-z‖≤R)).card:ℝ)≤C*((R+d/4)/(d/4))^3 := by
  let M := S.filter (fun i => ‖(physical s l i).1-z‖≤R)
  apply ball_packing_multiplicity M (fun i => (physical s l i).1) z R (d/4) C hR (by positivity) hC
    (fun i hi => (Finset.mem_filter.mp hi).2)
  intro i hi
  have hiS := (Finset.mem_filter.mp hi).1
  have hsub : M.filter (fun j => ‖(physical s l j).1-(physical s l i).1‖<2*(d/4))⊆
      componentLabels (physical s) s.a s.b d i := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra hne
    have hh := separation_of_not_same (physical s) s.a s.b d hd i j hne l hl
    rw [norm_sub_rev] at hh
    linarith [(Finset.mem_filter.mp hj).2]
  have hcard : ((M.filter (fun j => ‖(physical s l j).1-(physical s l i).1‖<2*(d/4))).card:ℝ)≤
      (componentSize (physical s) s.a s.b d i:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Nat.le_add_right _ _)
  exact hcard.trans (hsize i hiS)

/-- Number of retained labels with a reference contact with an omitted label.
The bound involves total endpoint speed of omitted labels, not absolute
velocity suprema or the integral over the physical omitted paths. -/
theorem reference_contact_count {N : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (S R : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hC : 0<C) (hS : SmallStepPreGeometry s S C K) (back : Bool) :
    let d := stepSide s.tuning N
    let D := spacingD N
    let L := logScale N
    let l := stepLaunch s back
    let E := 4*(C+Cd+2)/s.tuning.c₀+1
    ((S.filter (fun i => ∃ j∈R, ∃ t∈Icc s.a s.b,
      pairDist (refStep s back t) i j<d/2)).card:ℝ)≤
      (C*E^3*L^4)*((R.card:ℝ)+(1/s.tuning.c₀)*
        ((∑ j∈R,‖(physical s l j).2‖)+Cd*(R.card:ℝ))) := by
  intro d D L l E
  have hN := hs.1
  have htun := hs.2.2.2.2.2.1
  have hf := hs.2.2.2.2.2.2.1
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  have hl := launch_mem_step T pad Cd cd s hs back
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hd : 0<d := mul_pos htun.1 hD
  have hdD : d≤D := by unfold d stepSide; exact mul_le_of_le_one_left hD.le htun.2.1
  have hL : 1≤L := step_logScale_one_le hN
  have hL0 : 0<L := by linarith
  have hlen : s.b-s.a≤D := by
    refine hs.2.2.2.2.2.2.2.2.2.2.2.trans ?_
    unfold stepLength
    exact (mul_le_of_le_one_left hd.le htun.2.2.2.1).trans hdD
  let rad := D*(C+Cd+2)*L
  have hrad : 0≤rad := by unfold rad; have := hf.C_pos; positivity
  choose centers hcover hcount using fun j : Fin N => reference_path_ball_cover T pad Cd cd s hs back j d hd
  let U := R.biUnion centers
  have hU : (U.card:ℝ)≤(R.card:ℝ)+(1/s.tuning.c₀)*((∑ j∈R,‖(physical s l j).2‖)+Cd*(R.card:ℝ)) := by
    have hlenD : (s.b-s.a)/d≤1/s.tuning.c₀ := by
      apply (div_le_iff₀ hd).mpr
      unfold d stepSide
      have hEq : 1/s.tuning.c₀*(s.tuning.c₀*spacingD N)=D := by field_simp [htun.1.ne'];rfl
      rw [hEq];exact hlen
    calc
      _ ≤ ∑ j∈R,((centers j).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j∈R,(1+(s.b-s.a)*(‖(physical s l j).2‖+Cd*(s.b-s.a))/d) := Finset.sum_le_sum fun j _ => hcount j
      _ ≤ ∑ j∈R,(1+(1/s.tuning.c₀)*(‖(physical s l j).2‖+Cd)) := by
        apply Finset.sum_le_sum;intro j _
        have hV : 0≤‖(physical s l j).2‖+Cd*(s.b-s.a) := by have := hf.C_pos;positivity
        have hV' : ‖(physical s l j).2‖+Cd*(s.b-s.a)≤‖(physical s l j).2‖+Cd := by
          nlinarith [mul_le_mul_of_nonneg_left (hlen.trans hD1) hf.C_pos.le]
        rw [mul_div_assoc,show (s.b-s.a)*((‖(physical s l j).2‖+Cd*(s.b-s.a))/d) =
          (s.b-s.a)/d*(‖(physical s l j).2‖+Cd*(s.b-s.a)) by ring]
        exact add_le_add_right (mul_le_mul hlenD hV' hV (by have := htun.1;positivity)) _
      _ = _ := by simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul];rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul];ring
  let hits := S.filter (fun i => ∃ j∈R, ∃ t∈Icc s.a s.b,pairDist (refStep s back t) i j<d/2)
  let near := fun x : Pos => S.filter (fun i => ‖(physical s l i).1-x‖≤rad)
  have hsub : hits⊆U.biUnion near := by
    intro i hi
    obtain ⟨j,hj,t,htt,hij⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨x,hx,hxt⟩ := hcover j t htt
    have hcenter : x∈U := Finset.mem_biUnion.mpr ⟨j,hj,hx⟩
    have hiS := (Finset.mem_filter.mp hi).1
    have hVi : ‖(physical s l i).2‖≤C*L := hS.2.2.2.1 i hiS l hl
    have hvbound (v : ℝ) (hv : v∈Icc s.a s.b) : ‖(refStep s back v i).2‖≤(C+Cd)*L := by
      have h := reference_speed_cap T pad Cd cd s hs back i v hv
      nlinarith [mul_le_mul_of_nonneg_left (hlen.trans hD1) hf.C_pos.le,mul_le_mul_of_nonneg_left hL hf.C_pos.le]
    have hder (v : ℝ) (hv : v∈Icc s.a s.b) :
        HasDerivAt (fun t => (refStep s back t i).1) (refStep s back v i).2 v :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (refStep_deriv T pad Cd cd s hs back v hv i)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun t => (refStep s back t i).1) (C:=(C+Cd)*L)
      (fun v hv => (hder v hv).differentiableAt)
      (fun v hv => by rw [(hder v hv).deriv];exact hvbound v hv)
      (convex_Icc s.a s.b) hl htt
    rw [Real.norm_eq_abs,refStep_self T pad Cd cd s hs back i] at hmv
    have hdist : ‖(physical s l i).1-(refStep s back t i).1‖≤D*(C+Cd)*L := by
      rw [norm_sub_rev]
      have habs : |t-l|≤s.b-s.a := abs_le.mpr ⟨by linarith [hl.2,htt.1],by linarith [hl.1,htt.2]⟩
      exact hmv.trans ((mul_le_mul_of_nonneg_left (habs.trans hlen) (by have := hf.C_pos;positivity)).trans_eq (by ring))
    have he : (physical s l i).1-x =
        ((physical s l i).1-(refStep s back t i).1)+
        ((refStep s back t i).1-(refStep s back t j).1)+((refStep s back t j).1-x) := by abel
    refine Finset.mem_biUnion.mpr ⟨x,hcenter,Finset.mem_filter.mpr ⟨hiS,?_⟩⟩
    rw [he]
    have hh : ‖((physical s l i).1-(refStep s back t i).1)+
        ((refStep s back t i).1-(refStep s back t j).1)+((refStep s back t j).1-x)‖ ≤
        ‖(physical s l i).1-(refStep s back t i).1‖+‖(refStep s back t i).1-(refStep s back t j).1‖+
        ‖(refStep s back t j).1-x‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    change ‖(refStep s back t i).1-(refStep s back t j).1‖<d/2 at hij
    unfold rad
    nlinarith [hdist,hxt,hij,hh,mul_le_mul_of_nonneg_left hL hD.le]
  have hnear (x : Pos) : ((near x).card:ℝ)≤C*E^3*L^4 := by
    have hh := launch_ball_packing s S (C*L) (by positivity) d hd rfl l hl x rad hrad hS.2.2.1
    have hratio : (rad+d/4)/(d/4)≤E*L := by
      apply (div_le_iff₀ (by positivity : 0<d/4)).mpr
      unfold rad E d stepSide
      have hEq : (4*(C+Cd+2)/s.tuning.c₀+1)*L*(s.tuning.c₀*D/4) =
          D*(C+Cd+2)*L+s.tuning.c₀*D*L/4 := by field_simp [htun.1.ne']
      change D*(C+Cd+2)*L+s.tuning.c₀*D/4≤(4*(C+Cd+2)/s.tuning.c₀+1)*L*(s.tuning.c₀*D/4)
      rw [hEq]
      nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg htun.1.le hD.le)]
    exact hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 3) (by positivity)).trans_eq (by ring))
  calc
    _ ≤ ((U.biUnion near).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x∈U,((near x).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ x∈U,C*E^3*L^4 := Finset.sum_le_sum fun x _ => hnear x
    _ = (C*E^3*L^4)*(U.card:ℝ) := by simp [nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by unfold E;have := htun.1;have := hf.C_pos;positivity)

end RepulsiveChaos.StepRest
