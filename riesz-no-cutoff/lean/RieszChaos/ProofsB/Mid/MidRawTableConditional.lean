module
public import RieszChaos.ProofsB.Mid.MidQuadProjectionShapes
public import RieszChaos.ProofsB.Mid.MidQuadIntegralOrder
public import RieszChaos.ProofsB.Mid.MidTripleConditionalL2
public import RieszChaos.ProofsB.Mid.MidPairConditionalL2
public import RieszChaos.ProofsB.Mid.MidUniformIntegralL2
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- Exact bookkeeping that converts uniform conditional physical N7
columns into the finite four-mark raw projection table. -/
theorem mid_raw_table_of_conditional {X : Type} [MeasurableSpace X] [Inhabited X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (V : X→X→X→X→ℝ)
    (hV : MidRegular (fun z : Fin 4→X=>V (z 0) (z 1) (z 2) (z 3)))
    (R₀ Ri Rj Rk Rij Rik Rjk Rijk : ℝ) (hRijk : 0≤Rijk)
    (h0 : (∫ q : X×X×X×X,V q.1 q.2.2.1 q.2.1 q.2.2.2 ^2 ∂(μ.prod (μ.prod (μ.prod μ))))≤R₀^2)
    (hi : ∀ k,∫ q : X×X,(∫ i,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Ri^2)
    (hj : ∀ i k,∫ m,(∫ j,V i j k m ∂μ)^2 ∂μ≤Rj^2)
    (hk : ∀ i,∫ q : X×X,(∫ k,V i q.1 k q.2 ∂μ)^2 ∂(μ.prod μ)≤Rk^2)
    (hij : ∀ k,∫ m,(∫ i,∫ j,V i j k m ∂μ ∂μ)^2 ∂μ≤Rij^2)
    (hik : ∀ j,∫ m,(∫ i,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rik^2)
    (hjk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rjk^2)
    (hijk : ∀ i,∫ m,(∫ j,∫ k,V i j k m ∂μ ∂μ)^2 ∂μ≤Rijk^2) :
    ∀ S∈({0,1,2}:Finset (Fin 4)).powerset,
    (∫ z,midRaw μ S (fun z : Fin 4→X=>V (z 0) (z 1) (z 2) (z 3)) [0,1,2] z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤
      (if S=∅ then R₀ else if S={0} then Ri else if S={1} then Rj else if S={2} then Rk else if S={0,1} then Rij else if S={0,2} then Rik else if S={1,2} then Rjk else Rijk)^2 := by
  classical
  let K (z : Fin 4→X) := V (z 0) (z 1) (z 2) (z 3)
  let P (S : Finset (Fin 4)) := midRaw μ S K [0,1,2]
  have hreg (S : Finset (Fin 4)) : MidRegular (P S) := midRaw_regular μ S hV _
  have hsh (z : Fin 4→X) := mid_quad_projection_shapes (μ:=μ) V z
  have hshape0 (z : Fin 4→X) : P ∅ z=K z := (hsh z).1
  have hshapeI (z : Fin 4→X) : P {0} z=∫ i,V i (z 1) (z 2) (z 3) ∂μ := (hsh z).2.1
  have hshapeJ (z : Fin 4→X) : P {1} z=∫ j,V (z 0) j (z 2) (z 3) ∂μ := (hsh z).2.2.1
  have hshapeK (z : Fin 4→X) : P {2} z=∫ k,V (z 0) (z 1) k (z 3) ∂μ := (hsh z).2.2.2.1
  have hshapeIJ (z : Fin 4→X) : P {0,1} z=∫ i,∫ j,V i j (z 2) (z 3) ∂μ ∂μ := (hsh z).2.2.2.2.1
  have hshapeIK (z : Fin 4→X) : P {0,2} z=∫ i,∫ k,V i (z 1) k (z 3) ∂μ ∂μ := (hsh z).2.2.2.2.2.1
  have hshapeJK (z : Fin 4→X) : P {1,2} z=∫ j,∫ k,V (z 0) j k (z 3) ∂μ ∂μ := (hsh z).2.2.2.2.2.2.1
  have hshapeIJK (z : Fin 4→X) : P {0,1,2} z=∫ i,∫ j,∫ k,V i j k (z 3) ∂μ ∂μ ∂μ := (hsh z).2.2.2.2.2.2.2
  have H0 : (∫ z,P ∅ z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤R₀^2 := by
    let G (q : X×X×X×X) := V q.1 q.2.2.1 q.2.1 q.2.2.2 ^2
    have hm : Measurable (fun q : X×X×X×X=>(![q.1,q.2.2.1,q.2.1,q.2.2.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := (hV.1.comp hm).pow_const 2
    have hp : Function.Injective (![0,2,1,3] : Fin 4→Fin 4) := by decide
    have H := mid_quad_integral_order (μ:=μ) (![0,2,1,3]) hp G hG
    simp_rw [hshape0]
    exact H.trans_le h0
  have HI : (∫ z,P {0} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Ri^2 := by
    let G (q : X×X×X) := P {0} ![default,q.2.1,q.1,q.2.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {0}
    have hm : Measurable (fun q : X×X×X=>(![default,q.2.1,q.1,q.2.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![2,1,3] : Fin 3→Fin 4) := by decide
    have hGshape (q : X×X×X) : G q=(∫ i,V i q.2.1 q.1 q.2.2 ∂μ) := hshapeI _
    have hGr (x : X) : ∫ q : X×X,G (x,q.1,q.2)^2 ∂(μ.prod μ)≤Ri^2 := by
      simp_rw [hGshape]
      exact hi x
    have H := mid_triple_conditional_l2 (μ:=μ) ![2,1,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {0} z=G (z ((![2,1,3] : Fin 3→Fin 4) 0),z ((![2,1,3] : Fin 3→Fin 4) 1),z ((![2,1,3] : Fin 3→Fin 4) 2)) := by
      rw [hshapeI,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HK : (∫ z,P {2} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rk^2 := by
    let G (q : X×X×X) := P {2} ![q.1,q.2.1,default,q.2.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {2}
    have hm : Measurable (fun q : X×X×X=>(![q.1,q.2.1,default,q.2.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![0,1,3] : Fin 3→Fin 4) := by decide
    have hGshape (q : X×X×X) : G q=(∫ k,V q.1 q.2.1 k q.2.2 ∂μ) := hshapeK _
    have hGr (x : X) : ∫ q : X×X,G (x,q.1,q.2)^2 ∂(μ.prod μ)≤Rk^2 := by
      simp_rw [hGshape]
      exact hk x
    have H := mid_triple_conditional_l2 (μ:=μ) ![0,1,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {2} z=G (z ((![0,1,3] : Fin 3→Fin 4) 0),z ((![0,1,3] : Fin 3→Fin 4) 1),z ((![0,1,3] : Fin 3→Fin 4) 2)) := by
      rw [hshapeK,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HJ : (∫ z,P {1} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rj^2 := by
    let G (q : X×X×X) := P {1} ![q.1,default,q.2.1,q.2.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {1}
    have hm : Measurable (fun q : X×X×X=>(![q.1,default,q.2.1,q.2.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![0,2,3] : Fin 3→Fin 4) := by decide
    have hGshape (q : X×X×X) : G q=(∫ j,V q.1 j q.2.1 q.2.2 ∂μ) := hshapeJ _
    have hGr (x : X) : ∫ q : X×X,G (x,q.1,q.2)^2 ∂(μ.prod μ)≤Rj^2 := by
      have hGx : Measurable (fun q : X×X=>G (x,q.1,q.2)) := hG.comp (measurable_const.prodMk measurable_id)
      have hI : Integrable (fun q : X×X=>G (x,q.1,q.2)^2) (μ.prod μ) := (integrable_const (B^2)).mono' (hGx.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb _) 2)
      rw [integral_prod _ hI]
      exact (integral_mono hI.integral_prod_left (integrable_const _) (fun k=>by simp_rw [hGshape]; exact hj x k)).trans_eq (by simp)
    have H := mid_triple_conditional_l2 (μ:=μ) ![0,2,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {1} z=G (z ((![0,2,3] : Fin 3→Fin 4) 0),z ((![0,2,3] : Fin 3→Fin 4) 1),z ((![0,2,3] : Fin 3→Fin 4) 2)) := by
      rw [hshapeJ,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HIJ : (∫ z,P {0,1} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rij^2 := by
    let G (q : X×X) := P {0,1} ![default,default,q.1,q.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {0,1}
    have hm : Measurable (fun q : X×X=>(![default,default,q.1,q.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![2,3] : Fin 2→Fin 4) := by decide
    have hGshape (q : X×X) : G q=(∫ i,∫ j,V i j q.1 q.2 ∂μ ∂μ) := hshapeIJ _
    have hGr (x : X) : ∫ y,G (x,y)^2 ∂μ≤Rij^2 := by
      simp_rw [hGshape]
      exact hij x
    have H := mid_pair_conditional_l2 (μ:=μ) ![2,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {0,1} z=G (z ((![2,3] : Fin 2→Fin 4) 0),z ((![2,3] : Fin 2→Fin 4) 1)) := by
      rw [hshapeIJ,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HIK : (∫ z,P {0,2} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rik^2 := by
    let G (q : X×X) := P {0,2} ![default,q.1,default,q.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {0,2}
    have hm : Measurable (fun q : X×X=>(![default,q.1,default,q.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![1,3] : Fin 2→Fin 4) := by decide
    have hGshape (q : X×X) : G q=(∫ i,∫ k,V i q.1 k q.2 ∂μ ∂μ) := hshapeIK _
    have hGr (x : X) : ∫ y,G (x,y)^2 ∂μ≤Rik^2 := by
      simp_rw [hGshape]
      exact hik x
    have H := mid_pair_conditional_l2 (μ:=μ) ![1,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {0,2} z=G (z ((![1,3] : Fin 2→Fin 4) 0),z ((![1,3] : Fin 2→Fin 4) 1)) := by
      rw [hshapeIK,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HJK : (∫ z,P {1,2} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rjk^2 := by
    let G (q : X×X) := P {1,2} ![q.1,default,default,q.2]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {1,2}
    have hm : Measurable (fun q : X×X=>(![q.1,default,default,q.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGb (q : X×X) : |G q|≤B := hPb _
    have hp : Function.Injective (![0,3] : Fin 2→Fin 4) := by decide
    have hGshape (q : X×X) : G q=(∫ j,∫ k,V q.1 j k q.2 ∂μ ∂μ) := hshapeJK _
    have hGr (x : X) : ∫ y,G (x,y)^2 ∂μ≤Rjk^2 := by
      simp_rw [hGshape]
      exact hjk x
    have H := mid_pair_conditional_l2 (μ:=μ) ![0,3] hp G hG hB hGb hGr
    have he (z : Fin 4→X) : P {1,2} z=G (z ((![0,3] : Fin 2→Fin 4) 0),z ((![0,3] : Fin 2→Fin 4) 1)) := by
      rw [hshapeJK,hGshape]
      rfl
    simp_rw [he]
    exact H
  have HIJK : (∫ z,P {0,1,2} z^2 ∂(Measure.pi fun _ : Fin 4=>μ))≤Rijk^2 := by
    let G (m : X) := P {0,1,2} ![default,default,default,m]
    obtain ⟨hPm,B,hB,hPb⟩ := hreg {0,1,2}
    have hm : Measurable (fun m : X=>(![default,default,default,m] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hG : Measurable G := hPm.comp hm
    have hGshape (m : X) : G m=∫ i,∫ j,∫ k,V i j k m ∂μ ∂μ ∂μ := hshapeIJK _
    let T (i m : X) := P {1,2} ![i,default,default,m]
    obtain ⟨hTm,B',hB',hTb⟩ := hreg {1,2}
    have hmap : Measurable (fun q : X×X=>(![q.1,default,default,q.2] : Fin 4→X)) := by
      apply measurable_pi_iff.mpr
      intro a; fin_cases a <;> simp <;> fun_prop
    have hTm' : Measurable (Function.uncurry T) := hTm.comp hmap
    have hTshape (i m : X) : T i m=∫ j,∫ k,V i j k m ∂μ ∂μ := hshapeJK _
    have hTrow (i : X) : ∫ m,T i m^2 ∂μ≤Rijk^2 := by simp_rw [hTshape]; exact hijk i
    have H := mid_uniform_integral_l2 (μ:=μ) (ν:=μ) T hTm' hB' hRijk (fun i m=>hTb _) hTrow
    have he (z : Fin 4→X) : P {0,1,2} z=G (z 3) := by rw [hshapeIJK,hGshape]
    simp_rw [he]
    have hmp := measurePreserving_eval (fun _ : Fin 4=>μ) 3
    have heval : (∫ z : Fin 4→X,G (z 3)^2 ∂(Measure.pi fun _ : Fin 4=>μ))=∫ m,G m^2 ∂μ := by
      calc
        _ = ∫ m,G m^2 ∂(Measure.map (fun z : Fin 4→X=>z 3) (Measure.pi fun _ : Fin 4=>μ)) := (integral_map (measurable_pi_apply (3:Fin 4)).aemeasurable (hG.pow_const 2).aestronglyMeasurable).symm
        _ = _ := by rw [hmp.map_eq]
    rw [heval]
    have he' (m : X) : G m=∫ i,T i m ∂μ := by rw [hGshape]; simp_rw [hTshape]
    simp_rw [he']
    exact H
  intro S hS
  have hS' : S∈({∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} : Finset (Finset (Fin 4))) := by
    rw [show ({0,1,2}:Finset (Fin 4)).powerset={∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} by decide] at hS
    exact hS
  simp only [Finset.mem_insert,Finset.mem_singleton] at hS'
  rcases hS' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [if_pos (by rfl : (∅:Finset (Fin 4))=∅)]
    exact H0
  · rw [if_neg (by decide : ({0}:Finset (Fin 4))≠∅), if_pos (by rfl : ({0}:Finset (Fin 4))={0})]
    exact HI
  · rw [if_neg (by decide : ({1}:Finset (Fin 4))≠∅), if_neg (by decide : ({1}:Finset (Fin 4))≠{0}), if_pos (by rfl : ({1}:Finset (Fin 4))={1})]
    exact HJ
  · rw [if_neg (by decide : ({2}:Finset (Fin 4))≠∅), if_neg (by decide : ({2}:Finset (Fin 4))≠{0}), if_neg (by decide : ({2}:Finset (Fin 4))≠{1}), if_pos (by rfl : ({2}:Finset (Fin 4))={2})]
    exact HK
  · rw [if_neg (by decide : ({0,1}:Finset (Fin 4))≠∅), if_neg (by decide : ({0,1}:Finset (Fin 4))≠{0}), if_neg (by decide : ({0,1}:Finset (Fin 4))≠{1}), if_neg (by decide : ({0,1}:Finset (Fin 4))≠{2}), if_pos (by rfl : ({0,1}:Finset (Fin 4))={0,1})]
    exact HIJ
  · rw [if_neg (by decide : ({0,2}:Finset (Fin 4))≠∅), if_neg (by decide : ({0,2}:Finset (Fin 4))≠{0}), if_neg (by decide : ({0,2}:Finset (Fin 4))≠{1}), if_neg (by decide : ({0,2}:Finset (Fin 4))≠{2}), if_neg (by decide : ({0,2}:Finset (Fin 4))≠{0,1}), if_pos (by rfl : ({0,2}:Finset (Fin 4))={0,2})]
    exact HIK
  · rw [if_neg (by decide : ({1,2}:Finset (Fin 4))≠∅), if_neg (by decide : ({1,2}:Finset (Fin 4))≠{0}), if_neg (by decide : ({1,2}:Finset (Fin 4))≠{1}), if_neg (by decide : ({1,2}:Finset (Fin 4))≠{2}), if_neg (by decide : ({1,2}:Finset (Fin 4))≠{0,1}), if_neg (by decide : ({1,2}:Finset (Fin 4))≠{0,2}), if_pos (by rfl : ({1,2}:Finset (Fin 4))={1,2})]
    exact HJK
  · rw [if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠∅), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{0}), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{1}), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{2}), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{0,1}), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{0,2}), if_neg (by decide : ({0,1,2}:Finset (Fin 4))≠{1,2})]
    exact HIJK
end RieszChaos.ProofsB
