module
public import RieszChaos.ProofsB.Mid.MidConditionalComplement
public import RieszChaos.ProofsB.Mid.MidN6TripleCoeff
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Actual four-mark linear sum grouped by i,j,m. The operator D
is the unshifted velocity derivative of either g or g-tilde; force
may be sourced at either i or j. Conditioning on i,j,m gives
sqrt N rather than N, with no bound on the inner force itself. -/
theorem mid_N6_grouped_linear {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (i j m : Fin N) (hij : i≠j) (him : i≠m) (hjm : j≠m) (sourceJ : Bool)
    (A F : Phase→Phase→Pos) (D : Phase→Phase→(Pos→L[ℝ] Pos))
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable (Function.uncurry F))
    (hDm : Measurable (Function.uncurry D))
    {B R H E : ℝ} (hB : 0≤B) (hR : 0≤R) (hH : 0≤H) (hE : 0≤E)
    (hAb : ∀ i k,‖A i k‖≤B) (hAc : ∀ i,∫ k,A i k ∂μ=0)
    (hAr : ∀ i,∫ k,‖A i k‖^2 ∂μ≤R^2)
    (hDr : ∀ i,∫⁻ j,ENNReal.ofReal ‖D i j‖ ∂μ≤ENNReal.ofReal H)
    (hFr : ∀ z,∫⁻ m,ENNReal.ofReal ‖F z m‖ ∂μ≤ENNReal.ofReal E) :
    (∫⁻ Z : Config N,ENNReal.ofReal |⟪D (Z i) (Z j) (∑ k ∈ Finset.univ \ {i,j,m},A (Z i) (Z k)), F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|
      ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (Real.sqrt (N:ℝ)*R*H*E) := by
  classical
  let S : Finset (Fin N) := {i,j,m}
  let ii : ↥S := ⟨i,by simp [S]⟩
  let jj : ↥S := ⟨j,by simp [S]⟩
  let mm : ↥S := ⟨m,by simp [S]⟩
  let A' (y : ↥S→Phase) (z : Phase) := A (y ii) z
  let F' (y : ↥S→Phase) := ENNReal.ofReal ‖D (y ii) (y jj)‖*ENNReal.ofReal ‖F (if sourceJ then y jj else y ii) (y mm)‖
  have hA'm : Measurable (Function.uncurry A') := by
    have hm : Measurable (fun q : (↥S→Phase)×Phase=>(q.1 ii,q.2)) := ((measurable_pi_apply ii).comp measurable_fst).prodMk measurable_snd
    exact hAm.comp hm
  have hF'm : Measurable F' := by
    have hm1 : Measurable (fun y : ↥S→Phase=>(y ii,y jj)) := (measurable_pi_apply ii).prodMk (measurable_pi_apply jj)
    have h1 : Measurable (fun y : ↥S→Phase=>D (y ii) (y jj)) := hDm.comp hm1
    have h2 : Measurable (fun y : ↥S→Phase=>F (if sourceJ then y jj else y ii) (y mm)) := by
      cases sourceJ
      · have hm2 : Measurable (fun y : ↥S→Phase=>(y ii,y mm)) := (measurable_pi_apply ii).prodMk (measurable_pi_apply mm)
        exact hFm.comp hm2
      · have hm2 : Measurable (fun y : ↥S→Phase=>(y jj,y mm)) := (measurable_pi_apply jj).prodMk (measurable_pi_apply mm)
        exact hFm.comp hm2
    exact h1.norm.ennreal_ofReal.mul h2.norm.ennreal_ofReal
  have hi' : ii≠jj := fun h=>hij (congrArg Subtype.val h)
  have hm' : ii≠mm := fun h=>him (congrArg Subtype.val h)
  have hj' : jj≠mm := fun h=>hjm (congrArg Subtype.val h)
  have hfrow := mid_N6_triple_coeff (μ:=μ) S ii jj mm hi' hm' hj' sourceJ
    (fun i j=>ENNReal.ofReal ‖D i j‖) (fun i j=>ENNReal.ofReal ‖F i j‖)
    hDm.norm.ennreal_ofReal hFm.norm.ennreal_ofReal (ENNReal.ofReal H) (ENNReal.ofReal E) hDr hFr
  have H' := mid_conditional_complement (μ:=μ) S A' F' hA'm hF'm hB hR
    (fun y=>hAb (y ii)) (fun y=>hAc (y ii)) (fun y=>hAr (y ii))
  have hw (Z : Config N) : ENNReal.ofReal |⟪D (Z i) (Z j) (∑ k ∈ Finset.univ \ S,A (Z i) (Z k)),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|≤
      F' (fun k : ↥S=>Z k)*ENNReal.ofReal ‖∑ k ∈ Finset.univ \ S,A' (fun m : ↥S=>Z m) (Z k)‖ := by
    let v := ∑ k ∈ Finset.univ \ S,A (Z i) (Z k)
    let w := F (if sourceJ then Z j else Z i) (Z m)
    change ENNReal.ofReal |⟪D (Z i) (Z j) v,w⟫_ℝ|≤ENNReal.ofReal ‖D (Z i) (Z j)‖*ENNReal.ofReal ‖w‖*ENNReal.ofReal ‖v‖
    rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right ((D (Z i) (Z j)).le_opNorm v) (norm_nonneg w)).trans_eq (by ring))
  refine (lintegral_mono hw).trans (H'.trans ?_)
  have Hf : ∫⁻ y,F' y ∂(Measure.pi fun _ : ↥S=>μ)≤ENNReal.ofReal H*ENNReal.ofReal E := hfrow
  refine (mul_le_mul_of_nonneg_left Hf bot_le).trans_eq ?_
  rw [←ENNReal.ofReal_mul hH,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
end RieszChaos.ProofsB
