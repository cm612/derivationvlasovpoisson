module
public import ChaosF.Section4.Proofs.PointwiseExteriorTests
public import ChaosF.Section4.Proofs.PointwiseDuhamel
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section5.Proofs.CoefLists

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- At fixed terminal sampling, the impulse issued forwards is
controlled by the impulse issued backwards on the same actual
reference paths. The nominal h is unchanged. -/
theorem coef_impulse_reverse (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h) (hlen : b-a ≤ h)
    (F : ℝ→Pos) (hF : ContinuousOn F (Icc a b)) :
    ‖impulseVec h a b F‖ ≤ 2*‖impulseVec h b a F‖ := by
  let P := fun t u : ℝ=>((t-u)/h) • F u
  let V := ∫ u in a..b,F u
  have hC (t : ℝ) : ContinuousOn (P t) (Icc a b) := (show Continuous (fun u : ℝ=>(t-u)/h) by fun_prop).continuousOn.smul hF
  have he : (∫ u in a..b,P b u)-(∫ u in a..b,P a u)=((b-a)/h) • V := by
    rw [←intervalIntegral.integral_sub ((hC b).intervalIntegrable_of_Icc hab) ((hC a).intervalIntegrable_of_Icc hab)]
    unfold V
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    unfold P
    dsimp only
    rw [←sub_smul]
    congr 1
    ring
  have he' : (impulseVec h a b F).1=((b-a)/h) • V-(impulseVec h b a F).1 := by
    change (∫ u in a..b,P b u)=((b-a)/h) • V-(∫ u in b..a,P a u)
    rw [intervalIntegral.integral_symm a b,sub_neg_eq_add]
    exact sub_eq_iff_eq_add.mp he
  have hv : (impulseVec h b a F).2=-V := by change (∫ u in b..a,F u)=-V; rw [intervalIntegral.integral_symm a b]
  have hbnd : |(b-a)/h| ≤ 1 := by rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le)]; exact (div_le_one hh).2 hlen
  have hvb : ‖V‖ ≤ ‖impulseVec h b a F‖ := by
    rw [←norm_neg V,←hv]
    exact norm_snd_le _
  have hpb : ‖(impulseVec h b a F).1‖ ≤ ‖impulseVec h b a F‖ := norm_fst_le _
  rw [Prod.norm_def]
  apply max_le
  · rw [he']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith only [mul_le_of_le_one_left (norm_nonneg V) hbnd,hvb,hpb]
  · change ‖V‖ ≤ _
    linarith [norm_nonneg (impulseVec h b a F)]

/-- Exterior pair contribution on the actual endpoint paths (including
the full reference mean, as required by the exterior row theorem). -/
noncomputable def coefExterior {N : ℕ} (χ : ℝ→ℝ) (I : Step N) (E : Env) (back : Bool)
    (z z' : Phase) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back) (fun u=>
    charge N • outForce χ E.ζ (E.ε N) I.d ((E.φ u I.b z).1-(E.φ u I.b z').1)-
      ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b z).1)

/-- Terminal-issued exterior tests for one prescribed source class,
using one fixed profile (the exterior is independent of the soft
core once epsilon is below d/4). -/
theorem coef_class_exterior_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2 ≤ N →
      ∀ I : Step N,I.Inner → I.InTime T → ∀ J : Finset (Fin N),
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w∈G,
      ExteriorImpulseBounds (C*logScale N^k) (scH N) (scd N) I.b I.a
        (fun u i=>outRow (outForce χ E.ζ (E.ε N) (scd N)) E.f u (fun k=>E.φ u I.b (w k)) J i) := by
  obtain ⟨ζ,hζ⟩ := exists_cutoff
  obtain ⟨C,hC,k,Ne,hTest⟩ := exterior_impulse_proof χ ζ hχ hζ (370559*eta) (260880*eta) exteriorExponents_inner T pad Cf cf a ha
  obtain ⟨Ns,hSmall⟩ := pointwise_smallness 0 0 0 0 (by norm_num) (by norm_num)
  refine ⟨C,hC,k,max Ne Ns,?_⟩
  intro E hE hET N hN h2 I hI ht J
  obtain ⟨hε,hed,hh,hd,_,_,_⟩ := hSmall N (by omega) h2 E.β hE.beta
  change E.ε N ≤ scd N/16 at hed
  change 0 < E.ε N at hε
  have hEq := pointwise_out_profile_eq hχ hE.cut hζ hε hd (by linarith : E.ε N ≤ scd N/4)
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have hb' : I.a∈Icc 0 T := ⟨ht.start,ht.order.trans ht.stop⟩
  have hlen : |I.a-I.b| ≤ scH N := by rw [abs_of_nonpos (sub_nonpos.mpr ht.order)]; linarith [ht.length,hI.1]
  have hdEq : (N:ℝ)^(-(370559*eta))=scd N := by unfold scd powScale; congr 1; norm_num
  have hhEq : (N:ℝ)^(-(260880*eta))=scH N := by unfold scH powScale; congr 1; norm_num
  obtain ⟨G,hG,hProp⟩ := hTest E.β hE.beta E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow) N (by omega) h2 I.b hb I.a hb' (hhEq.symm ▸ hlen) J
  refine ⟨G,hG,fun w hw=>?_⟩
  rw [hEq]
  simpa only [hdEq,hhEq,Env.ε] using (hProp w hw).1

end ChaosF.Proofs
