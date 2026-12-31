module

public import RieszChaos.ProofsB.Cut.OuterAnnulusSymbol
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixFlow
public import RieszChaos.ProofsB.Cut.OuterMixScorePoint
public import RieszChaos.ProofsB.VarSup.ProcessGradDeriv

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped InnerProductSpace

private theorem cut_outer_mix_inner_bound {a b : Pos} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖inner ℝ a b‖ ≤ A * B :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem cut_outer_mix_op_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : V →L[ℝ] Pos} {w : V} {A B : ℝ}
    (ha : ‖D‖ ≤ A) (hb : ‖w‖ ≤ B) : ‖D w‖ ≤ A * B :=
  (D.le_opNorm w).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))


set_option maxHeartbeats 760000 in
/-- The localized mixture score obeys the sharp full-annulus gradient
bound with a radius loss and no particle-number loss. -/
theorem cut_outer_mix_grad_point (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα₂ : D.α ≤ 2)
    (hJ : JetH unitW 0 1 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ N ≥ 1, ∀ a₀ r h s : ℝ, 0 < a₀ → a₀ ≤ r → r ≤ 2*a₀ →
      r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T → ∀ x y : Phase, ∀ u ∈ Ioc 0 h, ∀ v : Pos,
        ‖mshDv D.T h (bKernel (cut_outer_soft_pair D N a₀ r)) D.flow.Φ s (x,y) u ((0,v),0)‖ ≤
          varSupGradBound D.α (B*r^(-ε)) r D.flow.Φ s x y u * ‖v‖ := by
  obtain ⟨C,hC,hflow⟩ := cut_outer_mix_flow_direction D hJ
  obtain ⟨S₀,hS₀,HS⟩ := cut_outer_mix_score_bounds D hm hε
  obtain ⟨ρ,hρ,Hρ⟩ := cut_mix_spatial_envelope D hm
  have hp : 0 ≤ D.α := zero_le_one.trans D.hα.one_lt.le
  obtain ⟨E,hE,HE⟩ := cut_annulus_field_jets hp hρ Hρ D.hχ
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_jet hp D.hχ 1
  let B := (6*K+4*E)*S₀*C
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro N hN a₀ r h s hapos har hra hrh hh hs x y u hu v
  let Φ := D.flow.Φ
  let Q := S₀*r^(-ε)
  have hr : 0 < r := hapos.trans_le har
  have hQ : 0 ≤ Q := mul_nonneg hS₀ (Real.rpow_nonneg hr.le _)
  have hh0 := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have ht : s+u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1.le,add_le_add hs.2 (hu.2.trans hh)⟩
  let a := Φ (s + u) s x
  let b := Φ (s + u) s y
  let w := fderiv ℝ (Φ (s + u) s) x (0, v)
  let I := ({z : Phase | ‖position (Φ (s+u) s x) - position (Φ (s+u) s z)‖ ≤ 2*r} :
    Set Phase).indicator (fun _ => (1 : ℝ)) y
  have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
  have hIi : (if ‖a.1 - b.1‖ ≤ 2 * r then (1 : ℝ) else 0) = I := by
    by_cases hmem : ‖a.1 - b.1‖ ≤ 2 * r
    · rw [ite_eq_left hmem]
      exact (indicator_of_mem (show y ∈ {z : Phase | ‖position (Φ (s+u) s x) -
        position (Φ (s+u) s z)‖ ≤ 2*r} from hmem) (fun _ => (1 : ℝ))).symm
    · rw [ite_eq_right hmem]
      exact (indicator_of_notMem (show y ∉ {z : Phase | ‖position (Φ (s+u) s x) -
        position (Φ (s+u) s z)‖ ≤ 2*r} from hmem) (fun _ => (1 : ℝ))).symm
  obtain ⟨hw, hwp⟩ := hflow s hs u ⟨hu.1.le,hu.2.trans hh⟩ x v
  change ‖w‖ ≤ _ at hw
  change ‖w.1‖ ≤ _ at hwp
  have hw' : ‖w‖ ≤ 2 * (C * ‖v‖) := hw.trans_eq (by ring)
  have hwp' : ‖w.1‖ ≤ 2 * u * (C * ‖v‖) := hwp.trans_eq (by ring)
  let S := cut_outer_soft_score (r^40) (D.F N) (s+u)
  let k := cut_annulus D.α D.χ a₀ r
  let e := cut_annulus_field D.α D.χ a₀ r (D.F N) (s+u)
  obtain ⟨hS,hscore⟩ := HS N hN (s+u) ht r hr (hrh.trans hh)
  have hdS : ‖fderiv ℝ S a‖ ≤ Q := (hscore a).2
  have hSab : ‖S a - S b‖ ≤ Q + Q :=
    (norm_sub_le _ _).trans (add_le_add (hscore a).1 (hscore b).1)
  have hkdiff : Differentiable ℝ k :=
    (cut_annulus_smooth D.hχ hapos har).differentiable (by simp)
  obtain ⟨hed,hF⟩ := HE N hN a₀ r hapos har hra (s+u) ht
  have hediff : Differentiable ℝ e := hed.differentiable (by norm_num)
  have hks : ‖k (a.1-b.1)‖ ≤ K * r ^ (-D.α) * I := by
    have hk := HK a₀ r hapos har hra 0 (by omega) (a.1-b.1)
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero,hIi] using hk
  have hdk : ‖fderiv ℝ k (a.1-b.1)‖ ≤ K * r ^ (-1-D.α) * I := by
    have hk := HK a₀ r hapos har hra 1 le_rfl (a.1-b.1)
    simpa only [norm_iteratedFDeriv_one,Nat.cast_one,show -D.α-1 = -1-D.α by ring,hIi] using hk
  have hfield (x : Pos) : ‖e x‖ ≤ E*r^(3-D.α) := by
    have he := hF 0 (by omega) x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hapos.le har (by linarith)) hE)
  have hebound (x : Pos) : ‖fderiv ℝ e x‖ ≤ E*r^(2-D.α) := by
    have he := hF 1 (by omega) x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one,show 3-D.α-1=2-D.α by ring] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hapos.le har (by linarith)) hE)
  have hcoef : ‖1 - u / h‖ ≤ 1 := by
    have hlo := div_nonneg hu.1.le hh0.le
    have hhi := (div_le_one hh0).mpr hu.2
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hhi)]
    linarith
  simp only [mshDv, micClamp_of_mem hs', micClamp_of_mem ht, map_zero]
  change ‖(1-u/h) * fderiv ℝ (Function.uncurry (bKernel (cut_outer_soft_pair D N a₀ r) (s+u)))
    (a,b) (w,0)‖ ≤ _
  have heq : (cut_outer_soft_pair D N a₀ r) =
      cut_outer_annulus_symbol D.α D.χ a₀ r (D.F N) (cut_outer_soft_score (r^40) (D.F N)) := rfl
  rw [heq,cut_outer_annulus_symbol_derivative hapos har (hS.differentiable (by norm_num))
    hkdiff hediff a b w,norm_mul]
  let p := inner ℝ (fderiv ℝ S a w) (k (a.1-b.1))
  let q := inner ℝ (S a - S b) (fderiv ℝ k (a.1-b.1) w.1)
  let l := inner ℝ (fderiv ℝ S a w) (e a.1)
  let m := inner ℝ (S a) (fderiv ℝ e a.1 w.1)
  change ‖1-u/h‖ * ‖(p + q) - (l + m)‖ ≤ _
  calc
    _ ≤ ‖(p + q) - (l + m)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg ((p+q)-(l+m)))
    _ ≤ (‖p‖ + ‖q‖) + (‖l‖ + ‖m‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ((Q * (2 * (C*‖v‖))) * (K * r ^ (-D.α) * I) +
        (Q + Q) * (K * r ^ (-1-D.α) * I * (2 * u * (C*‖v‖)))) +
        ((Q * (2 * (C*‖v‖))) * (E * r ^ (3-D.α)) + Q * (E * r ^ (2-D.α) * (2 * u * (C*‖v‖)))) :=
      add_le_add
        (add_le_add (cut_outer_mix_inner_bound (cut_outer_mix_op_bound hdS hw') hks)
          (cut_outer_mix_inner_bound hSab (cut_outer_mix_op_bound hdk hwp')))
        (add_le_add (cut_outer_mix_inner_bound (cut_outer_mix_op_bound hdS hw') (hfield _))
          (cut_outer_mix_inner_bound (hscore a).1 (cut_outer_mix_op_bound (hebound _) hwp')))
    _ ≤ (2*Q*K+4*Q*K+2*Q*E+2*Q*E)*(r+u)*(r^(-1-D.α)*I+r^(2-D.α))*(C*‖v‖) :=
      varSup_grad_numeric hr hu.1.le hQ hQ hK hE hE hK hI (by positivity)
    _ = _ := by unfold varSupGradBound Q B; ring

end RieszChaos.ProofsB
