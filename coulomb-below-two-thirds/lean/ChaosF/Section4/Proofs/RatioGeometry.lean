module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.RatioVelocity
public import ChaosF.Section4.Proofs.MissPath
public import RepulsiveChaos.Step.Rest.DwellGap
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

noncomputable def ratioRho {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (t : ℝ) : ℝ :=
  max (E.ε N) ‖(I.path E back t z).1-(I.path E back t z').1‖

theorem ratio_path_cont {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (back : Bool) (z : Phase) :
    ContinuousOn (fun u => I.path E back u z) (Icc I.a I.b) := by
  have hwin := miss_padded hE ht
  intro t ht'
  exact (hE.flow.deriv _ (hwin (miss_from_mem ht back)) t (hwin ht') z).continuousAt.continuousWithinAt

theorem ratio_price_min {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hN : 2≤N) (back : Bool) (z z' : Phase) :
    let r := I.pr E back z z'
    E.ε N ≤ r ∧ 0<r ∧ (∀ t∈Icc I.a I.b,r≤ratioRho I E back z z' t) ∧
    ∃ t∈Icc I.a I.b, r=ratioRho I E back z z' t := by
  have hc : ContinuousOn (ratioRho I E back z z') (Icc I.a I.b) :=
    continuousOn_const.sup' (((ratio_path_cont I E hE ht back z).fst.sub (ratio_path_cont I E hE ht back z').fst).norm)
  obtain ⟨t,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨I.a,le_rfl,ht.order⟩ hc
  have hleast : IsLeast (ratioRho I E back z z' '' Icc I.a I.b) (ratioRho I E back z z' t) :=
    ⟨⟨t,ht₀,rfl⟩,fun v hv => by obtain ⟨w,hw,rfl⟩ := hv; exact hmin hw⟩
  have heq : I.pr E back z z'=ratioRho I E back z z' t := hleast.csInf_eq
  have he : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  refine ⟨heq.symm ▸ le_max_left _ _,heq.symm ▸ he.trans_le (le_max_left _ _),?_,t,ht₀,heq⟩
  intro u hu
  rw [heq]
  exact hmin hu

theorem ratio_small_steps (Cf : ℝ) (hC : 0<Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ I : Step N, I.Scales →
      Cf*I.h≤1/16 ∧ Cf*I.h^2≤1/16 := by
  obtain ⟨N₀,hN₀⟩ := cap_small_power (0.2:ℝ) (1/(16*Cf)) (by norm_num) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN hN2 I hI
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : I.h≤(N:ℝ)^(-0.2:ℝ) := by
    rcases hI with h|h|h <;> rw [h.1] <;> simp only [scH,sch1,powScale] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  obtain ⟨hh₀,hh₁,_,_,_⟩ := miss_step_scales I hN2 hI
  have hbound : Cf*I.h≤1/16 := by
    have h := mul_le_mul_of_nonneg_left (hh.trans (hN₀ N hN)) hC.le
    exact h.trans_eq (by field_simp)
  exact ⟨hbound,(by nlinarith [mul_nonneg (mul_nonneg hC.le hh₀.le) (sub_nonneg.mpr hh₁)] : Cf*I.h^2≤Cf*I.h).trans hbound⟩

/-- The relative velocity stays within a quarter of the price speed
even when absolute velocity drift is much larger than r/h. The field
Lipschitz bound is crucial at very small Coulomb radii. -/
theorem ratio_time_gap_speed {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h) (hh1 : I.h≤1) (hsm1 : Cf*I.h≤1/16) (hsm2 : Cf*I.h^2≤1/16)
    (back : Bool) (z z' : Phase) :
    let r := I.pr E back z z'
    let u := I.pu E back z z'
    0<r ∧ 0<u ∧ (∀ t∈Icc I.a I.b,r≤ratioRho I E back z z' t) ∧
    (∀ t∈Icc I.a I.b, ‖(I.path E back t z).2-(I.path E back t z').2‖≤2*u) ∧
    ∀ t∈Icc I.a I.b,∀ v∈Icc I.a I.b,
      |t-v| ≤ 2*(ratioRho I E back z z' t+ratioRho I E back z z' v)/u := by
  let r := I.pr E back z z'
  let u := I.pu E back z z'
  obtain ⟨_,hr,hmin,t,ht₀,hmin₀⟩ := ratio_price_min I E hE ht hN back z z'
  have hu : 0<u := (div_pos hr hh).trans_le (le_max_right _ _)
  let X := fun s => (I.path E back s z).1-(I.path E back s z').1
  let W := fun s => (I.path E back s z).2-(I.path E back s z').2
  let F := fun s => RepulsiveChaos.E E.f s (I.path E back s z).1-RepulsiveChaos.E E.f s (I.path E back s z').1
  let s := I.from' back
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hXd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt X (W v) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) z'))
  have hWd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt W (F v) v :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) z)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin hs) v (hwin hv) z'))
  have hF (v : ℝ) (hv : v∈Icc I.a I.b) : ‖F v‖≤Cf*‖X v‖ :=
    (dns_reference_field_lip hE.data v (hwin hv)).norm_sub_le _ _
  have hW0 : W s=z.2-z'.2 := by
    unfold W Step.path s
    rw [hE.flow.self _ (hwin hs),hE.flow.self _ (hwin hs)]
  have hvel : ‖W s‖≤u := by rw [hW0]; exact le_max_left _ _
  have hru : r≤u := by
    have h' := (div_le_iff₀ hh).mp (show r/I.h≤u from le_max_right _ _)
    exact h'.trans (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hh1)])
  have hpos : ‖X t‖≤r := by rw [show r = _ from hmin₀]; exact le_max_right _ _
  have hsm₁ : Cf*(I.b-I.a)≤1/16 := (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le).trans hsm1
  have hsm₂ : Cf*(I.b-I.a)^2≤1/16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.order) ht.length 2) hE.data.C_pos.le).trans hsm2
  have hstab := ratio_velocity_stability (X:=X) (V:=W) (F:=F) Cf r u hs ht₀ hE.data.C_pos.le hsm₁ hsm₂ hr.le hu hru hXd hWd hF hpos hvel
  refine ⟨hr,hu,hmin,?_,?_⟩
  · intro v hv
    have hh := norm_add_le (W v-W s) (W s)
    rw [sub_add_cancel] at hh
    change ‖W v‖ ≤ 2*u
    linarith [hstab v hv,hvel]
  · exact RepulsiveChaos.StepRest.time_gap_from_velocity I.a I.b I.h r (E.ε N) hh hr ht.length X W (z.2-z'.2)
      (fun v hv => (hXd v hv).hasDerivWithinAt) (fun v hv => by have hh' := hstab v hv; rw [hW0] at hh'; exact hh'.trans (by change u/4 ≤ u/2; linarith)) hmin

end ChaosF.Proofs
