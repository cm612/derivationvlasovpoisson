module
public import ChaosF.Section4.Proofs.RatioDuhamel
public import ChaosF.Section4.Proofs.RatioDwell

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

/-- Individual force displacement, on the prefix on which the relative
distance is controlled. Both orientations of the step are allowed. -/
noncomputable def ratioIntegral {N : ℕ} (χ : ℝ → ℝ) (I : Step N)
    (E : Env) (Z : ℝ → Config N) (back : Bool) (t : ℝ) (i k : Fin N) : Pos :=
  ∫ v in I.from' back..t, (t-v) • (charge N • ratioInnerForce χ I E ((Z v i).1-(Z v k).1))

theorem ratio_integral_cap {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N)
    (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i k : Fin N) (hik : i≠k)
    (hhalf : ∀ v∈uIcc (I.from' back) t,
      ‖((Z v i).1-(Z v k).1)-((I.ref E Z back v i).1-(I.ref E Z back v k).1)‖ ≤
        max (E.ε N) ‖(I.ref E Z back v i).1-(I.ref E Z back v k).1‖/2) :
    ‖ratioIntegral χ I E Z back t i k‖ ≤
      8*(∫ v in Icc I.a I.b, |t-v| *(charge N/(ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) k) v)^2)) := by
  let ρ := ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) k)
  let G := fun v => |t-v| *(charge N/(ρ v)^2)
  have hq : 0≤charge N := by unfold charge; positivity
  have hr (v : ℝ) : 0<ρ v := he.trans_le (le_max_left _ _)
  have hcρ : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back _).fst.sub (ratio_path_cont I E hE ht back _).fst).norm
  have hcG : ContinuousOn G (Icc I.a I.b) :=
    (continuousOn_const.sub continuousOn_id).abs.mul (continuousOn_const.div (hcρ.pow 2) (fun v _ => pow_ne_zero _ (hr v).ne'))
  have hGi : IntegrableOn G (Icc I.a I.b) volume := hcG.integrableOn_Icc
  have hsub := uIcc_subset_Icc (miss_from_mem ht back) ht₁
  have hsubset : uIoc (I.from' back) t ⊆ Icc I.a I.b := uIoc_subset_uIcc.trans hsub
  let g := fun v => (t-v) • (charge N • ratioInnerForce χ I E ((Z v i).1-(Z v k).1))
  have hg : Continuous g := (continuous_const.sub continuous_id).smul
    ((ratio_inner_cont I E Z hZ χ hχ hE.cut he i k hik).const_smul (charge N))
  have hpoint (v : ℝ) (hv : v∈uIoc (I.from' back) t) : ‖g v‖ ≤ 8*G v := by
    have hc := ratio_inner_cap I E χ hχ hE.cut he _ _ (hhalf v (uIoc_subset_uIcc hv))
    unfold g G
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq]
    calc
      _ ≤ |t-v| *(charge N*(8/(ρ v)^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hq) (abs_nonneg _)
      _ = _ := by ring
  unfold ratioIntegral
  change ‖∫ v in I.from' back..t,g v‖ ≤ _
  calc
    _ ≤ ∫ v in uIoc (I.from' back) t,‖g v‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ v in uIoc (I.from' back) t,8*G v :=
      setIntegral_mono_on (hg.norm.intervalIntegrable _ _).def' ((show IntegrableOn (fun v => 8*G v) (Icc I.a I.b) volume from hGi.const_mul 8).mono_set hsubset) measurableSet_uIoc hpoint
    _ ≤ ∫ v in Icc I.a I.b,8*G v :=
      setIntegral_mono_set (hGi.const_mul 8) (Eventually.of_forall (fun v => by unfold G; positivity)) hsubset.eventuallySubset
    _ = _ := by rw [integral_const_mul]

theorem ratio_integral_zero {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hd : 0<I.d) (hed : E.ε N≤I.d/16)
    (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8)
    (back : Bool) (t : ℝ) (i k : Fin N) (hi : i∈S) (hik : i≠k)
    (hsub : uIcc (I.from' back) t⊆Icc I.a I.b)
    (hout : ¬(k∈S ∧ I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d)) :
    ratioIntegral χ I E Z back t i k=0 := by
  unfold ratioIntegral
  rw [←intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro v hv
  have heq : ratioInnerForce χ I E ((Z v i).1-(Z v k).1)=0 := by
    by_contra hnz
    have hh := ratio_inner_support I E Z χ hχ hd hed hnear S Λ δ m₁ hlist hδ back v (hsub hv) i hi k hik hnz
    exact hout ⟨hh.1,hh.2.1⟩
  simp [heq]

end ChaosF.Proofs
