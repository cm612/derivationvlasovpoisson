module
public import ChaosF.Section4.Proofs.RatioPairIntegral

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

theorem fdiff_full_core_cap {N : ℕ} (E : Env) (hζ : Cutoff E.ζ) (he : 0<E.ε N) (x y : Pos)
    (hclose : ‖x-y‖ ≤ max (E.ε N) ‖y‖/2) :
    ‖E.K N x‖≤8/(max (E.ε N) ‖y‖)^2 := by
  have hmax : max (E.ε N) ‖y‖/2 ≤ max (E.ε N) ‖x‖ := by
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev] at hh
    have he' : max (E.ε N) ‖y‖ ≤ max (E.ε N) ‖x‖+‖x-y‖ :=
      max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))) (by linarith [le_max_right (E.ε N) ‖x‖])
    linarith
  unfold Env.K
  calc
    _ ≤ 2/(max (E.ε N) ‖x‖)^2 := cap_core_bound hζ he x
    _ ≤ 2/(max (E.ε N) ‖y‖/2)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hmax 2)
    _ = _ := by ring

/-- For its own near pair retain the full core force in the weighted
position impulse. This avoids charging the pair's self-force through
the exterior remainder. -/
theorem fdiff_own_pair_integral {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z)
    (he : 0<E.ε N) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i k : Fin N) (hik : i≠k)
    (hhalf : ∀ v∈uIcc (I.from' back) t,
      ‖((Z v i).1-(Z v k).1)-((I.ref E Z back v i).1-(I.ref E Z back v k).1)‖≤
        max (E.ε N) ‖(I.ref E Z back v i).1-(I.ref E Z back v k).1‖/2) :
    ‖∫ v in I.from' back..t,(t-v) • (charge N • E.K N ((Z v i).1-(Z v k).1))‖≤
      8*(∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) k) v)^2)) := by
  let ρ := ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) k)
  let G := fun v=>|t-v| *(charge N/(ρ v)^2)
  have hq : 0≤charge N := by unfold charge; positivity
  have hr (v : ℝ) : 0<ρ v := he.trans_le (le_max_left _ _)
  have hcρ : ContinuousOn ρ (Icc I.a I.b) :=
    continuousOn_const.sup' ((ratio_path_cont I E hE ht back _).fst.sub (ratio_path_cont I E hE ht back _).fst).norm
  have hcG : ContinuousOn G (Icc I.a I.b) :=
    (continuousOn_const.sub continuousOn_id).abs.mul (continuousOn_const.div (hcρ.pow 2) (fun v _=>pow_ne_zero _ (hr v).ne'))
  have hGi : IntegrableOn G (Icc I.a I.b) volume := hcG.integrableOn_Icc
  have hsub := uIcc_subset_Icc (miss_from_mem ht back) ht₁
  have hsubset : uIoc (I.from' back) t ⊆ Icc I.a I.b := uIoc_subset_uIcc.trans hsub
  let g := fun v=> (t-v) • (charge N • E.K N ((Z v i).1-(Z v k).1))
  have hg : Continuous g := (continuous_const.sub continuous_id).smul
    ((ratio_physical_core_cont E Z hZ hE.cut he i k hik).const_smul (charge N))
  have hpoint (v : ℝ) (hv : v∈uIoc (I.from' back) t) : ‖g v‖≤8*G v := by
    have hc := fdiff_full_core_cap E hE.cut he _ _ (hhalf v (uIoc_subset_uIcc hv))
    unfold g G
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hq]
    calc
      _ ≤ |t-v| *(charge N*(8/(ρ v)^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hq) (abs_nonneg _)
      _ = _ := by ring
  change ‖∫ v in I.from' back..t,g v‖ ≤ _
  calc
    _ ≤ ∫ v in uIoc (I.from' back) t,‖g v‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ v in uIoc (I.from' back) t,8*G v :=
      setIntegral_mono_on (hg.norm.intervalIntegrable _ _).def' ((show IntegrableOn (fun v=>8*G v) (Icc I.a I.b) volume from hGi.const_mul 8).mono_set hsubset) measurableSet_uIoc hpoint
    _ ≤ ∫ v in Icc I.a I.b,8*G v :=
      setIntegral_mono_set (hGi.const_mul 8) (Eventually.of_forall (fun v=>by unfold G; positivity)) hsubset.eventuallySubset
    _ = _ := by rw [integral_const_mul]
end ChaosF.Proofs
