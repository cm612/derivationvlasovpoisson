module
public import ChaosF.Section4.Proofs.FdiffNearSplit
public import ChaosF.Section4.Proofs.FdiffOwnPair
public import ChaosF.Section4.Proofs.FdiffOtherInner
public import ChaosF.Section4.Proofs.SquareExteriorRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_mean_share {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i : Fin N) :
    ‖fdiffPosInt I back t (fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1)‖≤2*Cf*charge N*I.h^2 := by
  let F := fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hn' : 0<(N:ℝ)-1 := by linarith
  have hc : ContinuousOn F (Icc I.a I.b) :=
    (show ContinuousOn (fun _ : ℝ=>((N:ℝ)-1)⁻¹) (Icc I.a I.b) from continuousOn_const).smul (pointwise_field_cont hE I ht back Z i)
  have hF (u : ℝ) (hu : u∈Icc I.a I.b) : ‖F u‖≤2*Cf*charge N := by
    have h := ro_E_bound hE.data (miss_padded hE ht hu) (I.ref E Z back u i).1
    unfold F
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
    calc
      _ ≤ ((N:ℝ)-1)⁻¹*Cf := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by
        have h1 : ((N:ℝ)-1)⁻¹≤2*charge N := by
          unfold charge
          rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc]
          apply (div_le_div_iff₀ hn' (by linarith : 0<(N:ℝ))).2
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hE.data.C_pos.le]
  have hInt : (∫ u in I.a..I.b,‖F u‖)≤2*Cf*charge N*I.h := by
    calc
      _ ≤ ∫ _u in I.a..I.b,2*Cf*charge N :=
        intervalIntegral.integral_mono_on ht.order (hc.norm.intervalIntegrable_of_Icc ht.order) (intervalIntegrable_const) hF
      _ = (I.b-I.a)*(2*Cf*charge N) := by simp [intervalIntegral.integral_const]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.length (show 0≤2*Cf*charge N by have hCf := hE.data.C_pos; unfold charge; positivity)]
  rw [fdiff_posInt_eq I hh back t,norm_smul,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (square_impulse_prefix_norm I ht hh back t ht₁ F hc)) hh.le).trans ?_
  exact (mul_le_mul_of_nonneg_left hInt hh.le).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- The reference exterior impulse for this receiver and excluded
partner, plus the independent retained feedback and omitted sources,
give the refined position displacement bound. -/
theorem fdiff_near_pos_bound {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hZ : E.Solution Z) (hN : 2≤N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N) (hd : 0<I.d) (hh : 0<I.h)
    (hed : E.ε N≤I.d/16) (hnear : I.d≤dPlus I.h N) (S : Finset (Fin N)) (Λ δ : ℝ) (m₁ : ℕ)
    (hlist : I.IsContactList E Z δ Λ m₁ S) (hδ : δ≤I.d/8)
    (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hijnear : I.near E back (Z (I.from' back) i) (Z (I.from' back) j))
    (hhalf : ratioHalf I E Z S back t)
    (hdwell : ∀ l∈S,∀ k∈S,
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back (Z (I.from' back) l) (Z (I.from' back) k) v)^2)≤
        16*I.pb E back (Z (I.from' back) l) (Z (I.from' back) k))
    (hweighted : (∫ v in Icc I.a I.b,|t-v| *(charge N/(ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) v)^2))≤
      112*logScale N*ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t*
        I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pu E back (Z (I.from' back) i) (Z (I.from' back) j))
    (A R M : ℝ)
    (hExt : ‖I.extImp E χ I.d back (Z (I.from' back)) ((univ.erase i).erase j) t i‖≤A)
    (hDiff : ∑ k∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i k≤R+M) :
    ‖(Z t i).1-(I.ref E Z back t i).1‖≤
      896*logScale N*ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t*
        I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pu E back (Z (I.from' back) i) (Z (I.from' back) j)+
      (∑ k∈((S.erase i).erase j).filter (fun k=>I.pr E back (Z (I.from' back) i) (Z (I.from' back) k)≤I.d),
        128*I.h*I.pb E back (Z (I.from' back) i) (Z (I.from' back) k))+
      I.h*(A+R+M+2*Cf*charge N*I.h) := by
  classical
  let L := (univ.erase i).erase j
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let F := fun (k : Fin N) u=>charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))
  have hown := fdiff_own_pair_integral I E Z hE ht hZ he back t ht₁ i j hij (fun v hv=>hhalf v hv i hi j hj hij hijnear)
  have hown' : ‖∫ v in I.from' back..t,(t-v) • (charge N • E.K N ((Z v i).1-(Z v j).1))‖≤
      896*logScale N*ratioRho I E back (Z (I.from' back) i) (Z (I.from' back) j) t*
      I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)/I.pu E back (Z (I.from' back) i) (Z (I.from' back) j) :=
    hown.trans ((mul_le_mul_of_nonneg_left hweighted (by norm_num : (0:ℝ)≤8)).trans_eq (by ring))
  have hoth := fdiff_other_inner I E Z hE ht hZ χ hχ he hd hh.le hed hnear S Λ δ m₁ hlist hδ back t ht₁ hhalf hdwell i j hi
  have hExt' : ‖I.h • (I.extImp E χ I.d back (Z (I.from' back)) L t i).1‖≤I.h*A := by
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hExt) hh.le
  have hKout : Continuous Kout := miss_out_cont χ E.ζ hχ hE.cut _ _ he hd
  have hphys (k : Fin N) : ContinuousOn (fun u=>Z u k) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hFc (k : Fin N) : ContinuousOn (F k) (Icc I.a I.b) :=
    (show ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) from continuousOn_const).smul
      ((hKout.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _)).sub
      (hKout.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _)))
  have hDiffk (k : Fin N) : ‖fdiffPosInt I back t (F k)‖≤I.h*I.fdiff E Z Kout back i k := by
    rw [fdiff_posInt_eq I hh back t,norm_smul,Real.norm_of_nonneg hh.le]
    refine mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((square_impulse_prefix_norm I ht hh back t ht₁ _ (hFc k)).trans_eq ?_)) hh.le
    unfold Step.fdiff
    apply intervalIntegral.integral_congr
    intro u _
    change ‖charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by unfold charge; positivity)]
  have hDiff' : ‖∑ k∈L,fdiffPosInt I back t (F k)‖≤I.h*(R+M) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _=>hDiffk k).trans ?_)
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hh.le
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _=>?_)).trans hDiff
    unfold Step.fdiff
    exact intervalIntegral.integral_nonneg ht.order fun u _=>mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  have hmean := fdiff_mean_share I E Z hE ht hN hh back t ht₁ i
  rw [fdiff_near_pos_split I E hE ht hN hh χ hχ he Z hZ back t ht₁ i j hij]
  -- Repeated triangle inequality preserves the sum over the other inner terms.
  refine ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)).trans ?_
  change ‖∫ v in I.from' back..t,(t-v) • (charge N • E.K N ((Z v i).1-(Z v j).1))‖+
      ‖∑ k∈L,ratioIntegral χ I E Z back t i k‖+
      ‖I.h • (I.extImp E χ I.d back (Z (I.from' back)) L t i).1‖+
      ‖∑ k∈L,fdiffPosInt I back t (F k)‖+
      ‖fdiffPosInt I back t (fun u=>((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1)‖≤_
  linarith
end ChaosF.Proofs
