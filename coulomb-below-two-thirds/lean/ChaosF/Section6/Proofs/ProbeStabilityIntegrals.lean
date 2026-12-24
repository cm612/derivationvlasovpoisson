module
public import ChaosF.Section6.Proofs.ProbeStabilityBase
public import ChaosF.Section6.Proofs.GuardImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem probe_beta_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (hs : s ≤ F.θ)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) : 0 ≤ F.beta s Z i j := by
  unfold Pred.beta
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg hs fun u _ => by positivity)

theorem probe_beta_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hD : 0 ≤ D) (hD' : D ≤ 2*scRf N) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D) (i j : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    |F.beta s Z i j-F.beta s Z' i j| ≤ 364*D/scRf N*F.beta s Z' i j := by
  let U := (Finset.univ.erase i).erase j
  let A := fun k u => ((scRf N+‖(F.rel s Z i k u).1‖)^3)⁻¹
  let B := fun k u => ((scRf N+‖(F.rel s Z' i k u).1‖)^3)⁻¹
  let C := 364*D/scRf N
  let q := charge N*scTau N
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hsub : Icc s F.θ ⊆ Icc F.α F.θ := Icc_subset_Icc h.mem.1 le_rfl
  have hA (k : Fin N) : IntegrableOn (A k) (Icc s F.θ) := (guard_B_int s Z P Bs T pad Cf cf h i k hR).mono_set hsub
  have hB (k : Fin N) : IntegrableOn (B k) (Icc s F.θ) := (guard_B_int s Z' P Bs T pad Cf cf h i k hR).mono_set hsub
  have hp (k : Fin N) (u : ℝ) (hu : u ∈ Icc s F.θ) : |A k u-B k u| ≤ C*B k u := by
    have hx := probe_rel_diff s Z Z' P Bs T pad Cf cf D h hexp hD hZ i k u (hsub hu)
    have hh := probe_cube_difference (scRf N) hR _ _ (hx.trans (by linarith))
    refine hh.trans ?_
    change 91*‖(F.rel s Z i k u).1-(F.rel s Z' i k u).1‖/scRf N*B k u ≤ C*B k u
    calc
      _ ≤ 91*(4*D)/scRf N*B k u :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hR.le) (by unfold B; positivity)
      _ = _ := by unfold C; ring
  have hI (k : Fin N) : |(∫ u in s..F.θ,A k u)-(∫ u in s..F.θ,B k u)| ≤ C*(∫ u in s..F.θ,B k u) := by
    simp only [intervalIntegral.integral_of_le h.mem.2,←integral_Icc_eq_integral_Ioc]
    rw [←integral_sub (hA k) (hB k),←integral_const_mul]
    calc
      _  ≤  ∫ u in Icc s F.θ, |A k u-B k u| := by rw [←Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _  ≤  _ := setIntegral_mono_on ((hA k).sub (hB k)).abs ((hB k).const_mul C) measurableSet_Icc (hp k)
  unfold Pred.beta
  change |(∑ k ∈ U,q*(∫ u in s..F.θ,A k u))-(∑ k ∈ U,q*(∫ u in s..F.θ,B k u))| ≤ C*∑ k ∈ U,q*(∫ u in s..F.θ,B k u)
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  rw [←mul_sub,abs_mul,abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left (hI k) hq).trans_eq (by ring)

theorem probe_corr_diff {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf D : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hD : 0 ≤ D) (hD' : D ≤ 2*scRf N) (hZ : ∀ i, ‖Z i-Z' i‖ ≤ D) (i j : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    let B := F.beta s Z' i j
    let U := D*(2916*max 0 (Bs 1)*B+2*Cf*scTau N^2)
    ∀ t ∈ Icc s F.θ, ‖(F.corr s Z i j t).1-(F.corr s Z' i j t).1‖ ≤ U ∧
      scTau N*‖(F.corr s Z i j t).2-(F.corr s Z' i j t).2‖ ≤ U := by
  dsimp only
  let K := max 0 (Bs 1)
  let B := F.beta s Z' i j
  let U := D*(2916*K*B+2*Cf*scTau N^2)
  let I := (Finset.univ.erase i).erase j
  let g := fun u => F.acc s Z i j u - F.acc s Z' i j u
  let b := fun k u => ((scRf N+‖(F.rel s Z' i k u).1‖)^3)⁻¹
  let q := charge N
  let m := fun u => 2916*K*D*q*(∑ k ∈ I,b k u)+2*Cf*D
  have hCf := h.env.data.C_pos
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hK : 0 ≤ K := le_max_left _ _
  have hsub : Icc s F.θ ⊆ Icc F.α F.θ := Icc_subset_Icc h.mem.1 le_rfl
  have hiB (k : Fin N) : IntegrableOn (b k) (Icc s F.θ) := (guard_B_int s Z' P Bs T pad Cf cf h i k hR).mono_set hsub
  have hiS : IntegrableOn (fun u => ∑ k ∈ I,b k u) (Icc s F.θ) := integrable_finsetSum _ fun k _ => hiB k
  have hm : IntegrableOn m (Icc s F.θ) := (hiS.const_mul _).add (integrableOn_const measure_Icc_lt_top.ne)
  have hn (u : ℝ) : 0 ≤ m u := by unfold m K b; positivity
  have hp (u : ℝ) (hu : u ∈ Icc s F.θ) : ‖g u‖ ≤ m u := by
    have hu' := hsub hu
    have hw : u ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,hu'.1,h.env.data.pad_pos],by linarith [h.ok.stop,hu'.2,h.env.data.pad_pos]⟩
    have hh := sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u hw (F.path s Z i u).1 (F.path s Z' i u).1
    have hfield := hh.trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (probe_path_diff s Z Z' P Bs T pad Cf cf D h hexp hD hZ i u hu')) hCf.le)
    have hker (k : Fin N) : ‖F.KR (F.rel s Z i k u).1-F.KR (F.rel s Z' i k u).1‖ ≤ 2916*K*D*b k u := by
      have hx := probe_rel_diff s Z Z' P Bs T pad Cf cf D h hexp hD hZ i k u hu'
      refine (probe_KR_lip h.ok.trunc hR _ _ (hx.trans (by linarith))).trans ?_
      change 729*K*‖(F.rel s Z i k u).1-(F.rel s Z' i k u).1‖*b k u ≤ _
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 729*K)) (by unfold b; positivity : 0 ≤ b k u)
      exact hh.trans_eq (by ring)
    unfold g Pred.acc
    rw [sub_sub_sub_comm,←smul_sub,←Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hker k)) hq) hfield).trans_eq ?_
    unfold m
    rw [←Finset.mul_sum]
    ring
  have hI : scTau N*(∫ u in Icc s F.θ,m u) ≤ U := by
    unfold m
    rw [integral_add (hiS.const_mul _) (integrableOn_const measure_Icc_lt_top.ne),integral_const_mul,integral_finsetSum _ (fun k _ => hiB k)]
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h.mem.2,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    unfold U B Pred.beta
    rw [Finset.mul_sum]
    simp_rw [←Finset.mul_sum]
    -- match the beta integral, taking care of the remaining time factor.
    simp_rw [intervalIntegral.integral_of_le h.mem.2,←integral_Icc_eq_integral_Ioc]
    have hh := mul_le_mul_of_nonneg_left (show F.θ-s ≤ scTau N by linarith [h.mem.1,h.ok.length]) (show 0 ≤ 2*Cf*D*scTau N by positivity)
    nlinarith only [hh]
  intro t ht
  have hsub' : uIcc s t ⊆ Ioo (-pad/2) (F.E.T+pad/2) := by
    rw [uIcc_of_le ht.1]
    intro u hu
    exact ⟨by linarith [h.ok.start,h.mem.1,hu.1,h.env.data.pad_pos],by linarith [h.ok.stop,ht.2,hu.2,h.env.data.pad_pos]⟩
  have ha := (cap_acc_cont s Z P Bs T pad Cf cf h i j).mono hsub'
  have ha' := (cap_acc_cont s Z' P Bs T pad Cf cf h i j).mono hsub'
  have hW : ContinuousOn (fun u => t-u) (uIcc s t) := (continuous_const.sub continuous_id).continuousOn
  constructor
  · change ‖(∫ u in s..t,(t-u) • F.acc s Z i j u)-(∫ u in s..t,(t-u) • F.acc s Z' i j u)‖ ≤ U
    have hIA : IntervalIntegrable (fun u => (t-u) • F.acc s Z i j u) volume s t := (hW.smul ha).intervalIntegrable
    have hIB : IntervalIntegrable (fun u => (t-u) • F.acc s Z' i j u) volume s t := (hW.smul ha').intervalIntegrable
    rw [←intervalIntegral.integral_sub hIA hIB]
    simp_rw [←smul_sub]
    have hp' (u : ℝ) (hu : u ∈ Icc s t) : ‖(t-u) • g u‖ ≤ scTau N*m u := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact mul_le_mul (by linarith [hu.1,ht.2,h.mem.1,h.ok.length] : t-u ≤ scTau N)
        (hp u ⟨hu.1,hu.2.trans ht.2⟩) (norm_nonneg _) hτ.le
    have hh := guard_integral_majorant s F.θ s t le_rfl ht.1 ht.2 (fun u => (t-u) • g u) (fun u => scTau N*m u)
      (hm.const_mul _) (fun u => mul_nonneg hτ.le (hn u)) hp'
    rw [integral_const_mul] at hh
    exact hh.trans hI
  · change scTau N*‖(∫ u in s..t,F.acc s Z i j u)-(∫ u in s..t,F.acc s Z' i j u)‖ ≤ U
    rw [←intervalIntegral.integral_sub ha.intervalIntegrable ha'.intervalIntegrable]
    exact (mul_le_mul_of_nonneg_left (guard_integral_majorant s F.θ s t le_rfl ht.1 ht.2 g m hm hn
      (fun u hu => hp u ⟨hu.1,hu.2.trans ht.2⟩)) hτ.le).trans hI

end ChaosF.Proofs
