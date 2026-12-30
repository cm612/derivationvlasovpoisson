module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.VisitWeight
public import ChaosF.Section5.Proofs.VisitWeightAbstract

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal
open ChaosF.S3

set_option backward.isDefEq.respectTransparency false in
theorem visit_weight_parameters (T pad Cf cf A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∀ r v₀ v : ℝ, 0 < r → r ≤ 2*scTau N → 0 ≤ v₀ → v₀ ≤ v → 0 < v → v ≤ scTau N →
      let ell := min 1 (r/v)
      let W := fun z z' : Phase => scTau N*r^2 + r⁻¹ * ∫ u in v₀..v,
        if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*r then
          ell+min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0
      Measurable (Function.uncurry W) ∧ ∀ z, (∀ z',0 ≤ W z z' ∧ W z z' ≤ C) ∧
        ∫ z',W z z' ∂RepulsiveChaos.markLaw E.f t ≤ C*(scTau N*r^2) := by
  obtain ⟨Cv,hCv,Nv,hvis⟩ := visit_time_proof T pad Cf cf A hA
  by_cases hgood : 0 < cf ∧ 0 < pad
  · obtain ⟨hcf,hpad⟩ := hgood
    obtain ⟨M,hM0,hM⟩ := vp_vel_lint cf hcf
    let B := 2*|Cf| *M*sp_C0*A^3
    have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hM0) sp_C0_nonneg) (pow_nonneg (by linarith) 3)
    let C := 6+Cv+B
    have hC : 0 < C := by dsimp [C]; linarith
    obtain ⟨Nh,hNh⟩ := visit_tau_small (min 1 (pad/2)) (lt_min one_pos (by positivity))
    refine ⟨C,hC,max Nv Nh,?_⟩
    intro E hE hT N hN h2 t ht r v₀ v hr hrt hv₀ hv₀v hv hvτ
    let τ := scTau N
    let ell := min 1 (r/v)
    let J := Icc v₀ v
    let μ := RepulsiveChaos.markLaw E.f t
    have hτp : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    have hτ : 0 ≤ τ := hτp.le
    have hτm : τ ≤ min 1 (pad/2) := hNh N (by omega)
    have hτ1 := hτm.trans (min_le_left _ _)
    have hτpad := hτm.trans (min_le_right _ _)
    have hEht : t ∈ Icc 0 E.T := by rwa [hT]
    have htW : t ∈ paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hwin (u : ℝ) (hu : u ∈ Icc 0 τ) : t+u ∈ paddedWindow E.T pad :=
      ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have he0 : 0 ≤ ell := le_min zero_le_one (div_nonneg hr.le hv.le)
    have he1 : ell ≤ 1 := min_le_left _ _
    have heL : ell*(v-v₀) ≤ r := by
      have he : ell*v ≤ r := (le_div_iff₀ hv).mp (min_le_right _ _)
      nlinarith [mul_nonneg he0 hv₀]
    have hJ : J ⊆ Icc 0 τ := Icc_subset_Icc hv₀ hvτ
    let G := visitG E t τ r v ell A
    let W₀ := visitG E t τ r v 0 A
    let W := fun z z' : Phase => τ*r^2+r⁻¹*∫ u in J,G z z' u
    have hGM := visitG_measurable hE hτ htW hwin r v ell A
    have hW₀M := visitG_measurable hE hτ htW hwin r v 0 A
    have hGbound (z z' : Phase) (u : ℝ) : 0 ≤ G z z' u ∧ G z z' u ≤ 2 :=
      visitG_bounds E t τ r v ell A hr.le he0 he1 z z' u
    have hW₀bound (z z' : Phase) (u : ℝ) : 0 ≤ W₀ z z' u ∧ W₀ z z' u ≤ 2 :=
      visitG_bounds E t τ r v 0 A hr.le (by norm_num) (by norm_num) z z' u
    letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
    have hW₀int (z z' : Phase) : ∫ u in Icc 0 τ,W₀ z z' u ≤ Cv*r := by
      have he : ∫ u in Icc 0 τ,W₀ z z' u = ∫ u in (0:ℝ)..τ,
          (if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*r then
            min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0) := by
        rw [intervalIntegral.integral_of_le hτ,← integral_Icc_eq_integral_Ioc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [W₀,visitG,RepulsiveChaos.tpClamp_of_mem hu,zero_add]
      rw [he]
      exact hvis E hE hT N (by omega) h2 t ht r hr hrt z z'
    let Gp := fun p : (Phase×Phase)×ℝ => G p.1.1 p.1.2 p.2
    let Wp := fun p : (Phase×Phase)×ℝ => W₀ p.1.1 p.1.2 p.2
    have hcomp (p : (Phase×Phase)×ℝ) : Gp p ≤ ell+Wp p := by
      dsimp only [Gp,Wp,G,W₀,visitG]
      split <;> simp [he0]
    have hmean (z : Phase) (u : ℝ) : ∫ z',Gp ((z,z'),u) ∂μ ≤ B*r^3 := by
      apply (visitG_mean hE hEht hτ hτpad M hM0 hM r v ell A hr.le (by linarith) he0 he1 z u).trans
      dsimp [B]
      have hCf := hE.data.C_pos.le
      have hC0 := sp_C0_nonneg
      have hA0 : 0 ≤ A := by linarith
      gcongr
      exact le_abs_self Cf
    have hAll := visit_weight_abstract μ τ r v₀ v ell Cv B hτ hτ1 hr hrt hv₀ hv₀v hvτ
      he0 heL hCv.le hB Gp Wp hGM hW₀M (fun p=>hGbound p.1.1 p.1.2 p.2)
      (fun p=>hW₀bound p.1.1 p.1.2 p.2) hcomp hW₀int hmean
    have hWeq (z z' : Phase) : W z z' = τ*r^2+r⁻¹*∫ u in v₀..v,
        if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*r then
          ell+min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0 := by
      unfold W
      rw [intervalIntegral.integral_of_le hv₀v,← integral_Icc_eq_integral_Ioc]
      congr 2
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      simp only [G,visitG,RepulsiveChaos.tpClamp_of_mem (hJ hu)]
    let Wraw := fun z z' : Phase => τ*r^2+r⁻¹*∫ u in v₀..v,
        if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ A*r then
          ell+min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0
    have hWfun : Wraw = W := by
      funext z z'
      exact (hWeq z z').symm
    change Measurable (Function.uncurry Wraw) ∧
      ∀ z, (∀ z',0 ≤ Wraw z z' ∧ Wraw z z' ≤ C) ∧ ∫ z',Wraw z z' ∂μ ≤ C*(τ*r^2)
    rw [hWfun]
    exact hAll
  · refine ⟨1,one_pos,0,?_⟩
    intro E hE
    exact False.elim (hgood ⟨hE.data.c_pos,hE.data.pad_pos⟩)

/-- Consequences of the frozen first-lag / later-lag alternatives. -/
theorem visit_lag_params (N : ℕ) (hN : 2 ≤ N) (v₀ v : ℝ)
    (hLag : (v₀=0 ∧ v=scH N) ∨
      (scH N ≤ v₀ ∧ v₀<v ∧ v≤2*v₀ ∧ v≤scTau N)) :
    0 ≤ v₀ ∧ v₀ ≤ v ∧ 0 < v ∧ v ≤ scTau N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hH : 0 < scH N := Real.rpow_pos_of_pos hn _
  have hHτ : scH N ≤ scTau N := by
    unfold scH scTau powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
  rcases hLag with ⟨rfl,rfl⟩ | ⟨h1,h2,_,h3⟩
  · exact ⟨le_rfl,hH.le,hH,hHτ⟩
  · exact ⟨hH.le.trans h1,h2.le,(hH.trans_le h1).trans h2,h3⟩

end ChaosF.Proofs
