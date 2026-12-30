module
public import ChaosF.Section5.Proofs.PiecePointwise
public import ChaosF.Section5.Proofs.PieceShift
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter RepulsiveChaos
open scoped ENNReal
open ChaosF.S3

/-- Zeroth-order scaled-increment estimate with the original visit weight.
All constants are independent of the size of the two absolute marks. -/
theorem piece_value_bound {E : Env} {pad C c t τ h r ell v₀ v : ℝ}
    (hE : E.Good pad C c) (ht : t ∈ paddedWindow E.T pad)
    (hwin : ∀ u ∈ Icc 0 τ,t+u ∈ paddedWindow E.T pad)
    (hτ : 0 < τ) (hsm : max 1 C*τ ≤ 1/21)
    (hh : 0 ≤ h) (hhv : h ≤ v) (hv₀ : 0 ≤ v₀) (hv : v₀ ≤ v) (hvτ : v ≤ τ)
    (hr : 0 < r) (he0 : 0 ≤ ell) (he1 : ell ≤ 1) (hvr : v*ell ≤ r)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x,K (-x) = -K x)
    (B M q : ℝ) (hB : 0 ≤ B) (hM0 : 0 ≤ M) (hq : 0 ≤ q)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x,2*r<‖x‖ → K x=0)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c*‖v‖)) ≤ ENNReal.ofReal M)
    (z z' e e' : Phase) (he : ‖e‖ ≤ 2*ell) (he' : ‖e'‖ ≤ 2*ell) :
    let w := fun u => if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖ ≤ 12*r then
        ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0
    let p := q*∫ u in v₀..v,(1-u/τ)*centredS E.s E.f K (t+u)
        (ref E.φ t u (z+(h • e.1,e.2))) (ref E.φ t u (z'+(h • e'.1,e'.2)))
    ‖p‖ ≤ (6*C+48*C^2*M*sp_C0)*(q*r*B)*(τ*r^2+r⁻¹*∫ u in v₀..v,w u) := by
  let J := Icc v₀ v
  let ν := volume.restrict J
  let G := visitG E t τ r v ell 12 z z'
  let D := 48*C^2*M*sp_C0
  have hC := hE.data.C_pos.le
  have hsp := sp_C0_nonneg
  have hD : 0 ≤ D := by dsimp [D]; positivity
  letI : IsFiniteMeasure ν := visit_restrict_finite v₀ v
  have hJ : J ⊆ Icc 0 τ := Icc_subset_Icc hv₀ hvτ
  have hgD : ∀ u, 0 ≤ G u ∧ G u ≤ 2 := visitG_bounds E t τ r v ell 12 hr.le he0 he1 z z'
  -- The actual integrand agrees with the clamped one on the lag.
  have hgM : Measurable G := by
    have hg : Continuous (fun u => (t+tpClamp τ u,t,z)) :=
      (continuous_const.add (tpClamp_continuous τ)).prodMk continuous_const
    have hg' : Continuous (fun u => (t+tpClamp τ u,t,z')) :=
      (continuous_const.add (tpClamp_continuous τ)).prodMk continuous_const
    have h1 : Continuous (fun u => E.φ (t+tpClamp τ u) t z) :=
      hE.flow.joint_continuous.comp_continuous hg (fun u=>⟨hwin _ (tpClamp_mem hτ.le u),ht,Set.mem_univ _⟩)
    have h2 : Continuous (fun u => E.φ (t+tpClamp τ u) t z') :=
      hE.flow.joint_continuous.comp_continuous hg' (fun u=>⟨hwin _ (tpClamp_mem hτ.le u),ht,Set.mem_univ _⟩)
    dsimp only [G,visitG]
    exact Measurable.ite (measurableSet_le (h1.fst.sub h2.fst).norm.measurable measurable_const)
      (measurable_const.add (measurable_const.min (measurable_const.add (h1.snd.sub h2.snd).norm.measurable))) measurable_const
  have hGI : Integrable G ν := visit_integrable_bounded ν G hgM 2 hgD
  let F := fun u => (1-u/τ)*centredS E.s E.f K (t+u)
        (ref E.φ t u (z+(h • e.1,e.2))) (ref E.φ t u (z'+(h • e'.1,e'.2)))
  have hpoint (u : ℝ) (hu : u∈J) : ‖F u‖ ≤ 6*C*B*G u+D*B*r^3 := by
    have hu' := hJ hu
    have hw0 : 0 ≤ 1-u/τ := sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using hu'.2))
    have hw1 : 1-u/τ ≤ 1 := by linarith [div_nonneg hu'.1 hτ.le]
    obtain ⟨hx,hvx⟩ := piece_shift_bound hE ht hwin hτ.le hsm hh hhv hvτ he0 hvr z e he u ⟨hu'.1,hu.2⟩
    obtain ⟨hy,hvy⟩ := piece_shift_bound hE ht hwin hτ.le hsm hh hhv hvτ he0 hvr z' e' he' u ⟨hu'.1,hu.2⟩
    have hp := piece_centred_pointwise hE.data hE.vel (hwin u hu') K hKm hKodd r ell B M hr.le he0 hB hM0 hK hSupp hM
      (ref E.φ t u z) (ref E.φ t u z') (ref E.φ t u (z+(h • e.1,e.2))) (ref E.φ t u (z'+(h • e'.1,e'.2))) hx hy hvx hvy
    have hg : G u = if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖ ≤ 12*r then
        ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0 := by
      by_cases hh' : ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ 12*r
      <;> simp [G,visitG,ref,tpClamp_of_mem hu',hh']
    unfold F
    rw [norm_mul,Real.norm_of_nonneg hw0]
    apply (mul_le_of_le_one_left (norm_nonneg _) hw1).trans
    rw [hg]
    refine hp.trans (le_of_eq ?_)
    dsimp only [D]
    ring
  have hmaj : Integrable (fun u=>6*C*B*G u+D*B*r^3) ν :=
    (hGI.const_mul _).add (integrable_const _)
  have hI : ‖∫ u,F u ∂ν‖ ≤ ∫ u,6*C*B*G u+D*B*r^3 ∂ν :=
    norm_integral_le_of_norm_le hmaj ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpoint))
  have hν : ν.real univ = v-v₀ := by
    unfold ν
    rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hv)]
  have hI' : ‖∫ u,F u ∂ν‖ ≤ 6*C*B*(∫ u,G u ∂ν)+τ*(D*B*r^3) := by
    calc
      _ ≤ _ := hI
      _ = 6*C*B*(∫ u,G u ∂ν)+(v-v₀)*(D*B*r^3) := by
        rw [integral_add (hGI.const_mul _) (integrable_const _),integral_const_mul,integral_const,hν,smul_eq_mul]
      _ ≤ _ := by
        have hh' := mul_le_mul_of_nonneg_right (show v-v₀≤τ by linarith) (show 0 ≤ D*B*r^3 by positivity)
        linarith
  dsimp only
  rw [intervalIntegral.integral_of_le hv,← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hv,← integral_Icc_eq_integral_Ioc]
  have hgEq : ∫ u in J,(if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖ ≤ 12*r then
      ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0) = ∫ u,G u ∂ν := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    by_cases hh' : ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖ ≤ 12*r
    <;> simp [G,visitG,ref,tpClamp_of_mem (hJ hu),hh']
  rw [hgEq,norm_mul,Real.norm_of_nonneg hq]
  change q*‖∫ u,F u ∂ν‖ ≤ (6*C+D)*(q*r*B)*(τ*r^2+r⁻¹*∫ u,G u ∂ν)
  have hGnon : 0 ≤ ∫ u,G u ∂ν := integral_nonneg fun u=>(hgD u).1
  apply (mul_le_mul_of_nonneg_left hI' hq).trans
  have heq : (6*C+D)*(q*r*B)*(τ*r^2+r⁻¹*∫ u,G u ∂ν) =
      q*B*((6*C+D)*(τ*r^3)+(6*C+D)*(∫ u,G u ∂ν)) := by field_simp
  rw [heq]
  have hqB : 0 ≤ q*B := mul_nonneg hq hB
  have h1 : (6*C)*(∫ u,G u ∂ν) ≤ (6*C+D)*(∫ u,G u ∂ν) :=
    mul_le_mul_of_nonneg_right (by linarith) hGnon
  have h2 : D*(τ*r^3) ≤ (6*C+D)*(τ*r^3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) hqB]

/-- Uniform version of the n=0 estimate for the actual scales in the
frozen piece definition. The later derivative inequalities remain separate. -/
theorem piece_value_parameters (B₀ T pad C c : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad C c → E.T=T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∀ r v₀ v : ℝ, 0 < r → ((v₀=0 ∧ v=scH N) ∨
        (scH N ≤ v₀ ∧ v₀<v ∧ v≤2*v₀ ∧ v≤scTau N)) →
      ∀ K : Pos → Pos, Measurable K → (∀ x,K (-x) = -K x) →
        (∀ x,‖K x‖ ≤ B₀*((max r (scRho N))^2)⁻¹) →
        (∀ x,2*r<‖x‖ → K x=0) → ∀ z z' e e' : Phase,
        let ell := min 1 (r/v)
        ‖e‖≤2*ell → ‖e'‖≤2*ell →
        let I := scTau N*r^2+r⁻¹*∫ u in v₀..v,
          if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖ ≤ 12*r then
            ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0
        let P := charge N*∫ u in v₀..v,(1-u/scTau N)*centredS E.s E.f K (t+u)
          (ref E.φ t u (z+(scH N • e.1,e.2))) (ref E.φ t u (z'+(scH N • e'.1,e'.2)))
        ‖P‖ ≤ C'*(charge N*r/(max r (scRho N))^2)*I := by
  by_cases hgood : 0 < pad ∧ 0 < c
  · obtain ⟨hpad,hc⟩ := hgood
    obtain ⟨M,hM0,hM⟩ := vp_vel_lint c hc
    let D := (6*|C|+48*C^2*M*sp_C0)*max 0 B₀
    have hD : 0 ≤ D := by have := sp_C0_nonneg; dsimp [D]; positivity
    let ε := min (pad/2) (1/(21*max 1 |C|))
    obtain ⟨N₀,hN₀⟩ := visit_tau_small ε (lt_min (by positivity) (div_pos one_pos (by positivity)))
    refine ⟨D+1,by linarith,N₀,?_⟩
    intro E hE hT N hN h2 t ht r v₀ v hr hLag K hKm hKodd hK hSupp z z' e e'
    let τ := scTau N
    intro ell he he'
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
    have hh : 0 < scH N := Real.rpow_pos_of_pos hn _
    obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N h2 v₀ v hLag
    have hhv : scH N ≤ v := by
      rcases hLag with ⟨_,heq⟩ | ⟨h₁,h₂,_,_⟩
      · rw [heq]
      · exact h₁.trans h₂.le
    have he0 : 0 ≤ ell := le_min zero_le_one (div_nonneg hr.le hv.le)
    have he1 : ell ≤ 1 := min_le_left _ _
    have hvr : v*ell ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hv).mp (min_le_right _ _)
    have hτε : τ ≤ ε := hN₀ N hN
    have hτpad := hτε.trans (min_le_left _ _)
    have hC := hE.data.C_pos.le
    have hsm : max 1 C*τ ≤ 1/21 := by
      have h := (le_div_iff₀ (show 0 < 21*max 1 |C| by positivity)).mp (hτε.trans (min_le_right _ _))
      rw [abs_of_nonneg hC] at h
      nlinarith
    have htW : t ∈ paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hwin (u : ℝ) (hu : u ∈ Icc 0 τ) : t+u ∈ paddedWindow E.T pad :=
      ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    let a := max r (scRho N)
    let B := max 0 B₀/a^2
    have ha : 0 < a := hr.trans_le (le_max_left _ _)
    have hB : 0 ≤ B := by positivity
    have hKb (x : Pos) : ‖K x‖ ≤ B := by
      refine (hK x).trans ?_
      unfold B a
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hval := piece_value_bound hE htW hwin hτ hsm hh.le hhv hv₀ hv₀v hvτ hr he0 he1 hvr
      K hKm hKodd B M (charge N) hB hM0 hq hKb hSupp hM z z' e e' he he'
    dsimp only at hval ⊢
    apply hval.trans
    have hI : 0 ≤ τ*r^2+r⁻¹*∫ u in v₀..v,
        (if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖ ≤ 12*r then ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0) := by
      apply add_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr hr.le) _)
      rw [intervalIntegral.integral_of_le hv₀v]
      apply integral_nonneg
      intro u
      dsimp only
      split <;> positivity
    have hcoeff : (6*C+48*C^2*M*sp_C0)*(charge N*r*B) =
        D*(charge N*r/a^2) := by
      dsimp [D,B]
      rw [abs_of_nonneg hC]
      ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hI
  · exact ⟨1,one_pos,0,fun E hE=>False.elim (hgood ⟨hE.data.pad_pos,hE.data.c_pos⟩)⟩

end ChaosF.Proofs
