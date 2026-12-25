module
public import ChaosF.Section5.Proofs.PiecePointwiseJets
public import ChaosF.Section5.Proofs.PieceValue
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter CoulombCutoff RepulsiveChaos
open scoped ENNReal
open ChaosF.S3

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual weighted lag primitive has all three derivatives controlled
by the original co-moving visit weight. No derivative in lag is needed. -/
theorem piece_integral_jets {E : Env} {pad C c t τ h r ell v₀ v : ℝ}
    (hE : E.Good pad C c) (ht : t∈Icc 0 E.T)
    (hτ : 0<τ) (hτpad : τ≤pad/2) (hsm : max 1 C*τ≤1/21)
    (hh : 0≤h) (hhv : h≤v) (hv₀ : 0≤v₀) (hv₀v : v₀≤v) (hv : 0<v) (hvτ : v≤τ)
    (hr : 0<r) (he : 0<ell) (he1 : ell≤1) (hvr : v*ell≤r)
    (K : Pos → Pos) (hK : ContDiff ℝ 3 K) (hKodd : ∀ x,K (-x) = -K x)
    (B L q : ℝ) (hB : 0≤B) (hL : 1≤L) (hq : 0≤q)
    (hKb : ∀ j≤3,∀ y,‖iteratedFDeriv ℝ j K y‖≤B*(r^j)⁻¹)
    (hSupp : ∀ y,2*r<‖y‖ → K y=0)
    (z z' : Phase)
    (hpath : ∀ u∈Icc (0:ℝ) v,
      let g := fun e : Phase×Phase=>E.φ (t+u) t (z+(h • e.1.1,e.1.2))
      let g' := fun e : Phase×Phase=>E.φ (t+u) t (z'+(h • e.2.1,e.2.2))
      ContDiff ℝ 3 g ∧ ContDiff ℝ 3 g' ∧
        ∀ n,1≤n → n≤3 → ∀ s,
          (‖iteratedFDeriv ℝ n g s‖≤L ∧ ‖iteratedFDeriv ℝ n g' s‖≤L) ∧
          ‖iteratedFDeriv ℝ n (fun e=>(g e).1-(g' e).1) s‖≤L*v) :
    let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
    let A := 576*C*L^6+5392*C*D*sp_C0*L^6
    let P := fun s : Phase×Phase=>q*∫ u in v₀..v,(1-u/τ)*centredS E.s E.f K (t+u)
      (ref E.φ t u (z+(h • s.1.1,s.1.2))) (ref E.φ t u (z'+(h • s.2.1,s.2.2)))
    ContDiff ℝ 3 P ∧ ∀ n≤3,∀ s,‖s‖≤2*ell →
      ‖iteratedFDeriv ℝ n P s‖≤A*(q*r*B)*(ell^n)⁻¹*
        (τ*r^2+r⁻¹*∫ u in v₀..v,if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖≤12*r then
          ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0) := by
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  let A₀ := 576*C*L^6
  let A₁ := 5392*C*D*sp_C0*L^6
  let A := A₀+A₁
  have hC := hE.data.C_pos.le
  have hD : 0≤D := mul_nonneg hC (integral_nonneg fun _=>(Real.exp_pos _).le)
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0≤A₁ := by dsimp [A₁]; positivity [sp_C0_nonneg]
  have hA : 0≤A := add_nonneg hA₀ hA₁
  have hpad := hE.data.pad_pos
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hhalf (u : ℝ) (hu : u∈Icc 0 τ) : t+u∈Icc (-pad/2) (E.T+pad/2) :=
    ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  have hwin (u : ℝ) (hu : u∈Icc 0 τ) : t+u∈paddedWindow E.T pad := by
    have hh := hhalf u hu
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  let κ := tpClamp v
  let J := Icc v₀ v
  let ν := volume.restrict J
  letI : IsFiniteMeasure ν := visit_restrict_finite v₀ v
  let G := visitG E t v r v ell 12 z z'
  let g := fun u (s : Phase×Phase)=>ref E.φ t (κ u) (z+(h • s.1.1,s.1.2))
  let g' := fun u (s : Phase×Phase)=>ref E.φ t (κ u) (z'+(h • s.2.1,s.2.2))
  let F := fun u (s : Phase×Phase)=>(1-κ u/τ)*centredS E.s E.f K (t+κ u) (g u s) (g' u s)
  have hκ (u : ℝ) : κ u∈Icc 0 v := tpClamp_mem hv.le u
  have hκτ (u : ℝ) : κ u∈Icc 0 τ := Icc_subset_Icc le_rfl hvτ (hκ u)
  have hWeight (u : ℝ) : 0≤1-κ u/τ ∧ 1-κ u/τ≤1 :=
    ⟨sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using (hκτ u).2)),by linarith [div_nonneg (hκ u).1 hτ.le]⟩
  have hK0 (x : Pos) : ‖K x‖≤B := by simpa only [norm_iteratedFDeriv_zero,pow_zero,inv_one,mul_one] using hKb 0 (by norm_num) x
  have hFc (s : Phase×Phase) : Continuous (fun u=>F u s) := by
    have hc := piece_lag_integrand_cont hE.data.toDensData hE.vel hE.flow hv.le htW
      (fun u hu=>hwin u (Icc_subset_Icc le_rfl hvτ hu)) K hK.continuous hKodd B hB hK0
      (fun u=>1-u/τ) (by fun_prop)
    have hpair : Continuous (fun u : ℝ=>((z+(h • s.1.1,s.1.2),z'+(h • s.2.1,s.2.2)),u)) :=
      continuous_const.prodMk continuous_id
    simpa only [Function.comp_def,F,g,g',κ,ref] using hc.comp hpair
  have hpoint (u : ℝ) (n : ℕ) (hn : n≤3) (s : Phase×Phase) (a b : Phase)
      (hxa : ‖(g u s).1-a.1‖≤5*r) (hxb : ‖(g' u s).1-b.1‖≤5*r)
      (hva : ‖(g u s).2-a.2‖≤3*ell) (hvb : ‖(g' u s).2-b.2‖≤3*ell) :
      ContDiff ℝ 3 (F u) ∧ ‖iteratedFDeriv ℝ n (F u) s‖≤
        A₀*B*(ell^n)⁻¹*(if ‖a.1-b.1‖≤12*r then ell+min 1 (r+‖a.2-b.2‖) else 0) +
        A₁*B*r^3*(ell^n)⁻¹ := by
    obtain ⟨hg,hg',hb⟩ := hpath (κ u) (hκ u)
    obtain ⟨hpc,hpb⟩ := piece_centred_jets hE.data hE.vel (t+κ u) (hhalf _ (hκτ u)) K hK hKodd
      (g u) (g' u) hg hg' r v ell L B hr hv.le he he1 hvr hL hB hKb hSupp s a b
      (fun j hj hj3=>(hb j hj hj3 s).1) (fun j hj hj3=>(hb j hj hj3 s).2)
      hxa hxb hva hvb n hn
    refine ⟨contDiff_const.mul hpc,?_⟩
    change ‖iteratedFDeriv ℝ n (fun s=>(1-κ u/τ) • centredS E.s E.f K (t+κ u) (g u s) (g' u s)) s‖≤_
    rw [iteratedFDeriv_const_smul_apply' (hpc.of_le (by exact_mod_cast hn)).contDiffAt,norm_smul,
      Real.norm_of_nonneg (hWeight u).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWeight u).2).trans (hpb.trans_eq (by dsimp [A₀,A₁,D]; ring))
  have hSmooth (u : ℝ) : ContDiff ℝ 3 (F u) := (hpoint u 0 (by norm_num) 0 (g u 0) (g' u 0)
    (by simp; positivity) (by simp; positivity) (by simp; positivity) (by simp; positivity)).1
  let M := (2*A₀*B+A₁*B*r^3)*(ell^3)⁻¹
  have hM (u : ℝ) (n : ℕ) (hn : n≤3) (s : Phase×Phase) : ‖iteratedFDeriv ℝ n (F u) s‖≤M := by
    have h := (hpoint u n hn s (g u s) (g' u s)
      (by simp; positivity) (by simp; positivity) (by simp; positivity) (by simp; positivity)).2
    have hW : (if ‖(g u s).1-(g' u s).1‖≤12*r then ell+min 1 (r+‖(g u s).2-(g' u s).2‖) else 0) ≤2 := by
      split
      · linarith [min_le_left (1:ℝ) (r+‖(g u s).2-(g' u s).2‖)]
      · norm_num
    have hi : (ell^n)⁻¹≤(ell^3)⁻¹ := inv_anti₀ (pow_pos he 3) (pow_le_pow_of_le_one he.le he1 hn)
    refine h.trans ?_
    dsimp [M]
    calc
      _ ≤ A₀*B*(ell^n)⁻¹*2 + A₁*B*r^3*(ell^n)⁻¹ := by gcongr
      _ = (2*A₀*B+A₁*B*r^3)*(ell^n)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  obtain ⟨hInt,hBound⟩ := integral_spatial_C3 ν F (fun s=>(hFc s).measurable) hSmooth M hM
  let P := fun s : Phase×Phase=>q*∫ u,F u s ∂ν
  have hEq : (fun s : Phase×Phase=>q*∫ u in v₀..v,(1-u/τ)*centredS E.s E.f K (t+u)
      (ref E.φ t u (z+(h • s.1.1,s.1.2))) (ref E.φ t u (z'+(h • s.2.1,s.2.2)))) = P := by
    funext s
    rw [intervalIntegral.integral_of_le hv₀v,← integral_Icc_eq_integral_Ioc]
    unfold P
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hu' : u∈Icc 0 v := Icc_subset_Icc hv₀ le_rfl hu
    simp [F,g,g',κ,tpClamp_of_mem hu']
  rw [hEq]
  refine ⟨contDiff_const.mul hInt,?_⟩
  intro n hn s hs
  have hlocal (u : ℝ) : ‖iteratedFDeriv ℝ n (F u) s‖≤ A₀*B*(ell^n)⁻¹*G u+A₁*B*r^3*(ell^n)⁻¹ := by
    obtain ⟨hx,hvx⟩ := piece_shift_bound hE htW hwin hτ.le hsm hh hhv hvτ he.le hvr z s.1
      ((norm_fst_le s).trans hs) (κ u) (hκ u)
    obtain ⟨hy,hvy⟩ := piece_shift_bound hE htW hwin hτ.le hsm hh hhv hvτ he.le hvr z' s.2
      ((norm_snd_le s).trans hs) (κ u) (hκ u)
    exact (hpoint u n hn s (ref E.φ t (κ u) z) (ref E.φ t (κ u) z') hx hy hvx hvy).2
  have hgM : Measurable G := by
    have hgm := visitG_measurable hE hv.le htW (fun u hu=>hwin u (Icc_subset_Icc le_rfl hvτ hu)) r v ell 12
    have hpair : Measurable (fun u : ℝ=>((z,z'),u)) := measurable_const.prodMk measurable_id
    simpa only [G,Function.comp_def] using hgm.comp hpair
  have hgD : ∀ u,0≤G u ∧ G u≤2 := visitG_bounds E t v r v ell 12 hr.le he.le he1 z z'
  have hGI : Integrable G ν := visit_integrable_bounded ν G hgM 2 hgD
  have hmaj : Integrable (fun u=>A₀*B*(ell^n)⁻¹*G u+A₁*B*r^3*(ell^n)⁻¹) ν :=
    (hGI.const_mul _).add (integrable_const _)
  have hderMeas : AEStronglyMeasurable (fun u=>‖iteratedFDeriv ℝ n (F u) s‖) ν := by
    have hm1 (s : Phase×Phase) := measurable_spatial_fderiv F (fun s=>(hFc s).measurable) (fun a=>(hSmooth a).differentiable (by norm_num)) s
    have hc1 (a : ℝ) : ContDiff ℝ 2 (fderiv ℝ (F a)) := (hSmooth a).fderiv_right (by norm_num)
    have hm2 (s : Phase×Phase) := measurable_spatial_fderiv (fun a=>fderiv ℝ (F a)) hm1 (fun a=>(hc1 a).differentiable (by norm_num)) s
    have hc2 (a : ℝ) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (F a))) := (hc1 a).fderiv_right (by norm_num)
    have hm3 (s : Phase×Phase) := measurable_spatial_fderiv (fun a=>fderiv ℝ (fderiv ℝ (F a))) hm2 (fun a=>(hc2 a).differentiable (by norm_num)) s
    interval_cases n
    · simp only [norm_iteratedFDeriv_zero]; exact (hFc s).measurable.norm.aestronglyMeasurable
    · simp only [norm_iteratedFDeriv_one]; exact (hm1 s).norm.aestronglyMeasurable
    · simp only [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact (hm2 s).norm.aestronglyMeasurable
    · simp only [← norm_iteratedFDeriv_fderiv (n:=2),← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]; exact (hm3 s).norm.aestronglyMeasurable
  have hderInt : Integrable (fun u=>‖iteratedFDeriv ℝ n (F u) s‖) ν :=
    (integrable_const M).mono' hderMeas (Eventually.of_forall fun u=>by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hM u n hn s)
  have hI := (hBound n hn s).trans (integral_mono hderInt hmaj hlocal)
  have hν : ν.real univ = v-v₀ := by
    unfold ν
    rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hv₀v)]
  have hgEq : (∫ u in v₀..v,if ‖(ref E.φ t u z).1-(ref E.φ t u z').1‖≤12*r then
      ell+min 1 (r+‖(ref E.φ t u z).2-(ref E.φ t u z').2‖) else 0) = ∫ u,G u ∂ν := by
    rw [intervalIntegral.integral_of_le hv₀v,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have hu' : u∈Icc 0 v := Icc_subset_Icc hv₀ le_rfl hu
    simp [G,visitG,ref,tpClamp_of_mem hu']
  change ‖iteratedFDeriv ℝ n (fun s=>q • ∫ u,F u s ∂ν) s‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hInt.of_le (by exact_mod_cast hn)).contDiffAt,norm_smul,Real.norm_of_nonneg hq,hgEq]
  apply (mul_le_mul_of_nonneg_left hI hq).trans
  rw [integral_add (hGI.const_mul _) (integrable_const _),integral_const_mul,integral_const,hν,smul_eq_mul]
  have hGnon : 0≤∫ u,G u ∂ν := integral_nonneg fun u=>(hgD u).1
  have hbig : q*(A₀*B*(ell^n)⁻¹*(∫ u,G u ∂ν)+(v-v₀)*(A₁*B*r^3*(ell^n)⁻¹))≤
      A*(q*r*B)*(ell^n)⁻¹*(τ*r^2+r⁻¹*(∫ u,G u ∂ν)) := by
    have h1 : A₀*(∫ u,G u ∂ν)≤A*(∫ u,G u ∂ν) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₁) hGnon
    have h2 : (v-v₀)*(A₁*r^3)≤τ*(A*r^3) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₀) (by positivity)) (by positivity) hτ.le
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0≤q*B*(ell^n)⁻¹ by positivity)
    have heq : A*(q*r*B)*(ell^n)⁻¹*(τ*r^2+r⁻¹*(∫ u,G u ∂ν))=
        q*B*(ell^n)⁻¹*(A*(∫ u,G u ∂ν)+τ*(A*r^3)) := by field_simp; ring
    rw [heq]
    linarith
  exact hbig

end ChaosF.Proofs
