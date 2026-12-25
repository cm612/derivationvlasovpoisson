module

public import ChaosF.Section7.Proofs.SignedIncrRowDensity
public import ChaosF.Section7.Proofs.SignedIncrPsiImpulse
public import ChaosF.Section6.Proofs.GuardGamma

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- Split at the actual near-force profile on the offset array. The
actual near part is paid by the actual multiplier rows, and the far
difference is paid by the coarse inverse-cubic rows. -/
theorem signed_incr_gate_partial_impulse {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) {K : ℝ≥0}
    (hLip : LipschitzWith K F.P.φ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S)
    (i j : Fin N) (hi : i∈S) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hR : 0< scRf N) (hτ : 0< scTau N)
    (hRf : scRf N≤ scYf N) (hRv : scRf N≤ scYv N) (hVU : scYv N≤ scUv N)
    (t : ℝ) (ht : t∈Icc s F.θ) :
    let Z := shift Zh ξ
    let U := (Finset.univ.erase i).erase j
    let B := max 0 (Bs 0)
    let C := 500*max 0 (Bs 1)+168*(K:ℝ)*B
    scTau N * ‖(F.corr s Z i j t).2‖ ≤
      scRf N*gz (-3) N+B*scRf N*(∑ k ∈ U,F.Lrow s Z i k)+
        C*scRf N*(∑ k ∈ U,F.Bw s Zh (Icc F.α F.θ) i k)+2*Cf*scRf N*scTau N^2 := by
  dsimp only
  let Z := shift Zh ξ
  let R := scRf N
  let δ := scTau N
  let q := charge N
  let U := (Finset.univ.erase i).erase j
  let B := max 0 (Bs 0)
  let C := 500*max 0 (Bs 1)+168*(K:ℝ)*B
  let I := Icc F.α F.θ
  let x (W : Config N) (k : Fin N) (u : ℝ) := (F.rel s W i k u).1
  let v (W : Config N) (k : Fin N) := (F.rel s W i k F.α).2
  let ψ (W : Config N) (k : Fin N) (u : ℝ) := F.Psi N (x W k u) (v W k)
  let near (u : ℝ) := q • ∑ k∈U, ψ Z k u • F.KR (x Z k u)
  let far (W : Config N) (u : ℝ) := q • ∑ k∈U,
    (1-ψ W k u) • F.KR (x W k u) - E F.E.f u (F.path s W i u).1
  let dif := fun u => far Z u-far Zh u
  let W (k : Fin N) (u : ℝ) := ((R+‖x Zh k u‖)^3)⁻¹
  let L (k : Fin N) (u : ℝ) := signedRowDensity F N (x Z k u) (v Z k)
  let mn (u : ℝ) := (B*R*q)*(∑ k∈U,L k u)
  let md (u : ℝ) := (C*R*q)*(∑ k∈U,W k u)+2*Cf*R
  have hq : 0≤ q := by unfold q charge; positivity
  have hCf := h.env.data.C_pos.le
  have hsI : Icc s t ⊆ I := Icc_subset_Icc h.mem.1 ht.2
  have hsub : uIcc s t ⊆ I := by rw [uIcc_of_le ht.1]; exact hsI
  have hrel (X : Config N) (k : Fin N) : ContinuousOn (x X k) I :=
    (guard_rel_cont s X P Bs T pad Cf cf h i k).fst
  have hψ (X : Config N) (k : Fin N) : ContinuousOn (ψ X k) I := by
    let p := fun d : ℝ => fun u => F.P.φ (‖x X k u‖/d)
    have hp (d : ℝ) : ContinuousOn (p d) I :=
      hP.φ.smooth.continuous.comp_continuousOn ((hrel X k).norm.div_const d)
    exact (hp _).add (((continuousOn_const.sub (hp _)).mul (hp _)).mul continuousOn_const)
  have hnc : ContinuousOn near I := by
    unfold near
    exact (show ContinuousOn (fun _ : ℝ => q) I from continuousOn_const).smul
      (continuousOn_finsetSum _ fun k _ => (hψ Z k).smul
        (h.ok.trunc.smooth.continuous.comp_continuousOn (hrel Z k)))
  have hIntN : IntervalIntegrable near volume s t := (hnc.mono hsub).intervalIntegrable
  have hsum (X : Config N) (u : ℝ) : (∑ k∈U, F.KR (x X k u)) =
      (∑ k∈U, (1-ψ X k u) • F.KR (x X k u)) + (∑ k∈U, ψ X k u • F.KR (x X k u)) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [←add_smul,sub_add_cancel,one_smul]
  have hsplit' (X : Config N) (u : ℝ) : F.acc s X i j u=far X u+
      q • ∑ k∈U,ψ X k u • F.KR (x X k u) := by
    change q • (∑ k∈U,F.KR (x X k u)) - E F.E.f u (F.path s X i u).1 = _
    rw [hsum,smul_add]
    unfold far
    abel
  have hsplit (u : ℝ) : F.acc s Z i j u=far Z u+near u := hsplit' Z u
  have hsub' : uIcc s t ⊆ Ioo (-pad/2) (F.E.T+pad/2) := by
    intro u hu
    have hu' := hsub hu
    exact ⟨by linarith [h.ok.start,hu'.1,h.env.data.pad_pos],
      by linarith [h.ok.stop,hu'.2,h.env.data.pad_pos]⟩
  have hAcc : IntervalIntegrable (F.acc s Z i j) volume s t :=
    ((cap_acc_cont s Z P Bs T pad Cf cf h i j).mono hsub').intervalIntegrable
  have hIntF : IntervalIntegrable (far Z) volume s t := by
    have he : far Z = fun u => F.acc s Z i j u-near u :=
      funext fun u => by rw [hsplit,add_sub_cancel_right]
    rw [he]
    exact hAcc.sub hIntN
  have hCoarseF : IntervalIntegrable (far Zh) volume s t := by
    have hnc' : ContinuousOn (fun u => q • ∑ k∈U,ψ Zh k u • F.KR (x Zh k u)) I := by
      exact (show ContinuousOn (fun _ : ℝ => q) I from continuousOn_const).smul
        (continuousOn_finsetSum _ fun k _ => (hψ Zh k).smul
          (h.ok.trunc.smooth.continuous.comp_continuousOn (hrel Zh k)))
    have h' : far Zh = fun u => F.acc s Zh i j u-q • ∑ k∈U,ψ Zh k u • F.KR (x Zh k u) := by
      funext u
      rw [hsplit',add_sub_cancel_right]
    rw [h']
    exact (((cap_acc_cont s Zh P Bs T pad Cf cf h i j).mono hsub').intervalIntegrable).sub
      ((hnc'.mono hsub).intervalIntegrable)
  have hdif := hIntF.sub hCoarseF
  have hL (k : Fin N) : IntegrableOn (L k) I :=
    ((signed_row_density_continuous F hP N hR (v Z k)).comp_continuousOn (hrel Z k)).integrableOn_Icc
  have hW (k : Fin N) : IntegrableOn (W k) I := guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hmn : IntegrableOn mn I := (integrable_finsetSum _ (fun k _ => hL k)).const_mul _
  have hmd : IntegrableOn md I := ((integrable_finsetSum _ (fun k _ => hW k)).const_mul _).add
    (integrableOn_const measure_Icc_lt_top.ne)
  have hnpt (u : ℝ) (_ : u∈Icc s t) : ‖near u‖≤ mn u := by
    unfold near mn
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      signed_incr_near_force_le_row hP h.ok.trunc hR (x Z k u) (v Z k))) hq).trans_eq ?_
    change q*(∑ k∈U,B*R*L k u) = (B*R*q)*(∑ k∈U,L k u)
    rw [←Finset.mul_sum]
    ring
  have hdpt (u : ℝ) (hu : u∈Icc s t) : ‖dif u‖≤ md u := by
    let f (k : Fin N) := (1-ψ Z k u) • F.KR (x Z k u)-(1-ψ Zh k u) • F.KR (x Zh k u)
    let g := E F.E.f u (F.path s Z i u).1-E F.E.f u (F.path s Zh i u).1
    have he : dif u=q • ∑ k∈U,f k-g := by
      unfold dif far f g
      rw [sub_sub_sub_comm,←smul_sub,←Finset.sum_sub_distrib]
    have hF (k : Fin N) : ‖f k‖≤ C*R*W k u := by
      have hx := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u (hsI hu))
      have hv := (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k F.α ⟨le_rfl,h.ok.order⟩)
      exact signed_incr_far_force_close hP h.ok.trunc hLip hR hRf hRv hVU _ _ _ _ hx
        (hv.trans (by linarith [hR]))
    have hp := (norm_fst_le _).trans (guard_single_shift s P Bs T pad Cf cf h hexp Zh ξ hξ i u (hsI hu))
    have hw : u∈paddedWindow F.E.T pad := by
      obtain ⟨h₁,h₂⟩ := hsI hu
      exact ⟨by linarith [h.ok.start,h.env.data.pad_pos],by linarith [h.ok.stop,h.env.data.pad_pos]⟩
    have hField : ‖g‖≤2*Cf*R := by
      unfold g
      exact ((sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u hw _ _).trans
        (mul_le_mul_of_nonneg_left hp hCf)).trans_eq (by unfold R; ring)
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hField)
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => hF k))) hq).trans_eq ?_
    rw [←Finset.mul_sum]
    ring
  have hmn₀ (u : ℝ) : 0≤ mn u := by
    unfold mn
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => signed_row_density_nonneg F hP N hR _ _))
  have hmd₀ (u : ℝ) : 0≤ md u := by unfold md W; positivity
  have hnear := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2 _ mn hmn hmn₀ hnpt
  have hdiff := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2 _ md hmd hmd₀ hdpt
  have hnear' : δ*‖∫ u in s..t,near u‖≤ B*R*(∑ k∈U,F.Lrow s Z i k) := by
    refine (mul_le_mul_of_nonneg_left hnear hτ.le).trans_eq ?_
    unfold mn
    rw [integral_const_mul,integral_finsetSum _ (fun k _ => hL k)]
    have hr (k : Fin N) : F.Lrow s Z i k = q*δ*(∫ u in I,L k u) := by
      unfold Pred.Lrow
      rw [intervalIntegral.integral_of_le h.ok.order,←integral_Icc_eq_integral_Ioc]
      rfl
    simp_rw [hr, ←Finset.mul_sum]
    unfold δ q R
    ring
  have hdiff' : δ*‖∫ u in s..t,dif u‖≤ C*R*(∑ k∈U,F.Bw s Zh I i k)+2*Cf*R*δ^2 := by
    refine (mul_le_mul_of_nonneg_left hdiff hτ.le).trans ?_
    unfold md
    rw [integral_add ((integrable_finsetSum _ (fun k _ => hW k)).const_mul _)
      (integrableOn_const measure_Icc_lt_top.ne),integral_const_mul,
      integral_finsetSum _ (fun k _ => hW k),integral_const]
    have hlen : (volume.real I) ≤ δ := by
      rw [Measure.real,show I=Icc F.α F.θ from rfl,Real.volume_Icc,ENNReal.toReal_ofReal
        (sub_nonneg.mpr h.ok.order)]
      exact h.ok.length
    have he : ∑ k∈U,F.Bw s Zh I i k = (q*δ)*(∑ k∈U,∫ u in I,W k u) := by
      unfold Pred.Bw; rw [Finset.mul_sum]
    have hreal : (volume.restrict I).real univ = volume.real I := by simp [Measure.real]
    rw [he,hreal,smul_eq_mul]
    change δ*((C*R*q)*(∑ k∈U,∫ u in I,W k u)+volume.real I*(2*Cf*R)) ≤ _
    calc
      _ ≤ δ*((C*R*q)*(∑ k∈U,∫ u in I,W k u)+δ*(2*Cf*R)) := by gcongr
      _ = _ := by ring
  have hfar := hS.disp i hi j s h.mem t (hsI ⟨ht.1,le_rfl⟩) ht.1
  have heq : (∫ u in s..t,F.acc s Z i j u) =
      (∫ u in s..t,far Zh u)+(∫ u in s..t,near u)+(∫ u in s..t,dif u) := by
    rw [←intervalIntegral.integral_add hCoarseF hIntN,←intervalIntegral.integral_add (hCoarseF.add hIntN) hdif]
    apply intervalIntegral.integral_congr
    intro u _
    rw [hsplit]
    change far Z u+near u=far Zh u+near u+(far Z u-far Zh u)
    abel
  change δ*‖∫ u in s..t,F.acc s Z i j u‖ ≤ _
  rw [heq]
  have htri := (norm_add_le ((∫ u in s..t,far Zh u)+(∫ u in s..t,near u)) (∫ u in s..t,dif u)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hfat : δ*‖∫ u in s..t,far Zh u‖ ≤ R*gz (-3) N := hfar
  nlinarith only [mul_le_mul_of_nonneg_left htri hτ.le,hfat,hnear',hdiff']

end ChaosF.S7
