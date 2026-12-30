module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.CanonLargeFamily
public import RepulsiveChaos.Likelihood.Outer.RowTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- Scalar specialization of the checked conditional vector Bernstein
row theorem, via multiplication by a fixed unit vector. -/
theorem canon_scalar_row_test {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ) (H : α → α → ℝ) (hH : Measurable (Function.uncurry H))
    (b m s : ℝ) (hb : 0<b) (hm : 0≤m) (hs : 0≤s)
    (hbd : ∀ z z',|H z z'|≤b) (hmean : ∀ z,∫ a,|H z a| ∂μ≤m)
    (hInt : ∀ z,Integrable (H z) μ) (hzero : ∀ z,∫ a,H z a ∂μ=0) :
    ∃ G : Set (Fin N → α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (6*(N:ℝ)*Real.exp (-s)) ∧
      ∀ Z∈G,∀ i : Fin N,|∑ j ∈ Finset.univ.erase i,H (Z i) (Z j)|≤
        Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(b*m))*s)+2/3*b*s) := by
  let e : Pos := EuclideanSpace.single (0:Fin 3) 1
  have he : ‖e‖=1 := EuclideanSpace.orthonormal_single.norm_eq_one _
  let L : ℝ →L[ℝ] Pos := (ContinuousLinearMap.lsmul ℝ ℝ).flip e
  have hL (x : ℝ) : ‖L x‖=|x| := by change ‖x • e‖=|x|; rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  let Y := fun z z'=>L (H z z')
  have hYm : Measurable (Function.uncurry Y) := L.continuous.measurable.comp hH
  have hYbd (z z' : α) : ‖Y z z'‖≤b := by rw [show Y z z'=L (H z z') from rfl,hL]; exact hbd z z'
  have hYm0 (z : α) : (∫ a,‖Y z a‖ ∂μ)≤m := by
    simp only [Y,hL]
    exact hmean z
  have hY0 (z : α) : (∫ a,Y z a ∂μ)=0 := by
    unfold Y
    rw [L.integral_comp_comm (hInt z),hzero,map_zero]
  obtain ⟨G,hGm,hGp,hG⟩ := outer_row_good_signed (N:=N) μ Y hYm hb hm hs hYbd hYm0 hY0
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ i
  have h := hG Z hZ i
  unfold Y at h
  rw [← map_sum,hL] at h
  exact h

/-- One shell's two normalized parameters give signed full-row confidence
at the sharper sqrt(p q τ)+p q/R scale. -/
theorem canon_shell_signed (T pad C c a B : ℝ) (ha : 0<a) (hB : 0<B) :
    ∃ D : ℝ,0<D ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ t∈Icc 0 T,
      ∀ r : ℝ,scRho N≤r → canonR N/8≤r → r≤scTau N →
      ∀ K : Pos → Pos,Continuous K → (∀ x,K (-x)= -K x) →
      (∀ x,‖K x‖≤B/r^2) → (∀ x,8*r<‖x‖ → K x=0) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ u∈Icc 0 (scTau N),|w u|≤1) →
      let H := fun z z'=>charge N*gen_pcI E.s E.f E.φ K t (scTau N) w z z'
      (∀ z z',|H z z'|≤D*charge N/canonR N) ∧
      ∃ G : Set (Config N),MeasurableSet G ∧
        productLaw E.f t N Gᶜ≤ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) ∧
        ∀ Z∈G,∀ i,|∑ j∈Finset.univ.erase i,H (Z i) (Z j)|≤
          D*(Real.sqrt (likelihoodScale N*charge N*scTau N)+likelihoodScale N*charge N/canonR N) := by
  obtain ⟨M,hM,N₁,hMom⟩ := avg_shell_moments T pad C c
  obtain ⟨N₂,hN₂⟩ := avg_log_absorb
  let D := 8*M*B+Real.sqrt 3*(M*B*Real.sqrt (2*(a+3))+2/3*(8*M*B)*(a+3))
  have hD : 0<D := by positivity
  refine ⟨D,hD,max N₁ N₂,?_⟩
  intro E hE hT N hN h2 t ht r hρr hRr hrτ K hKc hKo hKb hSupp w hw hw1
  let τ := scTau N
  let p := likelihoodScale N
  let q := charge N
  let s := (a+3)*p
  let H := gen_pcI E.s E.f E.φ K t τ w
  let F := fun z z'=>q*H z z'
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hq : 0<q := inv_pos.mpr hn
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hr : 0<r := hρ.trans_le hρr
  have hR : 0<canonR N := Real.rpow_pos_of_pos hn _
  obtain ⟨hm,hs,hc,hbd,hrow⟩ := hMom E hE hT N (by omega) h2 t ht r hr hrτ K hKc hKo B hB hKb hSupp w hw hw1
  let b := M*B*q/r
  let m := M*B*q*τ*r
  have hb : 0<b := by positivity
  have hm0 : 0≤m := by positivity
  have hFm : Measurable (Function.uncurry F) := measurable_const.mul hm
  have hFb (z z' : Phase) : |F z z'|≤b := by
    unfold F b
    rw [abs_mul,abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left (hbd z z') hq.le).trans_eq (by ring)
  have hFmean (z : Phase) : (∫ z',|F z z'| ∂markLaw E.f t)≤m := by
    simp only [F,abs_mul,abs_of_pos hq,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hrow z) hq.le).trans_eq (by dsimp [m]; ring)
  have hFint (z : Phase) : Integrable (F z) (markLaw E.f t) := (hc z).1.const_mul q
  have hFzero (z : Phase) : (∫ z',F z z' ∂markLaw E.f t)=0 := by
    have h : (∫ z',H z z' ∂markLaw E.f t)=0 := (hc z).2
    simp only [F,integral_const_mul,h,mul_zero]
  have htW : t∈paddedWindow E.T pad := by rw [hT]; exact ⟨by linarith [ht.1,hE.data.pad_pos],by linarith [ht.2,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw E.f t) := (dns_markLaw_facts hE.data.toDensData t htW).1
  obtain ⟨G,hGm,hGp,hG⟩ := canon_scalar_row_test (markLaw E.f t) N F hFm b m s hb hm0 (by positivity)
    hFb hFmean hFint hFzero
  have hCap : b≤8*M*B*q/canonR N := by
    unfold b
    have hh : r⁻¹≤8/(canonR N) := (inv_anti₀ (by positivity : 0<canonR N/8) hRr).trans_eq (by field_simp)
    calc _ ≤ M*B*q*(8/canonR N) := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  refine ⟨fun z z'=>(hFb z z').trans (hCap.trans ?_),G,hGm,?_,?_⟩
  · have hD' : 8*M*B≤D := by unfold D; exact le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hq.le) (inv_nonneg.mpr hR.le)).trans_eq (by rw [div_eq_mul_inv])
  · change (Measure.pi fun _ : Fin N=>markLaw E.f t) Gᶜ≤_
    refine hGp.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨_,hL⟩ := hN₂ N (by omega) h2
    have hlog : Real.log (6*(N:ℝ))≤p := by
      have hl := mid_logScale_one_le N h2
      unfold logScale RepulsiveChaos.logScale at hL hl
      rw [Real.log_mul (by norm_num) hn.ne']
      rw [Real.log_mul (by norm_num) hn.ne'] at hL hl
      have hs : Real.log 6≤3*Real.log 2 := by
        rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,← Real.log_pow]
        exact Real.log_le_log (by norm_num) (by norm_num)
      linarith [Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega))]
    have he : 6*(N:ℝ)≤Real.exp p := (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have heq : Real.exp p*Real.exp (-s)=Real.exp (-(a+2)*p) := by rw [← Real.exp_add]; congr 1; unfold s; ring
    exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq heq
  · intro Z hZ i
    have hrow := hG Z hZ i
    have hbm : (N:ℝ)*(b*m)=(M*B)^2*q*τ := by unfold b m q charge; field_simp
    rw [hbm] at hrow
    have hsqr : Real.sqrt (2*((M*B)^2*q*τ)*s)=M*B*Real.sqrt (2*(a+3))*Real.sqrt (p*q*τ) := by
      rw [show 2*((M*B)^2*q*τ)*s=(M*B)^2*(2*(a+3))*(p*q*τ) by unfold s; ring,
        Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
    rw [hsqr] at hrow
    refine hrow.trans ?_
    have hlin : 2/3*b*s≤(2/3*(8*M*B)*(a+3))*(p*q/canonR N) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCap (by norm_num)) (by positivity)).trans_eq ?_
      unfold s
      ring
    have hX : 0≤Real.sqrt (p*q*τ) := Real.sqrt_nonneg _
    have hY : 0≤p*q/canonR N := by positivity
    have hA : 0≤M*B*Real.sqrt (2*(a+3)) := by positivity
    have hB' : 0≤2/3*(8*M*B)*(a+3) := by positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlin) (Real.sqrt_nonneg _)).trans ?_
    unfold D
    nlinarith [mul_nonneg hA hY,mul_nonneg hB' hX,mul_nonneg (by positivity : 0≤8*M*B) (add_nonneg hX hY),
      mul_nonneg (Real.sqrt_nonneg 3) (add_nonneg (mul_nonneg hA hY) (mul_nonneg hB' hX))]

end ChaosF.Proofs
